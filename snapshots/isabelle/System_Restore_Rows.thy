theory System_Restore_Rows
  imports System_Unresolved_Roots
begin

section \<open>The rows of the running restores are in the data of the register\<close>

text \<open>
  The rows of the running restores are in the data of the register (`link_restore_rows`) and survive in the new data of a delete.
\<close>

lemma restore_row_source:
  assumes "system_step participants sys sys'"
    and "restore_runs (system_restore sys') key = Some run" and "index \<in> restore_run_indices run"
    and "generation (system_metadata (system_common sys)) = safe_generation (system_sip sys)"
  shows "(\<exists>run0. restore_runs (system_restore sys) key = Some run0
                 \<and> restore_run_snapshot run0 = restore_run_snapshot run
                 \<and> index \<in> restore_run_indices run0)
         \<or> (\<exists>data. register_data sys = Some data
                   \<and> restore_run_snapshot run \<in> index_snapshots data index)"
  using system_step_restore_cases[OF assms(1)]
proof (elim disjE exE conjE)
  assume "restores (system_sip sys') = restores (system_sip sys)" and "system_restore sys' = system_restore sys"
  with assms(2,3) show ?thesis by auto
next
  fix shared'
  assume "restores (system_sip sys') = restores (system_sip sys)"
    and step: "restore_step
                   (system_restore sys)
                   (restore_view (system_common sys))
                   None
                   (system_restore sys')
                   shared'"
  note inner = restore_step_inner[OF step]
  have "restore_runs (system_restore sys) key \<noteq> None"
    using assms(2) inner[THEN conjunct1, rule_format, of key] by auto
  then obtain run0 where run0: "restore_runs (system_restore sys) key = Some run0"
    by (cases "restore_runs (system_restore sys) key") auto
  from inner[THEN conjunct2, rule_format, OF run0 assms(2)] run0 assms(3)
  show ?thesis by auto
next
  fix marker restore_after shared_after
  assume step: "restore_step
                    (system_restore sys)
                    (restore_view (system_common sys))
                    (Some (Restore_marker_sent marker))
                    restore_after
                    shared_after"
    and after: "system_restore sys' = restore_after"
    and safe: "restore_starts_safe sys restore_after"
  from assms(2) after have run_after: "restore_runs restore_after key = Some run" by simp
  show ?thesis
  proof (cases marker)
    case (Restore_in_use snapshot_id)
    from restore_step_start[OF step[unfolded Restore_in_use]]
    obtain key0 run0 data0 where none0: "restore_runs (system_restore sys) key0 = None"
      and runs0: "restore_runs restore_after = (restore_runs (system_restore sys))(key0 \<mapsto> run0)"
      and data0: "restore_run_data run0 = data0"
      and rows0: "\<forall>index \<in> restore_run_indices run0. restore_run_snapshot run0 \<in> index_snapshots data0 index"
      using restore_step_start by blast
    show ?thesis
    proof (cases "key = key0")
      case True
      with run_after runs0 have run: "run = run0" by simp
      from safe[unfolded restore_starts_safe_def, rule_format, OF run_after] none0 True
      have "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
              = Some (restore_run_data run)"
        by simp
      with run data0 rows0 assms(3,4) show ?thesis by (auto simp: register_data_def)
    next
      case False
      with run_after runs0 have "restore_runs (system_restore sys) key = Some run" by simp
      with assms(3) show ?thesis by blast
    qed
  next
    case (Restore_finish snapshot_id)
    from restore_step_finish[OF step[unfolded Restore_finish]]
    obtain key0 run0 where runs0: "restore_runs restore_after = (restore_runs (system_restore sys))(key0 := None)"
      by blast
    with run_after have "restore_runs (system_restore sys) key = Some run" by (auto split: if_splits)
    with assms(3) show ?thesis by blast
  qed
next
  assume "restores (system_sip sys') = []" and none: "\<forall>key. restore_runs (system_restore sys') key = None"
  with assms(2) show ?thesis by simp
qed

lemma restore_run_source:
  assumes "system_step participants sys sys'"
    and "restore_runs (system_restore sys') key = Some run"
  shows "(\<exists>run0. restore_runs (system_restore sys) key = Some run0
                 \<and> restore_run_snapshot run0 = restore_run_snapshot run
                 \<and> restore_run_indices run0 = restore_run_indices run)
         \<or> (restore_runs (system_restore sys) key = None
            \<and> pending_generation (system_metadata (system_common sys))
                = generation (system_metadata (system_common sys))
            \<and> restore_run_snapshot run \<in> snapshots (restore_run_data run)
            \<and> repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                = Some (restore_run_data run))"
  using system_step_restore_cases[OF assms(1)]
proof (elim disjE exE conjE)
  assume "restores (system_sip sys') = restores (system_sip sys)" and "system_restore sys' = system_restore sys"
  with assms(2) show ?thesis by auto
next
  fix shared'
  assume "restores (system_sip sys') = restores (system_sip sys)"
    and step: "restore_step
                   (system_restore sys)
                   (restore_view (system_common sys))
                   None
                   (system_restore sys')
                   shared'"
  note inner = restore_step_inner[OF step]
  have "restore_runs (system_restore sys) key \<noteq> None"
    using assms(2) inner[THEN conjunct1, rule_format, of key] by auto
  then obtain run0 where run0: "restore_runs (system_restore sys) key = Some run0"
    by (cases "restore_runs (system_restore sys) key") auto
  from inner[THEN conjunct2, rule_format, OF run0 assms(2)] run0
  show ?thesis by auto
next
  fix marker restore_after shared_after
  assume step: "restore_step
                    (system_restore sys)
                    (restore_view (system_common sys))
                    (Some (Restore_marker_sent marker))
                    restore_after
                    shared_after"
    and after: "system_restore sys' = restore_after"
    and safe: "restore_starts_safe sys restore_after"
  from assms(2) after have run_after: "restore_runs restore_after key = Some run" by simp
  show ?thesis
  proof (cases marker)
    case (Restore_in_use snapshot_id)
    from restore_step_start[OF step[unfolded Restore_in_use]]
    obtain key0 run0 data0 where none0: "restore_runs (system_restore sys) key0 = None"
      and runs0: "restore_runs restore_after = (restore_runs (system_restore sys))(key0 \<mapsto> run0)"
      and snap0: "restore_run_snapshot run0 = snapshot_id"
      and data0: "restore_run_data run0 = data0"
      and member0: "snapshot_id \<in> snapshots data0"
      using restore_step_start by blast
    show ?thesis
    proof (cases "key = key0")
      case True
      with run_after runs0 have run: "run = run0" by simp
      from safe[unfolded restore_starts_safe_def, rule_format, OF run_after] none0 True
      have "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
              = Some (restore_run_data run)
            \<and> pending_generation (system_metadata (system_common sys))
                = generation (system_metadata (system_common sys))"
        by simp
      with run snap0 data0 member0 none0 True show ?thesis by simp
    next
      case False
      with run_after runs0 have "restore_runs (system_restore sys) key = Some run" by simp
      then show ?thesis by blast
    qed
  next
    case (Restore_finish snapshot_id)
    from restore_step_finish[OF step[unfolded Restore_finish]]
    obtain key0 run0 where runs0: "restore_runs restore_after = (restore_runs (system_restore sys))(key0 := None)"
      by blast
    with run_after have "restore_runs (system_restore sys) key = Some run" by (auto split: if_splits)
    then show ?thesis by blast
  qed
next
  assume "restores (system_sip sys') = []" and none: "\<forall>key. restore_runs (system_restore sys') key = None"
  with assms(2) show ?thesis by simp
qed

definition link_restore_rows :: "system \<Rightarrow> bool"
  where "link_restore_rows sys =
    (\<forall>key run index. restore_runs (system_restore sys) key = Some run
       \<longrightarrow> index \<in> restore_run_indices run
       \<longrightarrow> (\<exists>data. register_data sys = Some data
                 \<and> restore_run_snapshot run \<in> index_snapshots data index))"

text \<open>
  The rows of the running restores are also in the data of a failed write that the resolution may
  adopt, and so is the snapshot of a restore that the data at the safe generation holds: that data
  keeps the indices of the restores (a finalize adds a snapshot, a delete removes
  only snapshots that no restore reads), and no restore starts while a failed write is unresolved
  (assumption A13).
\<close>

definition link_unresolved_rows :: "system \<Rightarrow> bool"
  where "link_unresolved_rows sys =
    (\<forall>repository_data key run. repository_data \<in> system_unresolved sys
       \<longrightarrow> restore_runs (system_restore sys) key = Some run
       \<longrightarrow> (\<forall>data. register_data sys = Some data
              \<longrightarrow> restore_run_snapshot run \<in> snapshots data
              \<longrightarrow> restore_run_snapshot run \<in> snapshots repository_data)
         \<and> (\<forall>index \<in> restore_run_indices run.
               restore_run_snapshot run \<in> index_snapshots repository_data index))"

lemma link_unresolved_rows_initial:
  assumes "system_initial sys"
  shows "link_unresolved_rows sys"
  using assms by (simp add: link_unresolved_rows_def system_initial_def)

lemma link_restore_rows_initial:
  assumes "system_initial sys"
  shows "link_restore_rows sys"
  using assms by (simp add: link_restore_rows_def system_initial_def restore_initial_def)

lemma link_restore_rows_step:
  assumes "system_guarantee sys" and "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and "link_restores sys"
    and "link_delete_targets sys" and "link_old_data sys" and "link_restore_rows sys"
    and register: "link_register_safe sys"
    and unresolved: "link_unresolved_roots sys" and unresolved_rows: "link_unresolved_rows sys"
    and step: "system_step participants sys sys'"
  shows "link_restore_rows sys'"
  unfolding link_restore_rows_def
proof (intro allI impI)
  fix key run index
  assume run': "restore_runs (system_restore sys') key = Some run"
    and member: "index \<in> restore_run_indices run"
  note row_old = assms(6)[unfolded link_restore_rows_def, rule_format]
  from system_step_register_cases[OF assms(1) step]
  show "\<exists>data. register_data sys' = Some data
               \<and> restore_run_snapshot run \<in> index_snapshots data index"
  proof (elim disjE conjE)
    assume same: "generation (system_metadata (system_common sys'))
                    = generation (system_metadata (system_common sys))"
    from restore_row_source[OF step run' member register[unfolded link_register_safe_def]]
    show ?thesis
    proof
      assume "\<exists>run0. restore_runs (system_restore sys) key = Some run0
                     \<and> restore_run_snapshot run0 = restore_run_snapshot run
                     \<and> index \<in> restore_run_indices run0"
      then obtain run0 where run0: "restore_runs (system_restore sys) key = Some run0"
        and snap: "restore_run_snapshot run0 = restore_run_snapshot run"
        and member0: "index \<in> restore_run_indices run0" by blast
      from row_old[OF run0 member0] obtain data where "register_data sys = Some data"
        and "restore_run_snapshot run0 \<in> index_snapshots data index" by blast
      with register_data_kept[OF assms(1,2) step same] snap
      show ?thesis by auto
    next
      assume "\<exists>data. register_data sys = Some data
                     \<and> restore_run_snapshot run \<in> index_snapshots data index"
      then obtain data where "register_data sys = Some data"
        and "restore_run_snapshot run \<in> index_snapshots data index" by blast
      with register_data_kept[OF assms(1,2) step same]
      show ?thesis by blast
    qed
  next
    assume changed: "generation (system_metadata (system_common sys'))
                       \<noteq> generation (system_metadata (system_common sys))"
      and "\<exists>new_generation root_after shared_after finalize_after sip_after.
               root_protocol_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_answered (Published new_generation)))
                   root_after
                   shared_after
               \<and> finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Root_published (Published new_generation)))
                     finalize_after
                     (finalize_view (system_common sys))
               \<and> sys' = sys\<lparr>
                 system_root     := root_after,
                 system_finalize := finalize_after,
                 system_sip      := sip_after,
                 system_common   := root_inject shared_after (system_common sys)
               \<rparr>"
    then obtain new_generation root_after shared_after finalize_after sip_after where
      rstep: "root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_answered (Published new_generation)))
                  root_after
                  shared_after"
      and fstep: "finalizer_step
                      (system_finalize sys)
                      (finalize_view (system_common sys))
                      (Some (Root_published (Published new_generation)))
                      finalize_after
                      (finalize_view (system_common sys))"
      and eq: "sys' = sys\<lparr>
        system_root     := root_after,
        system_finalize := finalize_after,
        system_sip      := sip_after,
        system_common   := root_inject shared_after (system_common sys)
      \<rparr>" by blast
    from run' eq have run0: "restore_runs (system_restore sys) key = Some run" by simp
    from row_old[OF run0 member] obtain data where reg: "register_data sys = Some data"
      and row: "restore_run_snapshot run \<in> index_snapshots data index" by blast
    from finalizer_step_shape[OF fstep]
    obtain snapshot_id expected existing new_data published cleanup_list where
      fpos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                             snapshot_id
                                             expected
                                             existing
                                             new_data)"
      and pub0: "published = new_generation"
      and stored: "finalize_store (finalize_view (system_common sys)) (Index_generation_blob published)
                     = Some (Repository_data_blob new_data)"
      by (elim disjE exE conjE) auto
    from assms(1) fpos have fin_ok: "finalize_position_ok (finalize_view (system_common sys))
        (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)"
      by (simp add: system_guarantee_def finalizer_guarantee_def)
    then have keeps: "keeps_snapshots existing new_data" by simp
    from link_old_data_awaiting[OF assms(5) root_published_not_failing[OF rstep], unfolded old_data_awaiting_def] fpos reg
    have data: "data = existing" by auto
    from row data keeps_snapshots_index_snapshots[OF keeps]
    have row': "restore_run_snapshot run \<in> index_snapshots new_data index" by auto
    from changed eq have changed': "generation (system_metadata (root_inject shared_after (system_common sys)))
                                      \<noteq> generation (system_metadata (system_common sys))" by simp
    from commit_register_data[OF assms(1) rstep changed']
    obtain new where pub: "Published published = Published new" and nonempty: "new \<noteq> empty_repo_gen"
      and gen: "generation (system_metadata (root_inject shared_after (system_common sys))) = new"
      and store: "system_store (root_inject shared_after (system_common sys)) = system_store (system_common sys)"
      using pub0 by auto
    from pub have "published = new" by simp
    with stored nonempty gen store eq have "register_data sys' = Some new_data"
      by (simp add: register_data_def repository_data_at_def finalize_view_def)
    with row' show ?thesis by blast
  next
    assume changed: "generation (system_metadata (system_common sys'))
                       \<noteq> generation (system_metadata (system_common sys))"
      and "\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
               root_protocol_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_answered (Published new_generation)))
                   root_after
                   shared_after
               \<and> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                               run
                                               rewrite_map
                                               new_data)
               \<and> delete_step
                     (system_delete sys)
                     (delete_view (system_common sys))
                     (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
                     delete_after
                     (delete_view (system_common sys))
               \<and> sip_step
                     (system_sip sys)
                     (Some (Receive_delete_published new_generation (delete_done_shard_generations new_data)))
                     sip_after
               \<and> sys' = sys\<lparr>
                 system_root   := root_after,
                 system_delete := delete_after,
                 system_sip    := sip_after,
                 system_common := root_inject shared_after (system_common sys)
               \<rparr>"
    then obtain new_generation root_after shared_after delete_after sip_after publish_run publish_rewrite publish_data where
      rstep: "root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_answered (Published new_generation)))
                  root_after
                  shared_after"
      and dstep: "delete_step
                      (system_delete sys)
                      (delete_view (system_common sys))
                      (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
                      delete_after
                      (delete_view (system_common sys))"
      and pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              publish_run
                                              publish_rewrite
                                              publish_data)"
      and sip: "sip_step
                    (system_sip sys)
                    (Some (Receive_delete_published new_generation (delete_done_shard_generations publish_data)))
                    sip_after"
      and eq: "sys' = sys\<lparr>
        system_root   := root_after,
        system_delete := delete_after,
        system_sip    := sip_after,
        system_common := root_inject shared_after (system_common sys)
      \<rparr>" by blast
    from run' eq have run0: "restore_runs (system_restore sys) key = Some run" by simp
    from row_old[OF run0 member] obtain data where reg: "register_data sys = Some data"
      and row: "restore_run_snapshot run \<in> index_snapshots data index" by blast
    from dstep have recv: "delete_receive_published
                               new_generation
                               (entry_indices (system_sip sys))
                               (system_delete sys)
                               (delete_view (system_common sys))
                               delete_after
                               (delete_view (system_common sys))"
      unfolding delete_step_def by auto
    then obtain delete_run rewrite_map new_data where
      dpos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                           delete_run
                                           rewrite_map
                                           new_data)"
      and stored: "delete_store (delete_view (system_common sys)) (Index_generation_blob new_generation)
                     = Some (Repository_data_blob new_data)"
      unfolding delete_receive_published_def by blast
    from link_old_data_awaiting[OF assms(5) root_published_not_failing[OF rstep], unfolded old_data_awaiting_def] dpos reg
    have data: "data = run_old delete_run" by auto
    from link_restores_marker[OF assms(3) run0] have marked: "restore_run_snapshot run \<in> set (restores (system_sip sys))" .
    from assms(4)[unfolded link_delete_targets_def, rule_format, OF dpos]
    obtain deletion where
      "deletion \<in> set (deletions (system_sip sys))"
      and targets: "delete_position_targets (Delete_Snapshots_Contract.Await_publication
                                                 delete_run
                                                 rewrite_map
                                                 new_data)
                      \<subseteq> deletion_snapshots deletion" by auto
    moreover from assms(1) have "restores_not_deleted (system_sip sys)"
      by (simp add: system_guarantee_def sip_guarantee_def exclusion_def)
    ultimately have not_target: "restore_run_snapshot run \<notin> run_targets delete_run"
      using marked targets by (auto simp: restores_not_deleted_def)
    from assms(1) have del_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from del_g dpos have ok: "delete_position_ok (delete_view (system_common sys))
        (Delete_Snapshots_Contract.Await_publication delete_run rewrite_map new_data)"
      unfolding delete_guarantee_def by blast

    then have nd: "new_data = remove_snapshots
                                  (run_targets delete_run)
                                  (rewrite_updates rewrite_map)
                                  (run_old delete_run)" by simp
    from row data not_target have row': "restore_run_snapshot run \<in> index_snapshots new_data index"
      by (simp add: nd remove_snapshots_index_snapshots)
    from changed eq have changed': "generation (system_metadata (root_inject shared_after (system_common sys)))
                                      \<noteq> generation (system_metadata (system_common sys))" by simp
    from commit_register_data[OF assms(1) rstep changed']
    obtain new where pub: "Published new_generation = Published new" and nonempty: "new \<noteq> empty_repo_gen"
      and gen_eq: "generation (system_metadata (root_inject shared_after (system_common sys))) = new"
      and store: "system_store (root_inject shared_after (system_common sys)) = system_store (system_common sys)"
      by auto
    from pub have "new_generation = new" by simp
    with stored nonempty gen_eq store eq have "register_data sys' = Some new_data"
      by (simp add: register_data_def repository_data_at_def delete_view_def)
    with row' show ?thesis by blast
  next
    assume changed: "generation (system_metadata (system_common sys'))
                       \<noteq> generation (system_metadata (system_common sys))"
      and "\<exists>candidate repository_data root_after shared_after sip_after.
               root_fault_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_resolved candidate repository_data))
                   root_after
                   shared_after
               \<and> sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after
               \<and> sys' = sys\<lparr>
                 system_root       := root_after,
                 system_sip        := sip_after,
                 system_handed     := system_handed sys \<union> adopted_handed (system_sip sys) repository_data,
                 system_unresolved := (if candidate = generation (system_metadata (system_common sys))
                                 then system_unresolved sys else {}),
                 system_common     := root_inject shared_after (system_common sys)
               \<rparr>"
    then obtain candidate repository_data root_after shared_after sip_after where
      rstep: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_resolved candidate repository_data))
                  root_after
                  shared_after"
      and eq: "sys' = sys\<lparr>
        system_root       := root_after,
        system_sip        := sip_after,
        system_handed     := system_handed sys \<union> adopted_handed (system_sip sys) repository_data,
        system_unresolved := (if candidate = generation (system_metadata (system_common sys))
                                 then system_unresolved sys else {}),
        system_common     := root_inject shared_after (system_common sys)
      \<rparr>" by blast
    from eq have common: "system_common sys' = root_inject shared_after (system_common sys)"
      and restores: "system_restore sys' = system_restore sys" by simp_all
    from adoption_register[OF assms(1) unresolved rstep common]
    have reg: "register_data sys' = Some repository_data" and adopt: "adoptable_data sys repository_data" by simp_all
    from run' restores have run0: "restore_runs (system_restore sys) key = Some run" by simp
    from adopt[unfolded adoptable_data_def] show ?thesis
    proof
      assume "register_data sys = Some repository_data"
      with row_old[OF run0 member] reg show ?thesis by auto
    next
      assume "repository_data \<in> system_unresolved sys"
      from unresolved_rows[unfolded link_unresolved_rows_def, rule_format, OF this run0] member reg
      show ?thesis by auto
    qed
  qed
qed

subsection \<open>The rows of the running restores survive in the new data of a delete\<close>

text \<open>
  A delete that has sent its write has new data with every index of every running restore: the
  restore's snapshot is not one of the targets, and its row is in the data that the delete rewrote,
  which is the data of the register.
\<close>

definition link_restore_data :: "system \<Rightarrow> bool"
  where "link_restore_data sys =
    (\<not> root_failing_operation (root_operation (system_root sys))
     \<longrightarrow> (\<forall>run rewrite_map new_data.
       system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                     run
                                     rewrite_map
                                     new_data)
       \<longrightarrow> restore_indices (system_restore sys) \<subseteq> data_indices new_data))"

lemma link_restore_data_holds:
  assumes "system_guarantee sys" and "link_restores sys" and "link_delete_targets sys"
    and "link_old_data sys" and "link_restore_rows sys"
  shows "link_restore_data sys"
  unfolding link_restore_data_def
proof (intro allI impI subsetI)
  assume settled: "\<not> root_failing_operation (root_operation (system_root sys))"
  fix run rewrite_map new_data index
  assume dpos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              new_data)"
    and member: "index \<in> restore_indices (system_restore sys)"
  from member obtain key restore_run where run0: "restore_runs (system_restore sys) key = Some restore_run"
    and indexed: "index \<in> restore_run_indices restore_run" by (auto simp: restore_indices_def)
  from assms(5)[unfolded link_restore_rows_def, rule_format, OF run0 indexed]
  obtain data where
    reg: "register_data sys = Some data"
    and row: "restore_run_snapshot restore_run \<in> index_snapshots data index" by blast
  from link_old_data_awaiting[OF assms(4) settled, unfolded old_data_awaiting_def] dpos reg
  have data: "data = run_old run" by auto
  from link_restores_marker[OF assms(2) run0] have marked: "restore_run_snapshot restore_run \<in> set (restores (system_sip sys))" .
  from assms(3)[unfolded link_delete_targets_def, rule_format, OF dpos]
  obtain deletion where
    "deletion \<in> set (deletions (system_sip sys))"
    and targets: "delete_position_targets (Delete_Snapshots_Contract.Await_publication
                                               run
                                               rewrite_map
                                               new_data)
                    \<subseteq> deletion_snapshots deletion" by auto
  moreover from assms(1) have "restores_not_deleted (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def exclusion_def)
  ultimately have not_target: "restore_run_snapshot restore_run \<notin> run_targets run"
    using marked targets by (auto simp: restores_not_deleted_def)
  from assms(1) have del_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from del_g dpos have ok: "delete_position_ok (delete_view (system_common sys))
      (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)"
    unfolding delete_guarantee_def by blast

  then have nd: "new_data
                 = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    by simp
  from row data not_target show "index \<in> data_indices new_data"
    by (auto simp: nd remove_snapshots_data_indices)
qed

end
