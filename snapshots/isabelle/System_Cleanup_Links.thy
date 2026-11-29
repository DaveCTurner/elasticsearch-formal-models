theory System_Cleanup_Links
  imports System_Copy_Links
begin

text \<open>
  The new uuids of a delete are not in the data of a finalize (link_rewrites_fresh), the step of the cleanup list invariant link_held_cleanup, and the removal list of a delete when it is created (K3b, the part before the list is in flight). No shard snapshot runs while a delete executes.
\<close>

section \<open>K3a: the new uuids of a delete are not in the data of a finalize\<close>

lemma delete_step_rewrites:
  assumes "delete_step local shared event local' shared'"
  shows "(\<forall>run' rewrite_map'. local' = Some (Rewrite_shards run' rewrite_map')
           \<longrightarrow> (\<forall>key retained blobs uuid.
                 rewrite_map' key = Some (Shard_rewritten
                                              (Updated_shard_generation uuid)
                                              retained
                                              blobs)
                 \<longrightarrow> (\<exists>rewrite_map. local = Some (Rewrite_shards run' rewrite_map)
                                  \<and> rewrite_map key = Some (Shard_rewritten
                                                                (Updated_shard_generation uuid)
                                                                retained
                                                                blobs))
                   \<or> uuid \<notin> chosen_uuids shared))
         \<and> (\<forall>run' rewrite_map' new_data'. local' = Some (Delete_Snapshots_Contract.Await_publication
                                                             run'
                                                             rewrite_map'
                                                             new_data')
           \<longrightarrow> local = Some (Rewrite_shards run' rewrite_map')
             \<or> (\<exists>new_data. local = Some (Delete_Snapshots_Contract.Await_publication
                                             run'
                                             rewrite_map'
                                             new_data)))
         \<and> (\<forall>run' rewrite_map' new_data' published' removals'. local' = Some (Report_deleted
                                                                                  run'
                                                                                  rewrite_map'
                                                                                  new_data'
                                                                                  published'
                                                                                  removals')
           \<longrightarrow> (\<exists>published removals. local = Some (Delete_Snapshots_Contract.Await_publication
                                                     run'
                                                     rewrite_map'
                                                     new_data')
                                   \<or> local = Some (Report_deleted
                                                       run'
                                                       rewrite_map'
                                                       new_data'
                                                       published
                                                       removals)))"
  using assms unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE) (auto simp: initial_rewrites_def Let_def split: if_splits)


lemma system_step_not_both:
  assumes "system_step participants sys sys'"
  shows "system_finalize sys' = system_finalize sys \<or> system_delete sys' = system_delete sys"
  using assms by (cases rule: system_step.cases) auto

primrec finalize_position_existing_all :: "finalize_position \<Rightarrow> repository_data option"
  where "finalize_position_existing_all (Read_existing_data snapshot_id results expected) = None"
  | "finalize_position_existing_all (Write_snapshot_metadata
                                         snapshot_id
                                         results
                                         expected
                                         existing
                                         metas
                                         outstanding)
     =
      Some existing"
  | "finalize_position_existing_all (Finalizer_Contract.Await_publication
                                         snapshot_id
                                         expected
                                         existing
                                         new_data)
     =
      Some existing"
  | "finalize_position_existing_all (Report_finalized
                                         snapshot_id
                                         expected
                                         existing
                                         new_data
                                         published
                                         cleanup_list)
     =
      Some existing"
  | "finalize_position_existing_all (Emit_cleanup_list
                                         snapshot_id
                                         expected
                                         existing
                                         new_data
                                         published
                                         cleanup_list)
     =
      Some existing"

primrec delete_position_rewrites :: "delete_position \<Rightarrow> shard_rewrites option"
  where "delete_position_rewrites (List_root_blobs targets expected) = None"
  | "delete_position_rewrites (Read_old_data targets expected root_blobs) = None"
  | "delete_position_rewrites (List_index_containers targets expected root_blobs old) = None"
  | "delete_position_rewrites (Rewrite_shards run rewrite_map) = Some rewrite_map"
  | "delete_position_rewrites (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) = Some rewrite_map"
  | "delete_position_rewrites (Report_deleted run rewrite_map new_data published removals) = Some rewrite_map"
  | "delete_position_rewrites (Emit_removal_list run rewrite_map new_data published removals) = None"

lemma finalizer_step_existing:
  assumes "finalizer_step local shared event local' shared'" and "local' = Some position'"
    and "finalize_position_existing_all position' = Some existing'"
  shows "(\<exists>position. local = Some position
                     \<and> finalize_position_existing_all position = Some existing')
         \<or> (\<exists>snapshot_id results expected. local = Some (Read_existing_data
                                                             snapshot_id
                                                             results
                                                             expected))"
  using finalizer_step_shape[OF assms(1)] assms(2,3) by (elim disjE exE conjE) auto

lemma finalize_existing_used:
  assumes "link_generations_chosen sys" and "system_finalize sys = Some position"
    and "finalize_position_existing_all position = Some existing"
    and "shard_generations existing index shard = Some (Shard_generation uuid)"
  shows "uuid \<in> chosen_uuids (system_common sys)"
proof -
  have "data_generations_used (used_generations sys) existing"
    using assms(1-3) by (cases position) (auto simp: link_generations_chosen_def finalize_generations_used_def)
  from this[unfolded data_generations_used_def] assms(4)
  have "Shard_generation uuid \<in> used_generations sys"
    by blast
  then show ?thesis by (simp add: used_generations_def)
qed

definition link_rewrites_fresh :: "system \<Rightarrow> bool"
  where "link_rewrites_fresh sys =
    (\<forall>fposition existing dposition rewrite_map. system_finalize sys = Some fposition
       \<longrightarrow> finalize_position_existing_all fposition = Some existing
       \<longrightarrow> system_delete sys = Some dposition
       \<longrightarrow> delete_position_rewrites dposition = Some rewrite_map
       \<longrightarrow> (\<forall>key retained blobs uuid index shard.
              rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)
              \<longrightarrow> shard_generations existing index shard \<noteq> Some (Shard_generation uuid)))"

lemma link_rewrites_fresh_initial:
  assumes "system_initial sys"
  shows "link_rewrites_fresh sys"
  using assms by (simp add: link_rewrites_fresh_def system_initial_def delete_initial_def)

lemma link_rewrites_fresh_step:
  assumes chosen0: "link_generations_chosen sys" and chosen: "link_generations_chosen sys'" and fslot: "link_finalize_slot sys" and dslot: "link_delete_slot sys"
    and fresh: "link_rewrites_fresh sys" and step: "system_step participants sys sys'"
  shows "link_rewrites_fresh sys'"
  unfolding link_rewrites_fresh_def
proof (intro allI impI)
  fix fposition' existing' dposition' rewrite_map' key retained blobs uuid index shard
  assume newf: "system_finalize sys' = Some fposition'"
    and exf: "finalize_position_existing_all fposition' = Some existing'"
    and newd: "system_delete sys' = Some dposition'"
    and exd: "delete_position_rewrites dposition' = Some rewrite_map'"
    and upd: "rewrite_map' key = Some (Shard_rewritten
                                           (Updated_shard_generation uuid)
                                           retained
                                           blobs)"
  show "shard_generations existing' index shard \<noteq> Some (Shard_generation uuid)"
  proof
    assume gen: "shard_generations existing' index shard = Some (Shard_generation uuid)"
    from finalize_existing_used[OF chosen newf exf gen]
    have in_chosen': "uuid \<in> chosen_uuids (system_common sys')" .
    have old: "\<And>fposition dposition rewrite_map. system_finalize sys = Some fposition
        \<Longrightarrow> finalize_position_existing_all fposition = Some existing'
        \<Longrightarrow> system_delete sys = Some dposition
        \<Longrightarrow> delete_position_rewrites dposition = Some rewrite_map
        \<Longrightarrow> rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)
        \<Longrightarrow> False"
      using fresh[unfolded link_rewrites_fresh_def] gen by blast
    from system_step_not_both[OF step] show False
    proof
      assume fsame: "system_finalize sys' = system_finalize sys"
      from fsame newf have fold: "system_finalize sys = Some fposition'" by simp
      from system_step_delete_copy[OF step] show False
      proof (rule disjE)
        assume "system_delete sys' = system_delete sys
                \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                   \<or> (\<exists>snapshot_id published.
                          sip_step
                              (system_sip sys)
                              (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                              (system_sip sys')))"
        then have "system_delete sys = Some dposition'" using newd by simp
        from old[OF fold exf this exd upd] show False .
      next
        assume "\<exists>event shared_after.
               delete_step
                   (system_delete sys)
                   (delete_view (system_common sys))
                   event
                   (system_delete sys')
                   shared_after
               \<and> ((\<forall>reported reported_shards. event \<noteq> Some (Delete_reported (Delete_done reported reported_shards)))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys))"
        then obtain event shared_after where
          fstep: "delete_step
                      (system_delete sys)
                      (delete_view (system_common sys))
                      event
                      (system_delete sys')
                      shared_after" by blast
        note rw = delete_step_rewrites[OF fstep]
        show False
        proof (cases dposition')
          case (Rewrite_shards run' rewrite_map'')
          with exd have rm: "rewrite_map'' = rewrite_map'" by simp
          from rw newd Rewrite_shards upd rm have
            "(\<exists>rewrite_map. system_delete sys = Some (Rewrite_shards run' rewrite_map)
                            \<and> rewrite_map key = Some (Shard_rewritten
                                                          (Updated_shard_generation uuid)
                                                          retained
                                                          blobs))
             \<or> uuid \<notin> chosen_uuids (delete_view (system_common sys))" by blast
          then show False
          proof
            assume "\<exists>rewrite_map. system_delete sys = Some (Rewrite_shards run' rewrite_map)
                                  \<and> rewrite_map key = Some (Shard_rewritten
                                                                (Updated_shard_generation uuid)
                                                                retained
                                                                blobs)"
            then obtain rewrite_map where pos: "system_delete sys = Some (Rewrite_shards run' rewrite_map)"
              and "rewrite_map key = Some (Shard_rewritten
                                               (Updated_shard_generation uuid)
                                               retained
                                               blobs)" by blast
            from pos have pr: "delete_position_rewrites (Rewrite_shards run' rewrite_map) = Some rewrite_map" by simp
            with old[OF fold exf pos pr] show False using \<open>rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)\<close> by simp
          next
            assume "uuid \<notin> chosen_uuids (delete_view (system_common sys))"
            then have "uuid \<notin> chosen_uuids (system_common sys)" by (simp add: delete_view_def)
            with finalize_existing_used[OF chosen0 fold exf gen]
            show False by simp
          qed
        next
          case (Await_publication run' rewrite_map'' new_data')
          with exd have rm: "rewrite_map'' = rewrite_map'" by simp
          from rw newd Await_publication have
            "system_delete sys = Some (Rewrite_shards run' rewrite_map'')
             \<or> (\<exists>new_data. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                         run'
                                                         rewrite_map''
                                                         new_data))"
            by blast
          then show False
          proof
            assume pos: "system_delete sys = Some (Rewrite_shards run' rewrite_map'')"
            have pr: "delete_position_rewrites (Rewrite_shards run' rewrite_map'') = Some rewrite_map''" by simp
            from rm upd have upd2: "rewrite_map'' key = Some (Shard_rewritten
                                                                  (Updated_shard_generation uuid)
                                                                  retained
                                                                  blobs)" by simp
            from old[OF fold exf pos pr upd2] show False .
          next
            assume "\<exists>new_data. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                             run'
                                                             rewrite_map''
                                                             new_data)"
            then obtain new_data where pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                                           run'
                                                                           rewrite_map''
                                                                           new_data)" by blast
            have pr: "delete_position_rewrites (Delete_Snapshots_Contract.Await_publication
                                                    run'
                                                    rewrite_map''
                                                    new_data)
                      =
                       Some rewrite_map''" by simp
            from rm upd have upd2: "rewrite_map'' key = Some (Shard_rewritten
                                                                  (Updated_shard_generation uuid)
                                                                  retained
                                                                  blobs)" by simp
            from old[OF fold exf pos pr upd2] show False .
          qed
        next
          case (Report_deleted run' rewrite_map'' new_data' published' removals')
          with exd have rm: "rewrite_map'' = rewrite_map'" by simp
          from rw newd Report_deleted have
            "(\<exists>published removals. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                                 run'
                                                                 rewrite_map''
                                                                 new_data')
                                   \<or> system_delete sys = Some (Report_deleted
                                                                   run'
                                                                   rewrite_map''
                                                                   new_data'
                                                                   published
                                                                   removals))"
            by blast
          then obtain published removals where
            pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                run'
                                                rewrite_map''
                                                new_data')
                  \<or> system_delete sys = Some (Report_deleted
                                                  run'
                                                  rewrite_map''
                                                  new_data'
                                                  published
                                                  removals)" by blast
          then show False
          proof
            assume pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                       run'
                                                       rewrite_map''
                                                       new_data')"
            have pr: "delete_position_rewrites (Delete_Snapshots_Contract.Await_publication
                                                    run'
                                                    rewrite_map''
                                                    new_data')
                      =
                       Some rewrite_map''" by simp
            from rm upd have upd2: "rewrite_map'' key = Some (Shard_rewritten
                                                                  (Updated_shard_generation uuid)
                                                                  retained
                                                                  blobs)" by simp
            from old[OF fold exf pos pr upd2] show False .
          next
            assume pos: "system_delete sys = Some (Report_deleted
                                                       run'
                                                       rewrite_map''
                                                       new_data'
                                                       published
                                                       removals)"
            have pr: "delete_position_rewrites (Report_deleted
                                                    run'
                                                    rewrite_map''
                                                    new_data'
                                                    published
                                                    removals)
                      =
                       Some rewrite_map''" by simp
            from rm upd have upd2: "rewrite_map'' key = Some (Shard_rewritten
                                                                  (Updated_shard_generation uuid)
                                                                  retained
                                                                  blobs)" by simp
            from old[OF fold exf pos pr upd2] show False .
          qed
        qed (use exd in simp_all)
      qed
    next
      assume dsame: "system_delete sys' = system_delete sys"
      from dsame newd have dold: "system_delete sys = Some dposition'" by simp
      have dne: "\<not> delete_position_emitting dposition'" using exd by (cases dposition') auto
      from system_step_finalize_copy[OF step] show False
      proof (rule disjE)
        assume "system_finalize sys' = system_finalize sys
                \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                   \<or> (\<exists>reported reported_shards.
                          sip_step
                              (system_sip sys)
                              (Some (Receive_delete_done reported reported_shards))
                              (system_sip sys')))"
        then have "system_finalize sys = Some fposition'" using newf by simp
        from old[OF this exf dold exd upd] show False .
      next
        assume "\<exists>event shared_after.
               finalizer_step
                   (system_finalize sys)
                   (finalize_view (system_common sys))
                   event
                   (system_finalize sys')
                   shared_after
               \<and> ((\<forall>response. event \<noteq> Some (Finalize_reported response))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys))"
        then obtain event shared_after where
          fstep: "finalizer_step
                      (system_finalize sys)
                      (finalize_view (system_common sys))
                      event
                      (system_finalize sys')
                      shared_after" by blast
        from finalizer_step_existing[OF fstep newf exf]
        show False
        proof
          assume "\<exists>position. system_finalize sys = Some position
                             \<and> finalize_position_existing_all position = Some existing'"
          then obtain position where "system_finalize sys = Some position"
            "finalize_position_existing_all position = Some existing'" by blast
          from old[OF this dold exd upd] show False .
        next
          assume "\<exists>snapshot_id results expected.
                    system_finalize sys = Some (Read_existing_data snapshot_id results expected)"
          then obtain snapshot_id results expected where
            "system_finalize sys = Some (Read_existing_data snapshot_id results expected)" by blast
          with fslot obtain expected' where
            "write_task (system_sip sys) = Write_finalizing snapshot_id expected'"
            by (auto simp: link_finalize_slot_def)
          moreover from dslot dold dne obtain expected'' where
            "write_task (system_sip sys) = Write_deleting expected''" by (auto simp: link_delete_slot_def)
          ultimately show False by simp
        qed
      qed
    qed
  qed
qed


section \<open>K3a: the step\<close>

lemma remove_snapshots_generation:
  assumes "shard_generations (remove_snapshots removed updates old) index shard = Some (Shard_generation uuid)"
  shows "updates (index, shard) = Some (Updated_shard_generation uuid)
         \<or> (updates (index, shard) = None
            \<and> shard_generations old index shard = Some (Shard_generation uuid))"
  using assms by (auto simp: remove_snapshots_def split: if_splits option.splits shard_update.splits)

lemma finalize_existing_in_used:
  assumes "link_generations_chosen sys" and "system_finalize sys = Some position"
    and "finalize_position_existing_all position = Some existing"
    and "shard_generations existing index shard = Some (Shard_generation uuid)"
  shows "Shard_generation uuid \<in> used_generations sys"
proof -
  have "data_generations_used (used_generations sys) existing"
    using assms(1-3) by (cases position) (auto simp: link_generations_chosen_def finalize_generations_used_def)
  from this[unfolded data_generations_used_def] assms(4)
  show ?thesis by blast
qed

lemma link_held_cleanup_step:
  assumes guarantee: "system_guarantee sys" and cleanup: "link_held_cleanup sys"
    and fc: "link_finalize_copy sys" and dc: "link_delete_copy sys" and data: "link_finalize_data sys"
    and chosen: "link_generations_chosen sys" and fresh: "link_rewrites_fresh sys"
    and step: "system_step participants sys sys'"
  shows "link_held_cleanup sys'"
  unfolding link_held_cleanup_def
proof (intro allI impI)
  fix snapshot_id expected existing new_data published cleanup_list index shard uuid
  assume new: "system_finalize sys' = Some (Emit_cleanup_list
                                                snapshot_id
                                                expected
                                                existing
                                                new_data
                                                published
                                                cleanup_list)"
    and member: "Shard_generation_blob index shard uuid \<in> cleanup_list"
  from system_step_finalize_copy[OF step] show "\<not> held_generation sys' index shard uuid"
  proof (rule disjE)
    assume first: "system_finalize sys' = system_finalize sys
                   \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                      \<or> (\<exists>reported reported_shards.
                             sip_step
                                 (system_sip sys)
                                 (Some (Receive_delete_done reported reported_shards))
                                 (system_sip sys')))"
    with new have old: "system_finalize sys = Some (Emit_cleanup_list
                                                        snapshot_id
                                                        expected
                                                        existing
                                                        new_data
                                                        published
                                                        cleanup_list)"
      by simp
    from guarantee have fg: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from fg old have "finalize_position_ok (finalize_view (system_common sys))
         (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
      by (simp add: finalizer_guarantee_def)
    then have ok: "cleanup_list = cleanup_old_metadata_blobs expected published existing new_data" by simp
    from cleanup_list_shard_generation[of index shard uuid expected published existing new_data] member ok
    have gen: "shard_generations existing index shard = Some (Shard_generation uuid)" by blast
    from finalize_existing_in_used[OF chosen old _ gen]
    have used: "Shard_generation uuid \<in> used_generations sys"
      by simp
    from cleanup old member have not_held: "\<not> held_generation sys index shard uuid"
      by (simp add: link_held_cleanup_def)
    show ?thesis
    proof
      assume held': "held_generation sys' index shard uuid"
      from held_step[OF step held'] show False
      proof (elim disjE exE conjE)
        assume "held_generation sys index shard uuid"
        with not_held show False by simp
      next
        fix snapshot_id'
        assume rec: "system_shard sys (index, shard) = Some (Report_result
                                                                 snapshot_id'
                                                                 index
                                                                 shard
                                                                 uuid)"
        then have "uuid \<in> news_of (system_shard sys (index, shard))" by (simp add: news_of_def)
        then have "uuid \<in> record_news (system_shard sys)" unfolding record_news_def by blast
        with used show False by (simp add: used_generations_def)
      next
        fix run rewrite_map new_data' published' removals
        assume dpos: "system_delete sys = Some (Report_deleted
                                                    run
                                                    rewrite_map
                                                    new_data'
                                                    published'
                                                    removals)"
          and gen': "shard_generations new_data' index shard = Some (Shard_generation uuid)"
        from guarantee have dg: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
          by (simp add: system_guarantee_def)
        from dg dpos have "delete_position_ok (delete_view (system_common sys))
            (Report_deleted run rewrite_map new_data' published' removals)"
          using dg dpos unfolding delete_guarantee_def by blast
        then have nd: "new_data' = remove_snapshots
                                       (run_targets run)
                                       (rewrite_updates rewrite_map)
                                       (run_old run)"
          by (simp only: delete_position_ok.simps)
        from gen' nd have "shard_generations
                               (remove_snapshots
                                    (run_targets run)
                                    (rewrite_updates rewrite_map)
                                    (run_old run))
                               index
                               shard
                           =
                            Some (Shard_generation uuid)" by simp
        from remove_snapshots_generation[OF this] show False
        proof
          assume "rewrite_updates rewrite_map (index, shard) = Some (Updated_shard_generation uuid)"
          then obtain retained blobs where
            rm: "rewrite_map (index, shard) = Some (Shard_rewritten
                                                        (Updated_shard_generation uuid)
                                                        retained
                                                        blobs)"
            by (cases "rewrite_map (index, shard)") (auto simp: rewrite_updates_def split: shard_progress.splits)
          have pr: "delete_position_rewrites (Report_deleted
                                                  run
                                                  rewrite_map
                                                  new_data'
                                                  published'
                                                  removals)
                    =
                     Some rewrite_map"
            by simp
          have ex: "finalize_position_existing_all (Emit_cleanup_list
                                                        snapshot_id
                                                        expected
                                                        existing
                                                        new_data
                                                        published
                                                        cleanup_list)
                    =
                     Some existing" by simp
          from fresh[unfolded link_rewrites_fresh_def] old ex dpos pr rm gen
          show False by blast
        next
          assume "rewrite_updates rewrite_map (index, shard) = None
                  \<and> shard_generations (run_old run) index shard = Some (Shard_generation uuid)"
          then have old_gen: "shard_generations (run_old run) index shard = Some (Shard_generation uuid)" by blast
          have pr: "delete_position_old (Report_deleted
                                             run
                                             rewrite_map
                                             new_data'
                                             published'
                                             removals)
                    =
                     Some (run_old run)"
            by simp
          from dc[unfolded link_delete_copy_def] dpos pr
          have "delete_done_shard_generations (run_old run) (index, shard)
                  = repository_shard_generations (system_sip sys) (index, shard)" by blast
          with old_gen have "repository_shard_generations (system_sip sys) (index, shard) = Shard_generation uuid"
            by (simp add: delete_done_shard_generations_def)
          then have "held_generation sys index shard uuid" by (simp add: held_generation_def shard_held_def)
          with not_held show False by simp
        qed
      qed
    qed
  next
    assume "\<exists>event shared_after.
               finalizer_step
                   (system_finalize sys)
                   (finalize_view (system_common sys))
                   event
                   (system_finalize sys')
                   shared_after
               \<and> ((\<forall>response. event \<noteq> Some (Finalize_reported response))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys))"
    then obtain event shared_after where
      fstep: "finalizer_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  event
                  (system_finalize sys')
                  shared_after" by blast
    from finalizer_step_shape[OF fstep] new have
      "\<exists>snapshot_id' expected' existing' new_data' published' cleanup_list'.
         system_finalize sys = Some (Report_finalized
                                         snapshot_id'
                                         expected'
                                         existing'
                                         new_data'
                                         published'
                                         cleanup_list')"
      by (elim disjE exE conjE) auto
    then obtain snapshot_id' expected' existing' new_data' published' cleanup_list' where
      before: "system_finalize sys = Some (Report_finalized
                                               snapshot_id'
                                               expected'
                                               existing'
                                               new_data'
                                               published'
                                               cleanup_list')"
      by blast
    from finalizer_step_report_event[OF fstep before] new
    have same: "snapshot_id' = snapshot_id
                \<and> expected' = expected
                \<and> existing' = existing
                \<and> new_data' = new_data
                \<and> published' = published
                \<and> cleanup_list' = cleanup_list" by simp
    from guarantee have fg: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from fg before have "finalize_position_ok (finalize_view (system_common sys))
         (Report_finalized snapshot_id' expected' existing' new_data' published' cleanup_list')"
      by (simp add: finalizer_guarantee_def)
    then have ok: "cleanup_list'
                   = cleanup_old_metadata_blobs expected' published' existing' new_data'" by simp
    from same before new have after: "system_finalize sys' = Some (Emit_cleanup_list
                                                                       snapshot_id'
                                                                       expected'
                                                                       existing'
                                                                       new_data'
                                                                       published'
                                                                       cleanup_list')" by simp
    from link_held_cleanup_report[OF guarantee fc data chosen step before after _ ok] member same
    show ?thesis by simp
  qed
qed


section \<open>K3b: the removal list of a delete when it is created\<close>

text \<open>
  At the report of the delete to the master, every generation the master holds for a shard is the
  one the new data names, so its blobs are reachable from the new data, which the removal list
  does not name.
\<close>

lemma link_held_pending_delete_report:
  assumes guarantee: "system_guarantee sys"
    and step: "system_step participants sys sys'"
    and before: "system_delete sys = Some (Report_deleted
                                               run
                                               rewrite_map
                                               new_data
                                               published
                                               removals)"
    and after: "system_delete sys' = Some (Emit_removal_list
                                               run
                                               rewrite_map
                                               new_data
                                               published
                                               removals)"
    and held': "held_generation sys' index shard uuid"
  shows "fst removals \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
proof -
  from system_step_delete_report[OF step before after]
  have sstep: "sip_step
                   (system_sip sys)
                   (Some (Receive_delete_done published (delete_done_shard_generations new_data)))
                   (system_sip sys')"
    and common: "system_common sys' = system_common sys" by simp_all
  from guarantee have queued: "executing_queued (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  from held' have "shard_held (system_sip sys') (index, shard) (Shard_generation uuid)"
    by (simp add: held_generation_def)
  from sip_delete_done_held[OF sstep queued this]
  have "delete_done_shard_generations new_data (index, shard) = Shard_generation uuid" by simp
  then have gen: "shard_generations new_data index shard = Some (Shard_generation uuid)"
    by (simp add: delete_done_shard_generations_def split: option.splits)
  from guarantee before have ok: "removals_unreferenced
                                      (system_store (system_common sys))
                                      new_data
                                      removals"
    by (auto simp: system_guarantee_def delete_guarantee_def delete_view_def)
  have root: "Shard_generation_blob index shard uuid \<in> referenced_blobs new_data"
    using gen by (auto simp: referenced_blobs_def shard_generation_blobs_def)
  have "generation_blobs (system_store (system_common sys)) index shard uuid
          \<subseteq> reachable_blobs (system_store (system_common sys)) new_data"
    using root by (auto simp: generation_blobs_def reachable_blobs_def blob_closure_def)
  then show ?thesis using ok common by (auto simp: removals_unreferenced_def)
qed


section \<open>No shard snapshot runs while a delete executes\<close>

lemma delete_no_records:
  assumes guarantee: "system_guarantee sys" and active: "link_records_active sys"
    and slot: "link_delete_slot sys" and position: "system_delete sys = Some position"
    and not_emitting: "\<not> delete_position_emitting position"
  shows "system_shard sys key = None"
proof (rule ccontr)
  assume "system_shard sys key \<noteq> None"
  then obtain shard_record where present: "system_shard sys key = Some shard_record" by blast
  from active[unfolded link_records_active_def] present
  obtain entry where
    member: "entry \<in> set (entries (system_sip sys))" and has: "has_active entry key" by blast
  from slot[unfolded link_delete_slot_def] position not_emitting
  obtain expected where
    task: "write_task (system_sip sys) = Write_deleting expected" by blast
  from guarantee have queued: "executing_queued (system_sip sys)"
    and exclusion: "exclusion (system_sip sys)"
    by (simp_all add: system_guarantee_def sip_guarantee_def)
  from exclusion task have executing: "executing_deletion (deletions (system_sip sys))"
    by (simp add: exclusion_def write_slot_exclusion_def)
  from has obtain generation where "shards entry key = Some (Snapshots_In_Progress.Shard_init generation)"
    by (auto simp: has_active_def)
  with queued[unfolded executing_queued_def] executing member
  show False by (cases key) fastforce
qed

lemma system_step_shard_delete:
  assumes "system_step participants sys sys'"
  shows "system_shard sys' = system_shard sys \<or> system_delete sys' = system_delete sys"
  using assms by (cases rule: system_step.cases) auto

lemma generation_blobs_shrink:
  assumes "system_store (system_common sys') = (system_store (system_common sys))(removed := None)"
  shows "generation_blobs (system_store (system_common sys')) index shard uuid
         \<subseteq> generation_blobs (system_store (system_common sys)) index shard uuid"
  using assms
  by (auto simp: generation_blobs_def blob_children_def split: option.splits blob_content.splits if_splits)

lemma delete_removals_uuid_chosen:
  assumes "delete_position_ok (delete_view (system_common sys))
             (Emit_removal_list run rewrite_map new_data published removals)"
    and "blob_name \<in> fst removals" and "blob_uuid blob_name = Some uuid"
  shows "uuid \<in> chosen_uuids (system_common sys)"
proof -
  from assms(1) obtain preserved where
    used: "delete_list_uuids_used (delete_view (system_common sys)) run rewrite_map"
    and removals: "removals = delete_removals run rewrite_map new_data published preserved"
    by (auto simp: delete_position_ok.simps)
  from assms(2,3) removals have "blob_name \<in> unreferenced_index_metadata (run_old run) (run_targets run)
        \<union> rewrite_removal_blobs rewrite_map"
    by (auto simp: delete_removals_def stale_root_blobs_def split: blob_name.splits if_splits)
  from used[unfolded delete_list_uuids_used_def] this assms(3)
  show ?thesis
    by (auto simp: delete_view_def)
qed

lemma link_held_cleanup_initial:
  assumes "system_initial sys"
  shows "link_held_cleanup sys"
  using assms by (simp add: link_held_cleanup_def system_initial_def finalizer_initial_def)

end
