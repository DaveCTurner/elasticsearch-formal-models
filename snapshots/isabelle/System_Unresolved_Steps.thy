theory System_Unresolved_Steps
  imports System_Unresolved_Copy
begin

section \<open>The unheld data and the clauses of the unresolved writes\<close>

text \<open>
  The unheld data of a delete, the copy of the unresolved writes, and the conjunction of all clauses of the unresolved writes under a step of the system (link_unresolved_step).
\<close>
lemma link_delete_unheld_step:
  assumes guarantee: "system_guarantee sys" and chosen: "link_generations_chosen sys"
    and retained: "link_delete_retained sys" and held_ok: "link_held_ok sys"
    and unheld: "link_delete_unheld sys" and step: "system_step participants sys sys'"
  shows "link_delete_unheld sys'"
  unfolding link_delete_unheld_def
proof (intro allI impI)
  fix run rewrite_map key retained_files blobs uuid
  assume pos': "system_delete sys' = Some (Rewrite_shards run rewrite_map)
                \<or> (\<exists>new_data. system_delete sys'
                               = Some (Delete_Snapshots_Contract.Await_publication
                                           run
                                           rewrite_map
                                           new_data))"
    and entry: "rewrite_map key = Some (Shard_rewritten
                                            (Updated_shard_generation uuid)
                                            retained_files
                                            blobs)"
  have before: "\<not> shard_held (system_sip sys) key (Shard_generation uuid)
                \<and> uuid \<notin> record_news (system_shard sys)"
  proof -
    have from_position: "\<And>rewrite_map. (system_delete sys = Some (Rewrite_shards run rewrite_map)
                                        \<or> (\<exists>new_data. system_delete sys
                                                       = Some (Delete_Snapshots_Contract.Await_publication
                                                                   run
                                                                   rewrite_map
                                                                   new_data)))
          \<Longrightarrow> rewrite_map key = Some (Shard_rewritten
                                        (Updated_shard_generation uuid)
                                        retained_files
                                        blobs)
          \<Longrightarrow> \<not> shard_held (system_sip sys) key (Shard_generation uuid)
            \<and> uuid \<notin> record_news (system_shard sys)"
    proof -
      fix rewrite_map
      assume position: "system_delete sys = Some (Rewrite_shards run rewrite_map)
                        \<or> (\<exists>new_data. system_delete sys
                                       = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   new_data))"
        and entry: "rewrite_map key = Some (Shard_rewritten
                                                (Updated_shard_generation uuid)
                                                retained_files
                                                blobs)"
      from unheld[unfolded link_delete_unheld_def, rule_format, OF position entry]
      have "\<not> shard_held (system_sip sys) key (Shard_generation uuid)" .
      moreover from delete_rewrite_used[OF chosen retained position entry]
      have "uuid \<notin> record_news (system_shard sys)" by (simp add: used_generations_def)
      ultimately show "\<not> shard_held (system_sip sys) key (Shard_generation uuid)
                       \<and> uuid \<notin> record_news (system_shard sys)" by blast
    qed
    show ?thesis
    proof (cases "system_delete sys' = system_delete sys")
      case True
      from pos' True have posb: "system_delete sys = Some (Rewrite_shards run rewrite_map)
                                 \<or> (\<exists>new_data. system_delete sys
                                                = Some (Delete_Snapshots_Contract.Await_publication
                                                            run
                                                            rewrite_map
                                                            new_data))"
        by simp
      from from_position[OF posb entry] show ?thesis .
    next
      case False
      from pos' have ne: "system_delete sys' \<noteq> None" by auto
      from system_step_delete_move[OF step False ne]
      obtain event shared' where
        dstep: "delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    event
                    (system_delete sys')
                    shared'"
        by blast
      from delete_step_rewrite_origin[OF dstep pos' entry]
      show ?thesis
      proof
        assume "\<exists>rewrite_map0. (system_delete sys = Some (Rewrite_shards run rewrite_map0)
                                \<or> (\<exists>new_data. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                                            run
                                                                            rewrite_map0
                                                                            new_data)))
                               \<and> rewrite_map0 key = Some (Shard_rewritten
                                                              (Updated_shard_generation uuid)
                                                              retained_files
                                                              blobs)"
        then show ?thesis using from_position by blast
      next
        assume fresh: "uuid \<notin> chosen_uuids (delete_view (system_common sys))"
        then have fresh: "uuid \<notin> chosen_uuids (system_common sys)" by (simp add: delete_view_def)
        have "\<not> shard_held (system_sip sys) key (Shard_generation uuid)"
        proof
          assume "shard_held (system_sip sys) key (Shard_generation uuid)"
          from shard_held_chosen[OF guarantee held_ok this refl] fresh
          show False by blast
        qed
        moreover have "uuid \<notin> record_news (system_shard sys)"
        proof
          assume "uuid \<in> record_news (system_shard sys)"
          then obtain other where "uuid \<in> news_of (system_shard sys other)" unfolding record_news_def by blast
          from news_chosen[OF guarantee this] fresh
          show False by blast
        qed
        ultimately show ?thesis by blast
      qed
    qed
  qed
  show "\<not> shard_held (system_sip sys') key (Shard_generation uuid)"
  proof (rule unheld_step_general[OF guarantee step conjunct1[OF before]])
    from conjunct2[OF before] show "\<forall>uuid'. Shard_generation uuid = Shard_generation uuid'
                                      \<longrightarrow> uuid' \<notin> record_news (system_shard sys)" by simp
  next
    from pos' show "repository_shard_generations (system_sip sys') key \<noteq> Shard_generation uuid
                    \<or> (\<forall>run rewrite_map new_data published removals.
                          system_delete sys' \<noteq> Some (Report_deleted
                                                         run
                                                         rewrite_map
                                                         new_data
                                                         published
                                                         removals))"
      by (intro disjI2) auto
  qed
qed

lemma data_used_generation:
  assumes "data_generations_used (used_generations sys) repository_data"
  shows "delete_done_shard_generations repository_data key \<in> used_generations sys"
  using assms
  by (cases key) (auto simp: data_generations_used_def delete_done_shard_generations_def used_generations_def
      split: option.splits)

lemma data_generation_present:
  assumes typed: "store_typed store"
    and intact: "reachable_blobs store repository_data \<subseteq> present_blobs store"
  shows "generation_entries store key (delete_done_shard_generations repository_data key) \<noteq> None"
proof (cases "shard_generations repository_data (fst key) (snd key)")
  case None
  then show ?thesis by (simp add: delete_done_shard_generations_def generation_entries_def)
next
  case (Some shard_gen)
  show ?thesis
  proof (cases shard_gen)
    case New_shard_generation
    with Some show ?thesis by (simp add: delete_done_shard_generations_def generation_entries_def)
  next
    case (Shard_generation uuid)
    with Some have gen: "shard_generations repository_data (fst key) (snd key) = Some (Shard_generation uuid)" by simp
    have ref: "Shard_generation_blob (fst key) (snd key) uuid \<in> referenced_blobs repository_data"
      using gen by (auto simp: referenced_blobs_def shard_generation_blobs_def)
    from subsetD[OF intact subsetD[OF referenced_blobs_reachable[of repository_data store] ref]]
    have complete: "Shard_generation_blob (fst key) (snd key) uuid \<in> present_blobs store"
      using intact referenced_blobs_reachable[of repository_data store] ref by blast
    then obtain content where c: "store (Shard_generation_blob (fst key) (snd key) uuid) = Some content"
      and notpartial: "content \<noteq> Partial_blob_content" by (auto simp: present_blobs_def)
    with typed have "content_fits (Shard_generation_blob (fst key) (snd key) uuid) content"
      by (auto simp: store_typed_def)
    then obtain history where "content = Shard_generation_content history"
      by (cases content) (use notpartial in \<open>auto simp: content_fits_def\<close>)
    with c gen show ?thesis by (simp add: delete_done_shard_generations_def generation_entries_def)
  qed
qed

text \<open>
  The data a delete would publish, once its rewrite is done, has the relation to the master's copy of each shard's generation that the old data has, while the delete executes (no completed entry holds a success) and the master's copy does not move.
\<close>

lemma delete_await_copy:
  assumes guarantee: "system_guarantee sys" and chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and chosen: "link_generations_chosen sys" and typed: "link_store_typed sys"
    and retained: "link_delete_retained sys" and unheld: "link_delete_unheld sys"
    and register: "link_register_safe sys" and handed: "link_handed_copy sys"
    and executing: "executing_deletion (deletions (system_sip sys))"
    and step: "system_step participants sys sys'"
    and pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            run
                                            rewrite_map
                                            member_data)"
    and old: "register_data sys = Some (run_old run)"
    and common: "system_store (system_common sys') = system_store (system_common sys)"
    and copy_same: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
  shows "\<forall>key. repository_shard_generations (system_sip sys') key \<noteq> delete_done_shard_generations member_data key
           \<longrightarrow> generation_extends
                 (system_store (system_common sys'))
                 key
                 (delete_done_shard_generations member_data key)
                 (repository_shard_generations (system_sip sys') key)
             \<and> unheld_generation
                   (system_sip sys')
                   key
                   (delete_done_shard_generations member_data key)"
proof -
  from old have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                       = Some (run_old run)"
    using register by (simp add: register_data_def link_register_safe_def)
      from guarantee have intact: "intact (system_store (system_common sys)) (generation (system_metadata (system_common sys)))"
        by (simp add: system_guarantee_def root_guarantee_def root_safe_generation_intact_def root_view_def)
      from intact register at obtain data0 where
        at0: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data0"
        and reach0: "reachable_blobs (system_store (system_common sys)) data0
                       \<subseteq> present_blobs (system_store (system_common sys))"
        by (auto simp: intact_def link_register_safe_def)
      from at at0 have data0: "data0 = run_old run" by simp
      from typed have store_typed: "store_typed (system_store (system_common sys))" by (simp add: link_store_typed_def)
      note old_present = data_generation_present[OF store_typed reach0[unfolded data0]]
      from chosen pos have used: "data_generations_used (used_generations sys) member_data"
        by (simp_all add: link_generations_chosen_def delete_generations_used_def)
      from chosen at have old_used: "data_generations_used (used_generations sys) (run_old run)"
        by (auto simp: link_generations_chosen_def)
      from guarantee have dguarantee: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from delete_guarantee_position[OF dguarantee pos]
      have position: "member_data = remove_snapshots
                                        (run_targets run)
                                        (rewrite_updates rewrite_map)
                                        (run_old run)"
        by (auto simp only: delete_position_ok.simps delete_view_def delete_shared.simps)
  show ?thesis
      proof (intro allI impI)
        fix key
        assume differs': "repository_shard_generations (system_sip sys') key
                            \<noteq> delete_done_shard_generations member_data key"
        with copy_same have differs: "repository_shard_generations (system_sip sys) key
                            \<noteq> delete_done_shard_generations member_data key" by simp
        have no_report: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key"
          using copy_same by simp
        have hand_old: "repository_shard_generations (system_sip sys) key \<noteq> delete_done_shard_generations (run_old run) key
                    \<longrightarrow> generation_extends
                          (system_store (system_common sys))
                          key
                          (delete_done_shard_generations (run_old run) key)
                          (repository_shard_generations (system_sip sys) key)
                      \<and> unheld_generation
                            (system_sip sys)
                            key
                            (delete_done_shard_generations (run_old run) key)"
          using copy_related_executing[OF guarantee executing handed[unfolded link_handed_copy_def, rule_format, OF at, of key]]
          by blast
        have cases: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key
                     \<or> (\<exists>snapshot_id sip_after.
                           sip_step
                               (system_sip sys)
                               (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                               sip_after
                           \<and> system_sip sys' = sip_after)" using no_report by blast
        obtain index shard where key_def: "key = (index, shard)" by (cases key)
        show "generation_extends
                  (system_store (system_common sys'))
                  key
                  (delete_done_shard_generations member_data key)
                  (repository_shard_generations (system_sip sys') key)
              \<and> unheld_generation
                    (system_sip sys')
                    key
                    (delete_done_shard_generations member_data key)"
        proof (cases "delete_done_shard_generations member_data key = New_shard_generation")
          case True
          then show ?thesis
            by (simp add: generation_extends_def generation_entries_def unheld_generation_def common)
        next
          case False
          show ?thesis
          proof (cases "index_snapshots (run_old run) index - run_targets run = {}")
            case True
            with position key_def False show ?thesis
              by (simp add: delete_done_shard_generations_def remove_snapshots_def)
          next
            case no_drop: False
            show ?thesis
            proof (cases "rewrite_updates rewrite_map key")
              case None
              with position no_drop key_def have gen_eq: "delete_done_shard_generations member_data key
                                                          = delete_done_shard_generations (run_old run) key"
                by (simp add: delete_done_shard_generations_def remove_snapshots_def)
              from differs' gen_eq have differs_old: "repository_shard_generations (system_sip sys') key
                                                        \<noteq> delete_done_shard_generations (run_old run) key" by simp
              from copy_relation_step[OF guarantee chain held_ok chosen step data_used_generation[OF old_used, of key]
                  hand_old cases differs_old]
              show ?thesis using gen_eq common by simp
            next
              case (Some update)
              show ?thesis
              proof (cases update)
                case Deleted_shard_generation
                with position no_drop key_def Some False
                show ?thesis
                  by (simp add: delete_done_shard_generations_def remove_snapshots_def)
              next
                case (Updated_shard_generation uuid)
                with Some have updates: "rewrite_updates rewrite_map key = Some (Updated_shard_generation uuid)" by simp
                from updates obtain retained_files blobs where entry: "rewrite_map key
                       = Some (Shard_rewritten (Updated_shard_generation uuid) retained_files blobs)"
                  by (cases "rewrite_map key") (auto simp: rewrite_updates_def split: shard_progress.splits)
                from position no_drop key_def updates
                have gen_eq: "delete_done_shard_generations member_data key
                                                                    = Shard_generation uuid"
                  by (simp add: delete_done_shard_generations_def remove_snapshots_def)
                from old_present[of key] have old_present_key:
                  "generation_entries
                       (system_store (system_common sys))
                       key
                       (delete_done_shard_generations (run_old run) key) \<noteq> None" .
                from retained[unfolded link_delete_retained_def, rule_format, OF pos entry]
                have old_used_key: "delete_done_shard_generations (run_old run) key \<in> used_generations sys"
                  and subset: "\<forall>listing. generation_entries
                                             (system_store (system_common sys))
                                             key
                                             (delete_done_shard_generations (run_old run) key)
                                         =
                                          Some listing
                                  \<longrightarrow> retained_files \<subseteq>\<^sub>m listing"
                  and new_part: "\<forall>uuid'. Updated_shard_generation uuid = Updated_shard_generation uuid'
                                    \<longrightarrow> Shard_generation uuid' \<in> used_generations sys
                                      \<and> (\<forall>listing. generation_entries
                                                       (system_store (system_common sys))
                                                       key
                                                       (Shard_generation uuid')
                                                   =
                                                    Some listing
                                                      \<longrightarrow> listing = retained_files)"
                  by blast+
                from new_part have new_used: "Shard_generation uuid \<in> used_generations sys"
                  and new_listing: "\<forall>listing. generation_entries
                                                  (system_store (system_common sys))
                                                  key
                                                  (Shard_generation uuid)
                                              =
                                               Some listing
                                                      \<longrightarrow> listing = retained_files" by blast+
                have pos_disj: "system_delete sys = Some (Rewrite_shards run rewrite_map)
                                \<or> (\<exists>new_data. system_delete sys
                                       = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   new_data))" using pos by blast
                from unheld[unfolded link_delete_unheld_def, rule_format, OF pos_disj entry]
                have u0: "\<not> shard_held (system_sip sys) key (Shard_generation uuid)" .
                have u: "unheld_generation (system_sip sys) key (Shard_generation uuid)"
                  using u0 by (simp add: unheld_generation_def)
                from differs' gen_eq have d: "repository_shard_generations (system_sip sys') key \<noteq> Shard_generation uuid"
                  by simp
                from unheld_generation_step[OF guarantee step u disjI2[OF new_used] d] gen_eq
                have unheld': "unheld_generation
                                   (system_sip sys')
                                   key
                                   (delete_done_shard_generations member_data key)"
                  by simp
                have extends: "generation_extends
                                   (system_store (system_common sys'))
                                   key
                                   (delete_done_shard_generations member_data key)
                                   (repository_shard_generations (system_sip sys') key)"
                  unfolding generation_extends_def
                proof (intro allI impI)
                  fix listing_new listing_copy
                  assume ln: "generation_entries
                                  (system_store (system_common sys'))
                                  key
                                  (delete_done_shard_generations member_data key)
                              =
                               Some listing_new"
                    and lc: "generation_entries
                                 (system_store (system_common sys'))
                                 key
                                 (repository_shard_generations (system_sip sys') key)
                             =
                              Some listing_copy"
                  from ln gen_eq common new_listing
                  have lnr: "listing_new = retained_files" by simp
                  from old_present_key obtain listing_old where lo: "generation_entries
                                                                         (system_store (system_common sys))
                                                                         key
                                                                         (delete_done_shard_generations (run_old run) key)
                                                                     =
                                                                      Some listing_old" by blast
                  from subset lo have ret_old: "retained_files \<subseteq>\<^sub>m listing_old" by blast
                  have old_copy: "listing_old \<subseteq>\<^sub>m listing_copy"
                  proof (cases "repository_shard_generations (system_sip sys) key
                                  = delete_done_shard_generations (run_old run) key")
                    case True
                    with lc lo common copy_same have "listing_copy = listing_old" by simp
                    then show ?thesis by (simp add: map_le_def)
                  next
                    case False
                    from hand_old False have "generation_extends
                                                  (system_store (system_common sys))
                                                  key
                                                  (delete_done_shard_generations (run_old run) key)
                                                  (repository_shard_generations (system_sip sys) key)"
                      by simp
                    with lo lc common copy_same show ?thesis by (simp add: generation_extends_def)
                  qed
                  from map_le_trans[OF ret_old old_copy] lnr
                  show "listing_new \<subseteq>\<^sub>m listing_copy" by simp
                qed
                from extends unheld' show ?thesis by blast
              qed
            qed
          qed
        qed
      qed
qed

lemma copy_related_plain:
  assumes "repository_shard_generations (system_sip sys) key \<noteq> shard_gen
           \<longrightarrow> generation_extends
                 (system_store (system_common sys))
                 key
                 shard_gen
                 (repository_shard_generations (system_sip sys) key)
             \<and> unheld_generation (system_sip sys) key shard_gen"
  shows "copy_related sys key shard_gen"
  using assms by (cases "repository_shard_generations (system_sip sys) key = shard_gen") (auto simp: copy_related_def)

lemma copy_related_same_except_slot:
  assumes "same_except_slot (system_sip sys) (system_sip sys')" and "system_common sys' = system_common sys"
    and "copy_related sys key shard_gen"
  shows "copy_related sys' key shard_gen"
  using assms
  by (simp add: copy_related_def same_except_slot_def completed_holder_def unheld_generation_def shard_held_def)

text \<open>
  A generation of some data that is related to the master's copy stays related when the copy does not move,
  or moves only by the response to a failed finalize.
\<close>

lemma copy_related_keep:
  assumes guarantee: "system_guarantee sys" and chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and chosen: "link_generations_chosen sys" and step: "system_step participants sys sys'"
    and used: "shard_gen \<in> used_generations sys"
    and related: "copy_related sys key shard_gen"
    and cases: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key
                \<or> (\<exists>snapshot_id sip_after.
                      sip_step
                          (system_sip sys)
                          (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                          sip_after
                      \<and> system_sip sys' = sip_after)"
  shows "copy_related sys' key shard_gen"
proof (cases "restarted sys sys'")
  case True
  from copy_related_restart[OF chain held_ok True related]
  show ?thesis .
next
  case False
  then have not_restart: "\<not> restarted sys sys'" by simp
  show ?thesis
  proof (cases "completed_holder (system_sip sys) key shard_gen
                \<and> repository_shard_generations (system_sip sys) key \<noteq> shard_gen")
  case True
  then have holder: "completed_holder (system_sip sys) key shard_gen"
    and not_copy: "repository_shard_generations (system_sip sys) key \<noteq> shard_gen" by simp_all
  from system_step_holder_cases[OF guarantee step holder]
  show ?thesis
  proof (elim disjE exE)
    assume "completed_holder (system_sip sys') key shard_gen"
    then show ?thesis by (simp add: copy_related_def)
  next
    fix snapshot_id reported
    assume "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                (system_sip sys')"
    from holder_finalize_response[OF guarantee chain held_ok chosen step this holder used not_copy]
    show ?thesis .
  next
    fix snapshot_id
    assume "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                (system_sip sys')"
    from holder_finalize_response[OF guarantee chain held_ok chosen step this holder used not_copy]
    show ?thesis .
  next
    assume "restarted sys sys'"
    with not_restart show ?thesis by blast
  qed
next
  case False
  have hand: "repository_shard_generations (system_sip sys) key \<noteq> shard_gen
              \<longrightarrow> generation_extends
                    (system_store (system_common sys))
                    key
                    shard_gen
                    (repository_shard_generations (system_sip sys) key)
                \<and> unheld_generation (system_sip sys) key shard_gen"
    using related False by (auto simp: copy_related_def)
  show ?thesis
  proof (cases "repository_shard_generations (system_sip sys') key = shard_gen")
    case True
    then show ?thesis by (simp add: copy_related_def)
  next
    case differs': False
    from copy_relation_step[OF guarantee chain held_ok chosen step used hand cases differs']
    show ?thesis by (intro copy_related_plain) simp
  qed
  qed
qed

text \<open>
  While a delete executes no entry has a success, so the copy after a restart is the copy before.
\<close>

lemma restart_copy_executing:
  assumes "executing_queued sip" and "executing_deletion (deletions sip)"
  shows "restart_copy sip key = repository_shard_generations sip key"
proof -
  from assms have "no_success key (entries sip)"
    unfolding executing_queued_def no_success_def by fastforce
  from shard_chain_end_no_success[OF this, of "repository_shard_generations sip key"]
  show ?thesis by (simp add: restart_copy_end)
qed

lemma link_unresolved_copy_step:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys" and live: "live_set sys"
    and step: "system_step participants sys sys'"
  shows "link_unresolved_copy sys'"
  unfolding link_unresolved_copy_def
proof (intro allI impI)
  fix member_data
  assume member': "member_data \<in> system_unresolved sys'"
  from live have chain: "link_shard_chain sys" and held_ok: "link_held_ok sys" and unresolved: "link_unresolved sys"
    by (simp_all add: live_set_def live_set_held_def)
  from live have chosen: "link_generations_chosen sys" and typed: "link_store_typed sys"
    and handed: "link_handed_copy sys" and data: "link_finalize_data sys" and clinks: "container_links sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def)
  from clinks have register: "link_register_safe sys" by (simp add: container_links_def)
  from live have old: "link_old_data sys" by (simp add: live_set_def live_set_held_def live_set_base_def)
  from unresolved have roots: "link_unresolved_roots sys" and unresolved_copy: "link_unresolved_copy sys"
    and retained: "link_delete_retained sys" and unheld: "link_delete_unheld sys"
    by (simp_all add: link_unresolved_def)
  from chosen have distinct_news: "news_distinct sys" by (simp add: link_generations_chosen_def)
  note grow = used_generations_grow[OF guarantee distinct_news step]
  have at_to_used: "\<And>data0. data_generations_used (used_generations sys) data0
                    \<Longrightarrow> data_generations_used (used_generations sys') data0"
    by (rule data_generations_used_mono[OF _ grow])
  show "data_generations_used (used_generations sys') member_data
        \<and> (\<forall>key. copy_related sys' key (delete_done_shard_generations member_data key))"
  proof (cases "member_data \<notin> system_unresolved sys")
    case False
    then have member: "member_data \<in> system_unresolved sys" by simp
    then have ne: "system_unresolved sys \<noteq> {}" by blast
    from roots ne have quiet: "root_resolving_operation (root_operation (system_root sys))"
      by (simp add: link_unresolved_roots_def)
    from unresolved_copy[unfolded link_unresolved_copy_def, rule_format, OF member]
    have used: "data_generations_used (used_generations sys) member_data"
      and rest: "\<forall>key. copy_related sys key (delete_done_shard_generations member_data key)"
      by simp_all
    note moves = copy_moves_only_by_failed_finalize[OF step quiet]
    have used': "data_generations_used (used_generations sys') member_data"
      using used by (rule at_to_used)
    show ?thesis
    proof (rule conjI[OF used'], rule allI)
      fix key
      show "copy_related sys' key (delete_done_shard_generations member_data key)"
      proof (cases "restarted sys sys'")
        case True
        from copy_related_restart[OF chain held_ok True rest[rule_format, of key]]
        show ?thesis .
      next
        case False
        from moves False have cases: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key
                                      \<or> (\<exists>snapshot_id sip_after.
                                            sip_step
                                                (system_sip sys)
                                                (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                                                sip_after
                                            \<and> system_sip sys' = sip_after)"
          by auto
        from copy_related_keep[OF guarantee chain held_ok chosen step data_used_generation[OF used, of key]
            rest[rule_format, of key] cases]
        show ?thesis .
      qed
    qed
  next
    case True
    from new_member_cases[OF True member' roots old step]
    show ?thesis
    proof (elim disjE)
      assume "\<exists>snapshot_id expected existing sip_after.
                system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                member_data)
                \<and> root_operation (system_root sys) = Some Fail_publish
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> sip_step
                      (system_sip sys)
                      (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                      sip_after
                \<and> system_sip sys' = sip_after
                \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys
                \<and> system_finalize sys' = None
                \<and> system_delete sys' = system_delete sys"
      then obtain snapshot_id expected existing sip_after where
        pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              member_data)"
        and op: "root_operation (system_root sys) = Some Fail_publish"
        and lt: "generation (system_metadata (system_common sys))
                 < pending_generation (system_metadata (system_common sys))"
        and sip: "sip_step
                      (system_sip sys)
                      (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                      sip_after"
        and sipeq: "system_sip sys' = sip_after" and common: "system_common sys' = system_common sys" by blast
      from establish_old_data[OF roots op lt, unfolded old_data_awaiting_def] pos
      have "register_data sys = Some existing" by blast
      then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                       = Some existing"
        using register by (simp add: register_data_def link_register_safe_def)
      from chosen pos have used: "data_generations_used (used_generations sys) existing
                                  \<and> data_generations_used (used_generations sys) member_data"
        by (simp add: link_generations_chosen_def finalize_generations_used_def)
      from link_finalize_data_await[OF data pos] obtain entry0 where entry0: "entry0 \<in> set (entries (system_sip sys))"
        "snapshot entry0 = snapshot_id"
        "\<forall>key. delete_done_shard_generations member_data key =
           (case shards entry0 key of
              Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
            | _ \<Rightarrow> delete_done_shard_generations existing key)"
        by (auto simp: finalize_data_from_entry_def)
      from sip_step_finalize_failed_copy[OF sip] obtain before entry after where
        entries: "entries (system_sip sys) = before @ entry # after" "snapshot entry = snapshot_id"
        and copy': "repository_shard_generations sip_after =
           (\<lambda>key. case shards entry key of
                    Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                  | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by blast
      from guarantee have distinct: "distinct_snapshots (system_sip sys)"
        by (simp add: system_guarantee_def sip_guarantee_def)
      from entries entry0 have "entry0 = entry"
        using distinct_snapshots_same[OF distinct entry0(1)] by auto
      have used': "data_generations_used (used_generations sys') member_data"
        using used by (blast intro: at_to_used)
      show ?thesis
      proof (rule conjI[OF used'], rule allI)
        fix key
        from copy' sipeq have c3: "repository_shard_generations (system_sip sys') key =
            (case shards entry key of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by simp
        have e3: "delete_done_shard_generations member_data key =
            (case shards entry key of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> delete_done_shard_generations existing key)"
          using spec[OF entry0(3), of key] \<open>entry0 = entry\<close> by simp
        show "copy_related sys' key (delete_done_shard_generations member_data key)"
        proof (cases "\<exists>success. shards entry key = Some (Shard_Snapshot_Status.Shard_success success)")
          case True
          then obtain success where "shards entry key = Some (Shard_Snapshot_Status.Shard_success success)" by blast
          with c3 e3 show ?thesis by (simp add: copy_related_def)
        next
          case False
          have ns: "\<And>fallback. (case shards entry key of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success | _ \<Rightarrow> (fallback :: shard_generation)) = fallback"
            using False by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
          from c3 ns have k1: "repository_shard_generations (system_sip sys') key
              = repository_shard_generations (system_sip sys) key" by metis
          from e3 ns have k2: "delete_done_shard_generations member_data key = delete_done_shard_generations existing key"
            by metis
          have cases: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key
                       \<or> (\<exists>snapshot_id sip_after.
                             sip_step
                                 (system_sip sys)
                                 (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                                 sip_after
                             \<and> system_sip sys' = sip_after)" using k1 by blast
          from copy_related_keep[OF guarantee chain held_ok chosen step data_used_generation[OF conjunct1[OF used], of key]
              handed[unfolded link_handed_copy_def, rule_format, OF at, of key] cases]
          show ?thesis using k2 by simp
        qed
      qed
    next
      assume "\<exists>run rewrite_map sip_after.
                system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              member_data)
                \<and> root_operation (system_root sys) = Some Fail_publish
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> sip_step (system_sip sys) (Some Receive_delete_failed) sip_after
                \<and> system_sip sys' = sip_after
                \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys
                \<and> system_delete sys' = None
                \<and> system_finalize sys' = system_finalize sys"
      then obtain run rewrite_map sip_after where
        pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            run
                                            rewrite_map
                                            member_data)"
        and op: "root_operation (system_root sys) = Some Fail_publish"
        and lt: "generation (system_metadata (system_common sys))
                 < pending_generation (system_metadata (system_common sys))"
        and sip: "sip_step (system_sip sys) (Some Receive_delete_failed) sip_after"
        and sipeq: "system_sip sys' = sip_after" and common: "system_common sys' = system_common sys" by blast
      from establish_old_data[OF roots op lt, unfolded old_data_awaiting_def] pos
      have reg: "register_data sys = Some (run_old run)" by blast
      from chosen pos have used: "data_generations_used (used_generations sys) member_data"
        by (simp_all add: link_generations_chosen_def delete_generations_used_def)
      have quiet_event: "\<forall>snapshot_id reported. Some Receive_delete_failed
                           \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
        "\<forall>reported shards. Some Receive_delete_failed \<noteq> Some (Receive_delete_published reported shards)"
        "\<forall>snapshot_id. Some Receive_delete_failed \<noteq> Some (Receive_finalize_response (Finalize_failed snapshot_id))"
        by simp_all
      from sip_step_copy_stays[OF sip quiet_event] sipeq
      have copy_same: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
        by simp
      have used': "data_generations_used (used_generations sys') member_data"
        using used by (rule at_to_used)
      from sip have executing: "executing_deletion (deletions (system_sip sys))"
        by (cases rule: sip_step.cases) (auto simp: executing_deletion_def)
      have store_same_c: "system_store (system_common sys') = system_store (system_common sys)" by (simp add: common)
      note plain = delete_await_copy[OF guarantee chain held_ok chosen typed retained unheld register handed executing step
          pos reg store_same_c copy_same]
      show ?thesis
      proof (rule conjI[OF used'], rule allI)
        fix key
        show "copy_related sys' key (delete_done_shard_generations member_data key)"
          by (rule copy_related_plain) (use plain in blast)
      qed
    next
      assume "\<exists>snapshot_id expected existing.
                system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                member_data)
                \<and> old_data_awaiting sys
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> same_except_slot (system_sip sys) (system_sip sys')
                \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys
                \<and> system_finalize sys' = None
                \<and> system_delete sys' = None
                \<and> takeover_allowed sys"
      then obtain snapshot_id expected existing where
        pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              member_data)"
        and oda: "old_data_awaiting sys"
        and same: "same_except_slot (system_sip sys) (system_sip sys')"
        and common: "system_common sys' = system_common sys"
        and allowed: "takeover_allowed sys" by blast
      from oda pos have "register_data sys = Some existing" by (simp add: old_data_awaiting_def)
      then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                       = Some existing"
        using register by (simp add: register_data_def link_register_safe_def)
      from chosen pos have used: "data_generations_used (used_generations sys) existing
                                  \<and> data_generations_used (used_generations sys) member_data"
        by (simp add: link_generations_chosen_def finalize_generations_used_def)
      from link_finalize_data_await[OF data pos] obtain entry0 where entry0: "entry0 \<in> set (entries (system_sip sys))"
        "snapshot entry0 = snapshot_id" "completed entry0"
        "\<forall>key. delete_done_shard_generations member_data key =
           (case shards entry0 key of
              Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
            | _ \<Rightarrow> delete_done_shard_generations existing key)"
        by (auto simp: finalize_data_from_entry_def)
      from entry0(1) obtain before after where entries: "entries (system_sip sys) = before @ entry0 # after"
        by (auto dest: split_list)
      have used': "data_generations_used (used_generations sys') member_data"
        using used by (blast intro: at_to_used)
      from same have entries': "entries (system_sip sys') = entries (system_sip sys)"
        by (simp add: same_except_slot_def)
      show ?thesis
      proof (rule conjI[OF used'], rule allI)
        fix key
        have e4: "delete_done_shard_generations member_data key =
            (case shards entry0 key of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> delete_done_shard_generations existing key)"
          using spec[OF entry0(4), of key] by simp
        show "copy_related sys' key (delete_done_shard_generations member_data key)"
        proof (cases "\<exists>success. shards entry0 key = Some (Shard_Snapshot_Status.Shard_success success)")
          case True
          then obtain success where success: "shards entry0 key = Some (Shard_Snapshot_Status.Shard_success success)"
            by blast
          from allowed[unfolded takeover_allowed_def, rule_format, OF conjI[OF pos conjI[OF entries entry0(2)]]]
          have "\<forall>earlier \<in> set before. \<forall>shard_gen earlier_gen. shards entry0 key
                  = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                  \<longrightarrow> shards earlier key \<noteq> Some (Shard_Snapshot_Status.Shard_success earlier_gen)" by blast
          with success have earlier: "no_success key before" by (auto simp: no_success_def)
          from entries' entries have entries2: "entries (system_sip sys') = before @ entry0 # after" by simp
          from completed_holder_intro[OF entries2 entry0(3) success earlier]
          have "completed_holder (system_sip sys') key success" .
          with success e4 show ?thesis by (simp add: copy_related_def)
        next
          case False
          have ns: "\<And>fallback. (case shards entry0 key of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success | _ \<Rightarrow> (fallback :: shard_generation)) = fallback"
            using False by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
          from e4 ns have k2: "delete_done_shard_generations member_data key = delete_done_shard_generations existing key"
            by metis
          from copy_related_same_except_slot[OF same common
              handed[unfolded link_handed_copy_def, rule_format, OF at, of key]]
          show ?thesis using k2 by simp
        qed
      qed
    next
      assume "\<exists>run rewrite_map.
                system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              member_data)
                \<and> old_data_awaiting sys
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> same_except_slot (system_sip sys) (system_sip sys')
                \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys
                \<and> system_finalize sys' = None
                \<and> system_delete sys' = None"
      then obtain run rewrite_map where
        pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            run
                                            rewrite_map
                                            member_data)"
        and oda: "old_data_awaiting sys"
        and same: "same_except_slot (system_sip sys) (system_sip sys')"
        and common: "system_common sys' = system_common sys" by blast
      from oda pos have reg: "register_data sys = Some (run_old run)" by (auto simp: old_data_awaiting_def)
      from chosen pos have used: "data_generations_used (used_generations sys) member_data"
        by (simp_all add: link_generations_chosen_def delete_generations_used_def)
      have used': "data_generations_used (used_generations sys') member_data"
        using used by (rule at_to_used)
      from same have copy_same: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
        by (simp add: same_except_slot_def)
      from live have links: "snapshot_links sys"
        by (simp add: live_set_def live_set_held_def live_set_base_def)
      then have "link_delete_slot sys" by (simp add: snapshot_links_def)
      from this[unfolded link_delete_slot_def, rule_format, OF pos]
      have "\<exists>expected. write_task (system_sip sys) = Write_deleting expected" by simp
      then obtain expected where slot: "write_task (system_sip sys) = Write_deleting expected" by blast
      from guarantee have exclusion: "exclusion (system_sip sys)" by (simp add: system_guarantee_def sip_guarantee_def)
      from exclusion slot have executing: "executing_deletion (deletions (system_sip sys))"
        by (simp add: exclusion_def write_slot_exclusion_def)
      have store_same_c: "system_store (system_common sys') = system_store (system_common sys)" by (simp add: common)
      note plain = delete_await_copy[OF guarantee chain held_ok chosen typed retained unheld register handed executing step
          pos reg store_same_c copy_same]
      show ?thesis
      proof (rule conjI[OF used'], rule allI)
        fix key
        show "copy_related sys' key (delete_done_shard_generations member_data key)"
          by (rule copy_related_plain) (use plain in blast)
      qed
    next
      assume "\<exists>snapshot_id expected existing.
                system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                member_data)
                \<and> old_data_awaiting sys
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> restarted sys sys'"
      then obtain snapshot_id expected existing where
        pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              member_data)"
        and oda: "old_data_awaiting sys" and rs: "restarted sys sys'" by blast
      note eff = restarted_effects[OF rs]
      from oda pos have "register_data sys = Some existing" by (simp add: old_data_awaiting_def)
      then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                       = Some existing"
        using register by (simp add: register_data_def link_register_safe_def)
      from chosen pos have used: "data_generations_used (used_generations sys) existing
                                  \<and> data_generations_used (used_generations sys) member_data"
        by (simp add: link_generations_chosen_def finalize_generations_used_def)
      from link_finalize_data_await[OF data pos] obtain entry0 where entry0: "entry0 \<in> set (entries (system_sip sys))"
        "\<forall>key. delete_done_shard_generations member_data key =
           (case shards entry0 key of
              Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
            | _ \<Rightarrow> delete_done_shard_generations existing key)"
        by (auto simp: finalize_data_from_entry_def)
      have used': "data_generations_used (used_generations sys') member_data"
        using used by (blast intro: at_to_used)
      show ?thesis
      proof (rule conjI[OF used'], rule allI)
        fix key
        have e4: "delete_done_shard_generations member_data key =
            (case shards entry0 key of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> delete_done_shard_generations existing key)"
          using spec[OF entry0(2), of key] by simp
        show "copy_related sys' key (delete_done_shard_generations member_data key)"
        proof (cases "\<exists>success. shards entry0 key = Some (Shard_Snapshot_Status.Shard_success success)")
          case True
          then obtain success where success: "shards entry0 key = Some (Shard_Snapshot_Status.Shard_success success)"
            by blast
          show ?thesis
          proof (cases "restart_copy (system_sip sys) key = success")
            case True
            with success e4 eff(4) show ?thesis by (simp add: copy_related_def)
          next
            case differs: False
            have unheld': "unheld_generation (system_sip sys') key success"
              using differs eff(4,5) by (simp add: unheld_generation_def shard_held_def)
            from restart_copy_extends_success[OF chain held_ok entry0(1) success] eff(2,4) unheld'
            have "copy_related sys' key success" by (simp add: copy_related_def)
            with success e4 show ?thesis by simp
          qed
        next
          case False
          have ns: "\<And>fallback. (case shards entry0 key of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success | _ \<Rightarrow> (fallback :: shard_generation)) = fallback"
            using False by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
          from e4 ns have k2: "delete_done_shard_generations member_data key = delete_done_shard_generations existing key"
            by metis
          from copy_related_restart[OF chain held_ok rs
              handed[unfolded link_handed_copy_def, rule_format, OF at, of key]]
          show ?thesis using k2 by simp
        qed
      qed
    next
      assume "\<exists>run rewrite_map.
                system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              member_data)
                \<and> old_data_awaiting sys
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> restarted sys sys'"
      then obtain run rewrite_map where
        pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            run
                                            rewrite_map
                                            member_data)"
        and oda: "old_data_awaiting sys" and rs: "restarted sys sys'" by blast
      note eff = restarted_effects[OF rs]
      from oda pos have reg: "register_data sys = Some (run_old run)" by (auto simp: old_data_awaiting_def)
      from chosen pos have used: "data_generations_used (used_generations sys) member_data"
        by (simp_all add: link_generations_chosen_def delete_generations_used_def)
      have used': "data_generations_used (used_generations sys') member_data"
        using used by (rule at_to_used)
      from live have links: "snapshot_links sys"
        by (simp add: live_set_def live_set_held_def live_set_base_def)
      then have "link_delete_slot sys" by (simp add: snapshot_links_def)
      from this[unfolded link_delete_slot_def, rule_format, OF pos]
      have "\<exists>expected. write_task (system_sip sys) = Write_deleting expected" by simp
      then obtain expected where slot: "write_task (system_sip sys) = Write_deleting expected" by blast
      from guarantee have exclusion: "exclusion (system_sip sys)" and queued: "executing_queued (system_sip sys)"
        by (simp_all add: system_guarantee_def sip_guarantee_def)
      from exclusion slot have executing: "executing_deletion (deletions (system_sip sys))"
        by (simp add: exclusion_def write_slot_exclusion_def)
      from restart_copy_executing[OF queued executing] eff(4)
      have copy_same: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
        by (rule_tac ext) simp
      note plain = delete_await_copy[OF guarantee chain held_ok chosen typed retained unheld register handed executing step
          pos reg eff(2) copy_same]
      show ?thesis
      proof (rule conjI[OF used'], rule allI)
        fix key
        show "copy_related sys' key (delete_done_shard_generations member_data key)"
          by (rule copy_related_plain) (use plain in blast)
      qed
    qed
  qed
qed

lemma link_unresolved_step:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys" and live: "live_set sys"
    and base': "live_set_base sys'"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and fg': "finalizer_guarantee (system_finalize sys') (finalize_view (system_common sys'))"
    and step: "system_step participants sys sys'"
  shows "link_unresolved sys'"
proof -
  from live have chain_ok: "link_held_ok sys" and unresolved: "link_unresolved sys"
    by (simp_all add: live_set_def live_set_held_def)
  from live have links: "snapshot_links sys"
    and old: "link_old_data sys" and restores: "link_restores sys" and targets: "link_delete_targets sys"
    and old_rows: "link_restore_rows sys" and finalize_data: "link_finalize_data sys"
    and chosen: "link_generations_chosen sys" and fresh: "link_rewrites_fresh sys"
    and unused: "link_cleanup_unused sys" and clinks: "container_links sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def)
  from clinks have register: "link_register_safe sys" and root_data: "link_root_data sys"
    by (simp_all add: container_links_def)
  from links have slots: "link_finalize_slot sys" "link_delete_slot sys" by (simp_all add: snapshot_links_def)
  from unresolved have roots: "link_unresolved_roots sys" and rows: "link_unresolved_rows sys"
    and cleanup: "link_unresolved_cleanup sys" and shape: "link_unresolved_shape sys"
    and retained: "link_delete_retained sys" and unheld: "link_delete_unheld sys"
    by (simp_all add: link_unresolved_def)
  note roots' = link_unresolved_roots_step[OF guarantee roots root_data slots old rg' step]
  note rows' = link_unresolved_rows_step[OF guarantee roots old restores targets rows old_rows rg' step]
  note cleanup' = link_unresolved_cleanup_step[OF guarantee roots old cleanup fresh unused register rg' step]
  note shape' = link_unresolved_shape_step[OF guarantee roots shape finalize_data old rg' step]
  note copy' = link_unresolved_copy_step[OF reachable guarantee live step]
  note retained' = link_delete_retained_step[OF guarantee chosen retained step]
  note unheld' = link_delete_unheld_step[OF guarantee chosen retained chain_ok unheld step]
  from roots' rows' cleanup' shape' copy' retained' unheld'
  show ?thesis by (simp add: link_unresolved_def)
qed

end
