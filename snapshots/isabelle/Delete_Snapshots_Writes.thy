theory Delete_Snapshots_Writes
  imports Delete_Snapshots_Steps
begin

section \<open>The delete's write, request and report keep the guarantee\<close>

text \<open>
  The rest of the local-step obligation: the write of a new shard generation blob, the build of the
  data and the request to the root protocol, the publication, the report and the hand-over of the
  removal list. The write is the only step that adds a blob. It satisfies the rely, so the clauses
  for the position it leaves follow from the environment obligation, and the new position adds the
  clauses of the shard it finished.
\<close>

subsection \<open>A write of a fresh blob satisfies the rely\<close>

lemma delete_rely_extends:
  assumes "store_extends (delete_store shared) (delete_store shared')"
    and "chosen_uuids shared \<subseteq> chosen_uuids shared'"
    and "overwrote_blob shared' \<longrightarrow> overwrote_blob shared"
    and "\<forall>blob_name uuid. delete_store shared' blob_name \<noteq> None
           \<longrightarrow> blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared'"
  shows "delete_rely local shared shared'"
proof -
  have present: "\<And>blob_name. delete_store shared blob_name \<noteq> None
                   \<Longrightarrow> delete_store shared' blob_name \<noteq> None"
    using assms(1) by (simp add: store_extends_def)
  have expected: "rely_delete_expected_stays local shared shared'"
    unfolding rely_delete_expected_stays_def
  proof (intro allI impI)
    fix position expected repository_data
    assume "local = Some position" and "delete_position_expected position = Some expected"
      and data: "repository_data_at (delete_store shared) expected = Some repository_data"
    from repository_data_at_extends[OF assms(1) data]
    have
      data': "repository_data_at (delete_store shared') expected = Some repository_data" .
    show "(expected \<noteq> empty_repo_gen \<longrightarrow> delete_store shared' (Index_generation_blob expected) \<noteq> None)
          \<and> (\<forall>blob_name \<in> reachable_blobs (delete_store shared) repository_data.
                delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None)"
    proof (intro conjI impI ballI)
      assume "expected \<noteq> empty_repo_gen"
      from root_blob_data[OF data' this] show "delete_store shared' (Index_generation_blob expected) \<noteq> None"
        by simp
    next
      fix blob_name
      assume "delete_store shared blob_name \<noteq> None"
      then show "delete_store shared' blob_name \<noteq> None" using present by blast
    qed
  qed
  have references: "rely_delete_references_stay local shared shared'"
    unfolding rely_delete_references_stay_def using present by blast
  have once: "rely_delete_blobs_write_once shared shared'"
    unfolding rely_delete_blobs_write_once_def using assms(1) by (auto simp: store_extends_def)
  have fresh: "rely_delete_fresh shared shared'"
    unfolding rely_delete_fresh_def using assms(2,3,4) by blast
  from expected references once fresh show ?thesis by (simp add: delete_rely_def)
qed

subsection \<open>The write of a shard generation blob\<close>

lemma delete_write_shard_generation_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_write_shard_generation key local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof -
  from assms(2) obtain run rewrite_map names entries new_uuid response repository_store' where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and read: "rewrite_map key = Some (Shard_read names entries)"
    and fresh: "new_uuid \<notin> chosen_uuids shared"
    and written: "(Write_succeeded, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob (fst key) (snd key) new_uuid)
            (Shard_generation_content
               (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))
            (delete_store shared)"
    and local': "local' = Some (Rewrite_shards
                                  run
                                  (rewrite_map(key \<mapsto>
                                     Shard_rewritten
                                         (Updated_shard_generation new_uuid)
                                         (retain_entries
                                            (surviving_names
                                                 (run_old run)
                                                 (run_targets run)
                                                 (fst key))
                                            entries)
                                         (shard_removal_blobs
                                              (index_snapshots (run_old run) (fst key) - run_targets run)
                                              (retain_entries
                                                 (surviving_names
                                                      (run_old run)
                                                      (run_targets run)
                                                      (fst key))
                                                 entries)
                                              names))))"
    and shared': "shared' = shared\<lparr>
      delete_store   := repository_store',
      chosen_uuids   := insert new_uuid (chosen_uuids shared),
      overwrote_blob := (overwrote_blob shared
                         \<or> delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) \<noteq> None)
    \<rparr>"
    by (auto simp: delete_write_shard_generation_def)
  define new_blob where "new_blob = Shard_generation_blob (fst key) (snd key) new_uuid"
  define retained where "retained = retain_entries
                           (surviving_names (run_old run) (run_targets run) (fst key)) entries"
  from assms(1) have overwritten: "\<not> overwrote_blob shared" and used: "delete_uuid_blobs_used shared"
    by (simp_all add: delete_guarantee_def)
  have absent: "delete_store shared new_blob = None"
  proof (rule ccontr)
    assume "delete_store shared new_blob \<noteq> None"
    moreover have "blob_uuid new_blob = Some new_uuid" by (simp add: new_blob_def)
    ultimately have "new_uuid \<in> chosen_uuids shared"
      using used unfolding delete_uuid_blobs_used_def by blast
    with fresh show False by blast
  qed
  from write_blob_overwrite[OF written[folded new_blob_def retained_def]]
  have store: "repository_store' = (delete_store shared)(new_blob \<mapsto> Shard_generation_content retained)"
    by simp
  have extends: "store_extends (delete_store shared) repository_store'"
    using store absent store_extends_write by simp
  have shared'_fields: "delete_store shared' = repository_store'"
    "chosen_uuids shared' = insert new_uuid (chosen_uuids shared)"
    "overwrote_blob shared' = overwrote_blob shared"
    using shared' absent overwritten by (simp_all add: new_blob_def)
  have rely: "delete_rely local shared shared'"
  proof (rule delete_rely_extends)
    show "store_extends (delete_store shared) (delete_store shared')"
      using extends shared'_fields by simp
    show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using shared'_fields by auto
    show "overwrote_blob shared' \<longrightarrow> overwrote_blob shared" using shared'_fields by simp
    show "\<forall>blob_name uuid. delete_store shared' blob_name \<noteq> None
            \<longrightarrow> blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared'"
    proof (intro allI impI)
      fix blob_name uuid
      assume present: "delete_store shared' blob_name \<noteq> None" and name: "blob_uuid blob_name = Some uuid"
      show "uuid \<in> chosen_uuids shared'"
      proof (cases "blob_name = new_blob")
        case True
        with name have "uuid = new_uuid" by (simp add: new_blob_def)
        then show ?thesis using shared'_fields by simp
      next
        case False
        with present store shared'_fields have "delete_store shared blob_name \<noteq> None" by simp
        with used name have "uuid \<in> chosen_uuids shared"
          unfolding delete_uuid_blobs_used_def by blast
        then show ?thesis using shared'_fields by simp
      qed
    qed
  qed
  from delete_guarantee_after_rely[OF assms(1) rely]
  have
    guarantee': "delete_guarantee local shared'" .
  from delete_guarantee_position[OF guarantee' position]
  obtain
    nonempty: "run_targets run \<noteq> {}" and member: "run_targets run \<subseteq> snapshots (run_old run)"
    and data: "repository_data_at (delete_store shared') (run_expected run) = Some (run_old run)"
    and refs: "references_present (delete_store shared') (run_old run)"
    and sound: "delete_data_sound (delete_store shared') (run_old run)"
    and complete: "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None"
    and progress: "\<forall>key progress. rewrite_map key = Some progress
          \<longrightarrow> key \<in> shards_to_rewrite (run_old run) (run_targets run)
            \<and> shard_progress_ok shared' run key progress"
    by (auto simp only: delete_position_ok.simps)
  from delete_guarantee_position[OF assms(1) position]
  have
    "\<forall>key progress. rewrite_map key = Some progress
          \<longrightarrow> shard_progress_ok shared run key progress"
    by (auto simp only: delete_position_ok.simps)
  with read have listing_old: "listing_ok shared key names" by fastforce
  from progress read have read_ok: "shard_progress_ok shared' run key (Shard_read names entries)"
    and key: "key \<in> shards_to_rewrite (run_old run) (run_targets run)" by blast+
  from read_ok have listing: "listing_ok shared' key names"
    and old_entries: "old_shard_entries
                          (delete_store shared')
                          (run_old run)
                          (fst key)
                          (snd key)
                          entries"
    and nonempty_retained: "\<not> entries_empty retained"
    by (simp_all add: retained_def)
  have new_blob_absent_from_names: "new_blob \<notin> names"
  proof
    assume "new_blob \<in> names"
    with listing_old have "new_uuid \<in> chosen_uuids shared"
      by (auto simp: listing_ok_def new_blob_def)
    with fresh show False by blast
  qed
  have key_ok: "shard_progress_ok
                    shared'
                    run
                    key
                    (Shard_rewritten
                         (Updated_shard_generation new_uuid)
                         retained
                         (shard_removal_blobs
                              (index_snapshots (run_old run) (fst key) - run_targets run)
                              retained
                              names))"
  proof -
    have matches: "rewrite_matches
                       (delete_store shared')
                       (run_old run)
                       (run_targets run)
                       (fst key)
                       (snd key)
                       (Updated_shard_generation new_uuid)
                       retained"
      unfolding rewrite_matches_def
      using old_entries nonempty_retained store shared'_fields retained_def new_blob_def by auto
    have "\<exists>names'. listing_ok shared' key names'
                   \<and> rewrite_matches
                         (delete_store shared')
                         (run_old run)
                         (run_targets run)
                         (fst key)
                         (snd key)
                         (Updated_shard_generation new_uuid)
                         retained
                   \<and> shard_removal_blobs
                         (index_snapshots (run_old run) (fst key) - run_targets run)
                         retained
                         names
                     =
                      shard_removal_blobs
                          (index_snapshots (run_old run) (fst key) - run_targets run)
                          retained
                          names'
                   \<and> (\<forall>uuid. Updated_shard_generation new_uuid = Updated_shard_generation uuid
                         \<longrightarrow> Shard_generation_blob (fst key) (snd key) uuid \<notin> names'
                           \<and> uuid \<in> chosen_uuids shared')"
      using listing matches new_blob_absent_from_names shared'_fields new_blob_def
      by (intro exI[of _ names] conjI) auto
    then show ?thesis by simp
  qed
  have "delete_position_ok shared' (Rewrite_shards
          run
          (rewrite_map(key \<mapsto>
             Shard_rewritten
                 (Updated_shard_generation new_uuid)
                 retained
                 (shard_removal_blobs
                      (index_snapshots (run_old run) (fst key) - run_targets run)
                      retained
                      names))))"
  proof -
    have "\<forall>key' \<in> shards_to_rewrite (run_old run) (run_targets run).
            (rewrite_map(key \<mapsto> Shard_rewritten
                                   (Updated_shard_generation new_uuid)
                                   retained
                                   (shard_removal_blobs
                                        (index_snapshots (run_old run) (fst key) - run_targets run)
                                        retained
                                        names))) key'
            \<noteq> None"
      using complete by auto
    moreover have "\<forall>key' progress.
            (rewrite_map(key \<mapsto> Shard_rewritten
                                   (Updated_shard_generation new_uuid)
                                   retained
                                   (shard_removal_blobs
                                        (index_snapshots (run_old run) (fst key) - run_targets run)
                                        retained
                                        names))) key'
              = Some progress
          \<longrightarrow> key' \<in> shards_to_rewrite (run_old run) (run_targets run)
            \<and> shard_progress_ok shared' run key' progress"
      using progress key key_ok by (auto split: if_splits)
    ultimately show ?thesis using nonempty member data refs sound by simp
  qed
  moreover from guarantee' have "\<not> overwrote_blob shared'" "delete_uuid_blobs_used shared'"
    by (simp_all add: delete_guarantee_def)
  ultimately show ?thesis using local' unfolding delete_guarantee_def
    by (simp add: retained_def)
qed

subsection \<open>What the removal list does not name\<close>

text \<open>
  The removal list of a delete whose shards are all rewritten names nothing the new data reaches,
  whatever generation the data is published as. The four pieces of the list are the stale root blobs
  and the index metadata blobs of removed snapshots, which no snapshot that stays names, the blobs of
  the rewritten shards, which the lemma of the data-level theory covers, and the dropped containers.
\<close>

lemma delete_removals_unreferenced:
  assumes sound: "history_sound (delete_store shared) (run_old run)"
    and progress: "\<forall>key progress. rewrite_map key = Some progress
          \<longrightarrow> shard_progress_ok shared run key progress"
  shows "removals_unreferenced
             (delete_store shared)
             (remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run))
             (delete_removals
                  run
                  rewrite_map
                  (remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run))
                  published
                  preserved)"
  unfolding removals_unreferenced_def
proof (intro allI impI)
  fix blob_name
  assume member: "blob_name \<in> fst (delete_removals
                                       run
                                       rewrite_map
                                       (remove_snapshots
                                            (run_targets run)
                                            (rewrite_updates rewrite_map)
                                            (run_old run))
                                       published
                                       preserved)
                  \<or> (\<exists>index. blob_index blob_name = Some index
                             \<and> index \<in> snd (delete_removals
                                                run
                                                rewrite_map
                                                (remove_snapshots
                                                     (run_targets run)
                                                     (rewrite_updates rewrite_map)
                                                     (run_old run))
                                                published
                                                preserved))"
  let ?new = "remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
  from member consider
      (stale) "blob_name \<in> stale_root_blobs ?new published (run_root_blobs run)"
    | (metadata) "blob_name \<in> unreferenced_index_metadata (run_old run) (run_targets run)"
    | (shard) "blob_name \<in> rewrite_removal_blobs rewrite_map"
    | (container) index where "blob_index blob_name = Some index"
        "index \<in> removed_containers ?new (run_containers run)"
    by (auto simp: delete_removals_def)
  then show "blob_name \<notin> reachable_blobs (delete_store shared) ?new"
  proof cases
    case stale
    then show ?thesis by (rule stale_root_blobs_unreferenced)
  next
    case metadata
    then show ?thesis by (rule unreferenced_index_metadata_unreferenced)
  next
    case shard
    then obtain key where in_case: "blob_name \<in> (case rewrite_map key of
                                          Some (Shard_rewritten update retained blobs) \<Rightarrow> blobs
                                        | _ \<Rightarrow> {})"
      unfolding rewrite_removal_blobs_def by blast
    then obtain update retained blobs where
      rewritten: "rewrite_map key = Some (Shard_rewritten update retained blobs)"
      and member: "blob_name \<in> blobs"
    proof (cases "rewrite_map key")
      case None
      with in_case show ?thesis by simp
    next
      case (Some progress)
      with in_case show ?thesis by (cases progress) (auto intro: that)
    qed
    obtain index shard_number where key: "key = (index, shard_number)" by (cases key)
    have ok: "shard_progress_ok shared run key (Shard_rewritten update retained blobs)"
      using progress rewritten by blast
    from ok obtain names where
      listing: "listing_ok shared key names"
      and matches: "rewrite_matches
                        (delete_store shared)
                        (run_old run)
                        (run_targets run)
                        (fst key)
                        (snd key)
                        update
                        retained"
      and blobs: "blobs = shard_removal_blobs
                              (index_snapshots (run_old run) (fst key) - run_targets run)
                              retained
                              names"
      and fresh: "\<forall>uuid. update = Updated_shard_generation uuid
            \<longrightarrow> Shard_generation_blob (fst key) (snd key) uuid \<notin> names \<and> uuid \<in> chosen_uuids shared"
      by (auto simp: shard_progress_ok.simps)
    from listing have names: "\<forall>blob_name \<in> names. blob_shard blob_name = Some (index, shard_number)"
      by (auto simp: listing_ok_def key)
    have updated: "rewrite_updates rewrite_map (index, shard_number) = Some update"
      using rewritten key by (simp add: rewrite_updates_def)
    have matches': "rewrite_matches
                        (delete_store shared)
                        (run_old run)
                        (run_targets run)
                        index
                        shard_number
                        update
                        retained"
      using matches key by simp
    have fresh': "\<forall>uuid. update = Updated_shard_generation uuid
                    \<longrightarrow> Shard_generation_blob index shard_number uuid \<notin> names"
      using fresh key by auto
    have "shard_removal_blobs (index_snapshots (run_old run) index - run_targets run) retained names
            \<inter> reachable_blobs (delete_store shared) ?new = {}"
      by (rule shard_removal_blobs_unreferenced[where updates = "rewrite_updates rewrite_map", OF sound names updated matches' fresh'])
    with member blobs key show ?thesis by auto
  next
    case (container index)
    then show ?thesis by (rule removed_containers_unreferenced)
  qed
qed

subsection \<open>The request, the publication, the report and the hand-over\<close>

lemma delete_send_write_index_gen_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_send_write_index_gen new_data expected local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof (rule delete_guarantee_with_position[OF assms(1)])
  from assms(2) show "shared' = shared" by (auto simp: delete_send_write_index_gen_def)
  fix position
  assume position': "local' = Some position"
  from assms(2) obtain run rewrite_map where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and rewritten: "shards_rewritten rewrite_map"
    and new_data: "new_data
                   = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    and local': "local' = Some (Await_publication run rewrite_map new_data)"
    by (auto simp: delete_send_write_index_gen_def)
  from delete_guarantee_position[OF assms(1) position]
  obtain
    member: "run_targets run \<subseteq> snapshots (run_old run)"
    and refs: "references_present (delete_store shared) (run_old run)"
    and sound: "delete_data_sound (delete_store shared) (run_old run)"
    and complete: "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None"
    and progress: "\<forall>key progress. rewrite_map key = Some progress
          \<longrightarrow> key \<in> shards_to_rewrite (run_old run) (run_targets run)
            \<and> shard_progress_ok shared run key progress"
    by (auto simp only: delete_position_ok.simps)
  from sound have history: "history_sound (delete_store shared) (run_old run)"
    by (simp add: delete_data_sound_def)
  have match: "\<And>index shard update. rewrite_updates rewrite_map (index, shard) = Some update
                 \<Longrightarrow> \<exists>retained. rewrite_matches
                                  (delete_store shared)
                                  (run_old run)
                                  (run_targets run)
                                  index
                                  shard
                                  update
                                  retained"
  proof -
    fix index shard update
    assume updated: "rewrite_updates rewrite_map (index, shard) = Some update"
    then obtain retained blobs where rewritten: "rewrite_map (index, shard) = Some (Shard_rewritten
                                                                                        update
                                                                                        retained
                                                                                        blobs)"
      by (auto simp: rewrite_updates_def split: option.splits shard_progress.splits)
    have ok: "shard_progress_ok shared run (index, shard) (Shard_rewritten update retained blobs)"
      using progress rewritten by blast
    then obtain names where
      "rewrite_matches
           (delete_store shared)
           (run_old run)
           (run_targets run)
           (fst (index, shard))
           (snd (index, shard))
           update
           retained"
      by (auto simp: shard_progress_ok.simps)
    then show "\<exists>retained. rewrite_matches
                              (delete_store shared)
                              (run_old run)
                              (run_targets run)
                              index
                              shard
                              update
                              retained" by auto
  qed
  have refs': "references_present (delete_store shared) new_data"
    unfolding new_data
    by (rule references_present_remove_snapshots[OF refs]) (use match in auto)
  have history': "history_sound (delete_store shared) new_data"
    unfolding new_data
    by (rule history_sound_remove_snapshots[OF history]) (use match in auto)
  have progress_ok: "\<forall>key progress. rewrite_map key = Some progress
          \<longrightarrow> shard_progress_ok shared run key progress"
    using progress by blast
  from position' local' have position_def: "position = Await_publication run rewrite_map new_data" by simp
  have removals: "\<forall>published preserved. removals_unreferenced
                                            (delete_store shared)
                                            new_data
                                            (delete_removals
                                                 run
                                                 rewrite_map
                                                 new_data
                                                 published
                                                 preserved)"
    unfolding new_data by (intro allI delete_removals_unreferenced[OF history progress_ok])
  have names: "inj_on snapshot_name_of (snapshots new_data)"
    using sound unfolding new_data delete_data_sound_def
    by (blast intro: remove_snapshots_names_unique)
  have in_shards: "rewrite_blobs_in_shards rewrite_map"
    unfolding rewrite_blobs_in_shards_def
  proof
    fix blob_name
    assume "blob_name \<in> rewrite_removal_blobs rewrite_map"
    then obtain key where "blob_name \<in> (case rewrite_map key of
                                          Some (Shard_rewritten update retained blobs) \<Rightarrow> blobs
                                        | _ \<Rightarrow> {})"
      unfolding rewrite_removal_blobs_def by blast
    then obtain update retained blobs where
      rewritten_key: "rewrite_map key = Some (Shard_rewritten update retained blobs)"
      and taken: "blob_name \<in> blobs"
      by (cases "rewrite_map key" rule: option.exhaust)
         (auto split: shard_progress.splits)
    from progress rewritten_key have "shard_progress_ok
                                          shared
                                          run
                                          key
                                          (Shard_rewritten update retained blobs)"
      by (cases key) blast
    then obtain names where
      listing: "listing_ok shared key names"
      and blobs: "blobs = shard_removal_blobs
                              (index_snapshots (run_old run) (fst key) - run_targets run)
                              retained
                              names"
      by (auto simp: shard_progress_ok.simps)
    from taken blobs have "blob_name \<in> names"
      by (auto simp: shard_removal_blobs_def split: if_splits)
    with listing show "blob_shard blob_name \<noteq> None" by (auto simp: listing_ok_def)
  qed
  have used: "delete_list_uuids_used shared run rewrite_map"
    unfolding delete_list_uuids_used_def
  proof (intro ballI allI impI)
    fix blob_name uuid
    assume member_blob: "blob_name \<in> unreferenced_index_metadata (run_old run) (run_targets run)
                                       \<union> rewrite_removal_blobs rewrite_map"
      and named: "blob_uuid blob_name = Some uuid"
    from assms(1) have uuids: "delete_uuid_blobs_used shared" by (simp add: delete_guarantee_def)
    from member_blob show "uuid \<in> chosen_uuids shared"
    proof
      assume "blob_name \<in> unreferenced_index_metadata (run_old run) (run_targets run)"
      then obtain index metadata_uuid snapshot_id where
        blob: "blob_name = Index_metadata_blob index metadata_uuid"
        and "snapshot_id \<in> run_targets run"
        and "index_meta_data_generations (run_old run) snapshot_id index = Some metadata_uuid"
        by (auto simp: unreferenced_index_metadata_def)
      with member have "blob_name \<in> referenced_blobs (run_old run)"
        by (auto simp: referenced_blobs_def snapshot_references_def)
      from referenced_blob_uuid_used[OF refs _ this named] uuids
      show ?thesis
        by (auto simp: delete_uuid_blobs_used_def)
    next
      assume "blob_name \<in> rewrite_removal_blobs rewrite_map"
      then obtain key where "blob_name \<in> (case rewrite_map key of
                                              Some (Shard_rewritten update retained blobs) \<Rightarrow> blobs
                                            | _ \<Rightarrow> {})"
        unfolding rewrite_removal_blobs_def by blast
      then obtain update retained blobs where
        rewritten_key: "rewrite_map key = Some (Shard_rewritten update retained blobs)"
        and taken: "blob_name \<in> blobs"
        by (cases "rewrite_map key" rule: option.exhaust)
           (auto split: shard_progress.splits)
      from progress rewritten_key have "shard_progress_ok
                                            shared
                                            run
                                            key
                                            (Shard_rewritten update retained blobs)"
        by (cases key) blast
      then obtain names where
        listing: "listing_ok shared key names"
        and blobs: "blobs = shard_removal_blobs
                                (index_snapshots (run_old run) (fst key) - run_targets run)
                                retained
                                names"
        by (auto simp: shard_progress_ok.simps)
      from taken blobs have "blob_name \<in> names"
        by (auto simp: shard_removal_blobs_def split: if_splits)
      with listing named show ?thesis by (auto simp: listing_ok_def)
    qed
  qed
  show "delete_position_ok shared position"
    using member names complete rewritten in_shards used new_data refs' history' removals
    by (simp add: position_def)
qed

lemma delete_receive_published_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_receive_published new_generation preserved local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof (rule delete_guarantee_with_position[OF assms(1)])
  from assms(2) show "shared' = shared" by (auto simp: delete_receive_published_def)
  fix position
  assume position': "local' = Some position"
  from assms(2) obtain run rewrite_map new_data where
    position: "local = Some (Await_publication run rewrite_map new_data)"
    and above: "run_expected run < new_generation" "empty_repo_gen < new_generation"
    and blob: "delete_store shared (Index_generation_blob new_generation) = Some (Repository_data_blob new_data)"
    and local': "local' = Some (Report_deleted
                                    run
                                    rewrite_map
                                    new_data
                                    new_generation
                                    (delete_removals
                                         run
                                         rewrite_map
                                         new_data
                                         new_generation
                                         preserved))"
    by (auto simp: delete_receive_published_def)
  from delete_guarantee_position[OF assms(1) position]
  obtain
    member: "run_targets run \<subseteq> snapshots (run_old run)"
    and names: "inj_on snapshot_name_of (snapshots new_data)"
    and complete: "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None"
    and rewritten: "shards_rewritten rewrite_map"
    and in_shards: "rewrite_blobs_in_shards rewrite_map"
    and used: "delete_list_uuids_used shared run rewrite_map"
    and new: "new_data
              = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    and refs: "references_present (delete_store shared) new_data"
    and history: "history_sound (delete_store shared) new_data"
    and removals: "\<forall>published preserved. removals_unreferenced
                                             (delete_store shared)
                                             new_data
                                             (delete_removals
                                                  run
                                                  rewrite_map
                                                  new_data
                                                  published
                                                  preserved)"
    by (auto simp only: delete_position_ok.simps)
  from position' local' have position_def:
    "position = Report_deleted
                    run
                    rewrite_map
                    new_data
                    new_generation
                    (delete_removals run rewrite_map new_data new_generation preserved)" by simp
  show "delete_position_ok shared position"
    using above blob member names complete rewritten in_shards used new refs history removals
    by (auto simp: position_def delete_position_ok.simps)
qed

lemma delete_report_done_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_report_done new_generation shard_gens local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof (rule delete_guarantee_with_position[OF assms(1)])
  from assms(2) show "shared' = shared" by (auto simp: delete_report_done_def)
  fix position
  assume position': "local' = Some position"
  from assms(2) obtain run rewrite_map new_data removals where
    position: "local = Some (Report_deleted run rewrite_map new_data new_generation removals)"
    and local': "local' = Some (Emit_removal_list run rewrite_map new_data new_generation removals)"
    by (auto simp: delete_report_done_def)
  from delete_guarantee_position[OF assms(1) position]
  obtain
    positive: "empty_repo_gen < new_generation" "run_expected run < new_generation"
    and member: "run_targets run \<subseteq> snapshots (run_old run)"
    and complete: "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None"
    and rewritten: "shards_rewritten rewrite_map"
    and in_shards: "rewrite_blobs_in_shards rewrite_map"
    and used: "delete_list_uuids_used shared run rewrite_map"
    and new: "new_data
              = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    and removals: "\<exists>preserved. removals
                               = delete_removals run rewrite_map new_data new_generation preserved"
    by (auto simp only: delete_position_ok.simps)
  from position' local' have position_def:
    "position = Emit_removal_list run rewrite_map new_data new_generation removals" by simp
  show "delete_position_ok shared position"
    using positive member complete rewritten in_shards used new removals by (simp add: position_def)
qed

lemma delete_emit_removal_list_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_emit_removal_list blobs containers local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof (rule delete_guarantee_with_position[OF assms(1)])
  from assms(2) show "shared' = shared" by (auto simp: delete_emit_removal_list_def)
  fix position
  from assms(2) show "local' = Some position \<Longrightarrow> delete_position_ok shared position"
    by (simp add: delete_emit_removal_list_def)
qed

text \<open>Every step of the delete keeps the guarantee.\<close>

lemma delete_step_guarantee:
  assumes "delete_guarantee local shared" and "delete_step local shared event local' shared'"
  shows "delete_guarantee local' shared'"
  using assms(2) unfolding delete_step_def
proof (elim disjE conjE exE)
  assume "delete_list_root_blobs local shared local' shared'"
  from delete_list_root_blobs_guarantee[OF assms(1) this]
  show ?thesis .
next
  assume "delete_read_old_data local shared local' shared'"
  from delete_read_old_data_guarantee[OF assms(1) this]
  show ?thesis .
next
  assume "delete_list_index_containers local shared local' shared'"
  from delete_list_index_containers_guarantee[OF assms(1) this]
  show ?thesis .
next
  fix key
  assume "delete_list_shard key local shared local' shared'"
  from delete_list_shard_guarantee[OF assms(1) this]
  show ?thesis .
next
  fix key
  assume "delete_read_shard_generation key local shared local' shared'"
  from delete_read_shard_generation_guarantee[OF assms(1) this]
  show ?thesis .
next
  fix key
  assume "delete_write_shard_generation key local shared local' shared'"
  from delete_write_shard_generation_guarantee[OF assms(1) this]
  show ?thesis .
next
  fix targets expected
  assume "delete_start targets expected local shared local' shared'"
  from delete_start_guarantee[OF assms(1) this] show ?thesis .
next
  fix new_data expected
  assume "delete_send_write_index_gen new_data expected local shared local' shared'"
  from delete_send_write_index_gen_guarantee[OF assms(1) this]
  show ?thesis .
next
  fix new_generation preserved
  assume "delete_receive_published new_generation preserved local shared local' shared'"
  from delete_receive_published_guarantee[OF assms(1) this]
  show ?thesis .
next
  fix new_generation shard_gens
  assume "delete_report_done new_generation shard_gens local shared local' shared'"
  from delete_report_done_guarantee[OF assms(1) this]
  show ?thesis .
next
  fix blobs containers
  assume "delete_emit_removal_list blobs containers local shared local' shared'"
  from delete_emit_removal_list_guarantee[OF assms(1) this]
  show ?thesis .
qed

end
