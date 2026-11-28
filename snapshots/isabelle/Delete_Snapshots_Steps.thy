theory Delete_Snapshots_Steps
  imports Delete_Snapshots_Rely
begin

section \<open>The delete's rules keep the guarantee\<close>

text \<open>
  The local-step obligation of the framework, one lemma per rule. Each lemma assumes the guarantee
  before the step and proves it after. The rules that read or list change no shared object, so only
  the new position needs its clauses. The write of a new shard generation blob adds one blob and
  one used UUID to the shared state, which satisfies the rely: the clauses for the old position
  follow from the environment obligation, and the new position adds the clauses of the shard it
  finished.
\<close>

subsection \<open>Helper lemmas\<close>

text \<open>A step that changes the position only, on shared state that is unchanged, keeps the guarantee.\<close>

lemma delete_guarantee_with_position:
  assumes "delete_guarantee local shared"
    and "shared' = shared"
    and "\<And>position. local' = Some position \<Longrightarrow> delete_position_ok shared position"
  shows "delete_guarantee local' shared'"
  using assms by (auto simp: delete_guarantee_def)

lemma delete_guarantee_position:
  "delete_guarantee local shared \<Longrightarrow> local = Some position \<Longrightarrow> delete_position_ok shared position"
  by (auto simp: delete_guarantee_def)

text \<open>A listing or a read leaves the store as it was.\<close>

lemma delete_shared_same_store:
  "repository_store' = delete_store shared \<Longrightarrow> shared\<lparr>delete_store := repository_store'\<rparr> = shared"
  by simp

text \<open>
  The listing of a container returns the present blobs of the container, which are blobs of the
  container with used UUIDs when the guarantee holds.
\<close>

lemma delete_listing_ok:
  assumes "delete_guarantee local shared"
    and "(names, repository_store') \<in>
           list_blobs_by_prefix
               (\<lambda>blob_name key'. blob_shard blob_name = Some key')
               key
               (delete_store shared)"
  shows "listing_ok shared key names"
proof -
  from assms(1) have used: "delete_uuid_blobs_used shared" by (simp add: delete_guarantee_def)
  show ?thesis unfolding listing_ok_def
  proof (intro ballI conjI allI impI)
    fix blob_name
    assume member: "blob_name \<in> names"
    from assms(2) member have present: "delete_store shared blob_name \<noteq> None"
      and shard: "blob_shard blob_name = Some key"
      by (simp_all add: list_blobs_by_prefix_def)
    show "blob_shard blob_name = Some key" by (rule shard)
    fix uuid
    assume "blob_uuid blob_name = Some uuid"
    with used present show "uuid \<in> chosen_uuids shared"
      unfolding delete_uuid_blobs_used_def by blast
  qed
qed

subsection \<open>The rules before the shards\<close>

lemma delete_start_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_start targets expected local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof (rule delete_guarantee_with_position[OF assms(1)])
  from assms(2) show "shared' = shared" by (auto simp: delete_start_def)
  fix position
  assume "local' = Some position"
  with assms(2) show "delete_position_ok shared position"
    by (auto simp: delete_start_def)
qed

lemma delete_list_root_blobs_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_list_root_blobs local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof -
  from assms(2) obtain targets expected root_blobs repository_store' where
    position: "local = Some (List_root_blobs targets expected)"
    and listed: "(root_blobs, repository_store') \<in>
        list_blobs_by_prefix
            (\<lambda>blob_name unit. root_container_blob blob_name)
            ()
            (delete_store shared)"
    and local': "local' = Some (Read_old_data targets expected root_blobs)"
    and shared': "shared' = shared\<lparr>delete_store := repository_store'\<rparr>"
    by (auto simp: delete_list_root_blobs_def)
  from list_blobs_by_prefix_store[OF listed] have "repository_store' = delete_store shared" .
  with shared' have shared'_eq: "shared' = shared" by simp
  show ?thesis
  proof (rule delete_guarantee_with_position[OF assms(1) shared'_eq])
    fix new_position
    assume "local' = Some new_position"
    with local' have new_position: "new_position = Read_old_data targets expected root_blobs" by simp
    from delete_guarantee_position[OF assms(1) position]
    show "delete_position_ok shared new_position"
      by (simp add: new_position)
  qed
qed

lemma delete_read_old_data_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_read_old_data local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof -
  from assms(2) obtain targets expected root_blobs old repository_store' where
    position: "local = Some (Read_old_data targets expected root_blobs)"
    and read: "if expected = empty_repo_gen
               then old = empty_repository_data \<and> repository_store' = delete_store shared
               else (Blob_content (Repository_data_blob old), repository_store') \<in>
                      read_blob (Index_generation_blob expected) (delete_store shared)"
    and local': "local' = Some (List_index_containers targets expected root_blobs old)"
    and shared': "shared' = shared\<lparr>delete_store := repository_store'\<rparr>"
    by (auto simp: delete_read_old_data_def)
  have store: "repository_store' = delete_store shared"
    using read read_blob_store by (auto split: if_splits)
  with shared' have shared'_eq: "shared' = shared" by simp
  from delete_guarantee_position[OF assms(1) position]
  obtain
    nonempty: "targets \<noteq> {}"
    and intact: "intact (delete_store shared) expected"
    and sound: "\<forall>old. repository_data_at (delete_store shared) expected = Some old
                  \<longrightarrow> targets \<subseteq> snapshots old \<and> delete_data_sound (delete_store shared) old"
    by (auto simp only: delete_position_ok.simps)
  have data: "repository_data_at (delete_store shared) expected = Some old"
  proof (cases "expected = empty_repo_gen")
    case True
    with read show ?thesis by (simp add: repository_data_at_def)
  next
    case False
    with read have "(Blob_content (Repository_data_blob old), repository_store') \<in>
        read_blob (Index_generation_blob expected) (delete_store shared)" by simp
    then have "delete_store shared (Index_generation_blob expected) = Some (Repository_data_blob old)"
      by (simp add: read_blob_def split: option.splits)
    with False show ?thesis by (simp add: repository_data_at_def)
  qed
  from intact data have refs: "references_present (delete_store shared) old"
    by (auto simp: intact_def references_present_def)
  from sound data have "targets \<subseteq> snapshots old" "delete_data_sound (delete_store shared) old" by blast+
  show ?thesis
  proof (rule delete_guarantee_with_position[OF assms(1) shared'_eq])
    fix new_position
    assume "local' = Some new_position"
    with local' have new_position: "new_position
                                    = List_index_containers targets expected root_blobs old"
      by simp
    show "delete_position_ok shared new_position"
      using nonempty \<open>targets \<subseteq> snapshots old\<close> data refs \<open>delete_data_sound (delete_store shared) old\<close>
      by (simp add: new_position)
  qed
qed

lemma delete_list_index_containers_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_list_index_containers local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof -
  from assms(2) obtain targets expected root_blobs old names repository_store' where
    position: "local = Some (List_index_containers targets expected root_blobs old)"
    and listed: "(names, repository_store') \<in>
        list_blobs_by_prefix (\<lambda>blob_name unit. blob_index blob_name \<noteq> None) () (delete_store shared)"
    and local': "local' = Some (Rewrite_shards
                                   \<lparr>
                                     run_targets    = targets,
                                     run_expected   = expected,
                                     run_root_blobs = root_blobs,
                                     run_old        = old,
                                     run_containers = {index. \<exists>blob_name \<in> names. blob_index blob_name = Some index}
                                   \<rparr>
                                   (initial_rewrites old targets))"
    and shared': "shared' = shared\<lparr>delete_store := repository_store'\<rparr>"
    by (auto simp: delete_list_index_containers_def)
  from list_blobs_by_prefix_store[OF listed] have "repository_store' = delete_store shared" .
  with shared' have shared'_eq: "shared' = shared" by simp
  from delete_guarantee_position[OF assms(1) position]
  obtain
    nonempty: "targets \<noteq> {}" and member: "targets \<subseteq> snapshots old"
    and data: "repository_data_at (delete_store shared) expected = Some old"
    and refs: "references_present (delete_store shared) old"
    and sound: "delete_data_sound (delete_store shared) old"
    by (auto simp only: delete_position_ok.simps)
  show ?thesis
  proof (rule delete_guarantee_with_position[OF assms(1) shared'_eq])
    fix new_position
    assume "local' = Some new_position"
    with local' obtain run where new_position:
      "new_position = Rewrite_shards run (initial_rewrites old targets)"
      and run: "run_targets run = targets" "run_expected run = expected" "run_old run = old"
      by auto
    show "delete_position_ok shared new_position"
      using nonempty member data refs sound run
      by (auto simp: new_position initial_rewrites_def)
  qed
qed

subsection \<open>The rules of one shard\<close>

lemma delete_list_shard_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_list_shard key local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof -
  from assms(2) obtain run rewrite_map names repository_store' where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and to_list: "rewrite_map key = Some Shard_to_list"
    and listed: "(names, repository_store') \<in>
        list_blobs_by_prefix
            (\<lambda>blob_name key'. blob_shard blob_name = Some key')
            key
            (delete_store shared)"
    and local': "local' = Some (Rewrite_shards run (rewrite_map(key \<mapsto> Shard_listed names)))"
    and shared': "shared' = shared\<lparr>delete_store := repository_store'\<rparr>"
    by (auto simp: delete_list_shard_def)
  from list_blobs_by_prefix_store[OF listed] have "repository_store' = delete_store shared" .
  with shared' have shared'_eq: "shared' = shared" by simp
  from delete_listing_ok[OF assms(1) listed] have listing: "listing_ok shared key names" .
  from delete_guarantee_position[OF assms(1) position]
  obtain
    nonempty: "run_targets run \<noteq> {}" and member: "run_targets run \<subseteq> snapshots (run_old run)"
    and data: "repository_data_at (delete_store shared) (run_expected run) = Some (run_old run)"
    and refs: "references_present (delete_store shared) (run_old run)"
    and sound: "delete_data_sound (delete_store shared) (run_old run)"
    and complete: "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None"
    and progress: "\<forall>key progress. rewrite_map key = Some progress
          \<longrightarrow> key \<in> shards_to_rewrite (run_old run) (run_targets run)
            \<and> shard_progress_ok shared run key progress"
    by (auto simp only: delete_position_ok.simps)
  from progress to_list have key: "key \<in> shards_to_rewrite (run_old run) (run_targets run)" by blast
  show ?thesis
  proof (rule delete_guarantee_with_position[OF assms(1) shared'_eq])
    fix new_position
    assume "local' = Some new_position"
    with local' have new_position: "new_position = Rewrite_shards run (rewrite_map(key \<mapsto> Shard_listed names))"
      by simp
    have "\<forall>key' \<in> shards_to_rewrite (run_old run) (run_targets run).
            (rewrite_map(key \<mapsto> Shard_listed names)) key' \<noteq> None"
      using complete by auto
    moreover have "\<forall>key' progress. (rewrite_map(key \<mapsto> Shard_listed names)) key' = Some progress
          \<longrightarrow> key' \<in> shards_to_rewrite (run_old run) (run_targets run)
            \<and> shard_progress_ok shared run key' progress"
      using progress key listing by (auto split: if_splits)
    ultimately show "delete_position_ok shared new_position"
      using nonempty member data refs sound by (simp add: new_position)
  qed
qed

lemma delete_read_shard_generation_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_read_shard_generation key local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof -
  from assms(2) obtain run rewrite_map names entries repository_store' where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and listed: "rewrite_map key = Some (Shard_listed names)"
    and read: "case shard_generations (run_old run) (fst key) (snd key) of
            Some New_shard_generation \<Rightarrow> entries_empty entries
            \<and> repository_store' = delete_store shared
          | Some (Shard_generation uuid) \<Rightarrow>
              (Blob_content (Shard_generation_content entries), repository_store') \<in>
                read_blob (Shard_generation_blob (fst key) (snd key) uuid) (delete_store shared)
          | None \<Rightarrow> False"
    and local': "local' = Some (Rewrite_shards
                                  run
                                  (rewrite_map(key \<mapsto>
                                     (let retained = retain_entries
                                                       (surviving_names
                                                            (run_old run)
                                                            (run_targets run)
                                                            (fst key))
                                                       entries
                                      in if entries_empty retained
                                         then Shard_rewritten
                                                  Deleted_shard_generation
                                                  retained
                                                  names
                                         else Shard_read names entries))))"
    and shared': "shared' = shared\<lparr>delete_store := repository_store'\<rparr>"
    by (auto simp: delete_read_shard_generation_def)
  have store: "repository_store' = delete_store shared"
    using read read_blob_store by (auto split: option.splits shard_generation.splits)
  with shared' have shared'_eq: "shared' = shared" by simp
  have old_entries: "old_shard_entries
                         (delete_store shared)
                         (run_old run)
                         (fst key)
                         (snd key)
                         entries"
    using read store
    by (auto simp: old_shard_entries_def read_blob_def split: option.splits shard_generation.splits)
  from delete_guarantee_position[OF assms(1) position]
  obtain
    nonempty: "run_targets run \<noteq> {}" and member: "run_targets run \<subseteq> snapshots (run_old run)"
    and data: "repository_data_at (delete_store shared) (run_expected run) = Some (run_old run)"
    and refs: "references_present (delete_store shared) (run_old run)"
    and sound: "delete_data_sound (delete_store shared) (run_old run)"
    and complete: "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None"
    and progress: "\<forall>key progress. rewrite_map key = Some progress
          \<longrightarrow> key \<in> shards_to_rewrite (run_old run) (run_targets run)
            \<and> shard_progress_ok shared run key progress"
    by (auto simp only: delete_position_ok.simps)
  from progress listed have both: "key \<in> shards_to_rewrite (run_old run) (run_targets run)
                                   \<and> shard_progress_ok shared run key (Shard_listed names)"
    by blast
  then have key: "key \<in> shards_to_rewrite (run_old run) (run_targets run)"
    and listing: "listing_ok shared key names" by simp_all
  define retained where "retained = retain_entries
                           (surviving_names (run_old run) (run_targets run) (fst key)) entries"
  show ?thesis
  proof (rule delete_guarantee_with_position[OF assms(1) shared'_eq])
    fix new_position
    assume "local' = Some new_position"
    with local' have new_position: "new_position = Rewrite_shards run
        (rewrite_map(key \<mapsto> (if entries_empty retained
                           then Shard_rewritten Deleted_shard_generation retained names
                           else Shard_read names entries)))"
      by (simp add: retained_def Let_def)
    have key_ok: "shard_progress_ok
                      shared
                      run
                      key
                      (if entries_empty retained then Shard_rewritten
                                                          Deleted_shard_generation
                                                          retained
                                                          names
                       else Shard_read names entries)"
    proof (cases "entries_empty retained")
      case True
      have "\<exists>names'. listing_ok shared key names'
                     \<and> rewrite_matches
                           (delete_store shared)
                           (run_old run)
                           (run_targets run)
                           (fst key)
                           (snd key)
                           Deleted_shard_generation
                           retained
                     \<and> names = shard_removal_blobs
                                   (index_snapshots (run_old run) (fst key) - run_targets run)
                                   retained
                                   names'
                     \<and> (\<forall>uuid. Deleted_shard_generation = Updated_shard_generation uuid
                           \<longrightarrow> Shard_generation_blob (fst key) (snd key) uuid \<notin> names'
                             \<and> uuid \<in> chosen_uuids shared)"
        using listing True old_entries
        by (intro exI[of _ names] conjI)
          (auto simp: rewrite_matches_def retained_def shard_removal_blobs_def)
      with True show ?thesis by simp
    next
      case False
      with listing old_entries show ?thesis by (simp add: retained_def)
    qed
    have "\<forall>key' \<in> shards_to_rewrite (run_old run) (run_targets run).
            (rewrite_map(key \<mapsto> (if entries_empty retained
                   then Shard_rewritten Deleted_shard_generation retained names
                   else Shard_read names entries))) key' \<noteq> None"
      using complete by auto
    moreover have "\<forall>key' progress. (rewrite_map(key \<mapsto> (if entries_empty retained
                   then Shard_rewritten Deleted_shard_generation retained names
                   else Shard_read names entries))) key' = Some progress
          \<longrightarrow> key' \<in> shards_to_rewrite (run_old run) (run_targets run)
            \<and> shard_progress_ok shared run key' progress"
      using progress key key_ok by (auto split: if_splits)
    ultimately show "delete_position_ok shared new_position"
      using nonempty member data refs sound by (simp add: new_position)
  qed
qed

end
