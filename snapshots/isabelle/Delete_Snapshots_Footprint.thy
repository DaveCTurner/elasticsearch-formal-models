theory Delete_Snapshots_Footprint
  imports Delete_Snapshots_Contract Repository_Data_Footprints
begin

section \<open>The footprint of the snapshot delete\<close>

text \<open>
  The blobs the delete in flight currently relies on (D14), as a function of its position. It is
  the union of the blobs the two conjuncts of the rely that say that blobs stay keep present:

  \<^item> @{const rely_delete_expected_stays}: until the request is sent, the root blob of the expected
    generation and every blob its data reaches, which includes the old shard generation blobs the
    delete reads and the data blobs they list (@{text delete_expected_protects});
  \<^item> @{const rely_delete_references_stay}: the blobs the delete has written or built a reference to
    (@{const delete_position_protected}): the new shard generation blobs it has written, then every
    blob the new data reaches, and after the commit the root blob that holds it, until it reports.

  The footprint reads the delete in flight (the local state) and the blob store, through the
  content of the root blob of the expected generation (to find its data) and the content of the shard
  blobs the data names (to find the data blobs below them). It does not read the ghosts. The
  delete's own listings, which the rules take from the store, are not blobs it relies on and are not
  in it: the blobs it will remove are the removal tails' to remove, not the delete's.
\<close>

definition delete_expected_protects :: "repository_blob_store \<Rightarrow> delete_position \<Rightarrow> blob_name set"
  where "delete_expected_protects repository_store position =
    (case delete_position_expected position of
       None \<Rightarrow> {}
     | Some expected \<Rightarrow>
         (case repository_data_at repository_store expected of
            None \<Rightarrow> {}
          | Some repository_data \<Rightarrow>
              (if expected = empty_repo_gen then {} else {Index_generation_blob expected})
              \<union> reachable_blobs repository_store repository_data))"

definition delete_position_footprint :: "repository_blob_store \<Rightarrow> delete_position \<Rightarrow> blob_name set"
  where "delete_position_footprint repository_store position =
    delete_expected_protects repository_store position
    \<union> delete_position_protected repository_store position"

definition delete_protects :: "delete_local \<Rightarrow> delete_shared \<Rightarrow> blob_name set"
  where "delete_protects local shared =
    (case local of
       None \<Rightarrow> {}
     | Some position \<Rightarrow> delete_position_footprint (delete_store shared) position)"

subsection \<open>What the guarantee says about the footprint\<close>

lemma delete_position_ok_expected:
  assumes "delete_position_ok shared position"
    and "delete_position_expected position = Some expected"
  shows "\<exists>repository_data.
           repository_data_at (delete_store shared) expected = Some repository_data
           \<and> references_present (delete_store shared) repository_data"
  using assms by (cases position) (auto simp: intact_def references_present_def)

subsection \<open>What the new data reaches\<close>

text \<open>
  Every blob the data built by @{const remove_snapshots} reaches is a blob the old data reached or a
  new shard generation blob the delete wrote. The data blobs a new shard generation blob lists are
  among those of the old one, because the new blob holds the retained entries of the old (the
  clause @{const rewrite_matches} of the guarantee), so they are reached by the old data.
\<close>

lemma reachable_blobs_remove_snapshots:
  assumes match: "\<And>index shard uuid. updates (index, shard) = Some (Updated_shard_generation uuid)
                    \<Longrightarrow> \<exists>retained. rewrite_matches
                                     repository_store
                                     old
                                     removed
                                     index
                                     shard
                                     (Updated_shard_generation uuid)
                                     retained"
  shows "reachable_blobs repository_store (remove_snapshots removed updates old)
           \<subseteq> reachable_blobs repository_store old \<union> written_shard_generation_blobs updates"
proof
  fix blob_name
  assume "blob_name \<in> reachable_blobs repository_store (remove_snapshots removed updates old)"
  then obtain root where
    root: "root \<in> referenced_blobs (remove_snapshots removed updates old)"
    and name: "blob_name = root \<or> blob_name \<in> blob_children repository_store root"
    by (auto simp: reachable_blobs_def blob_closure_def)
  from referenced_blobs_remove_snapshots root
  have "root \<in> referenced_blobs old \<or> root \<in> written_shard_generation_blobs updates" by blast
  then show "blob_name \<in> reachable_blobs repository_store old \<union> written_shard_generation_blobs updates"
  proof
    assume "root \<in> referenced_blobs old"
    with name referenced_blobs_reachable show ?thesis
      by (auto simp: reachable_blobs_def blob_closure_def)
  next
    assume "root \<in> written_shard_generation_blobs updates"
    with name show ?thesis
    proof (elim disjE)
      assume "blob_name = root"
      with \<open>root \<in> written_shard_generation_blobs updates\<close>
      show ?thesis by simp
    next
      assume child: "blob_name \<in> blob_children repository_store root"
      from \<open>root \<in> written_shard_generation_blobs updates\<close>
      obtain index shard uuid where
        named: "root = Shard_generation_blob index shard uuid"
        and update: "updates (index, shard) = Some (Updated_shard_generation uuid)"
        by (auto simp: written_shard_generation_blobs_def)
      from match[OF update] obtain retained entries where
        old_entries: "old_shard_entries repository_store old index shard entries"
        and retained: "retained = retain_entries (surviving_names old removed index) entries"
        and nonempty: "\<not> entries_empty retained"
        and blob: "repository_store (Shard_generation_blob index shard uuid)
                     = Some (Shard_generation_content retained)"
        by (auto simp: rewrite_matches_def)
      from child named blob obtain uuid' where
        child_name: "blob_name = Data_blob index shard uuid'"
        and listed_file: "Stored_file uuid' \<in> listed_files retained"
        by (auto simp: blob_children_def stored_data_blobs_def)
      have not_new: "\<not> (shard_generations old index shard = Some New_shard_generation
                        \<and> entries_empty entries)"
      proof
        assume "shard_generations old index shard = Some New_shard_generation
                \<and> entries_empty entries"
        then have "entries_empty retained" by (simp add: retained entries_empty_def retain_entries_def)
        with nonempty show False by blast
      qed
      from old_entries not_new obtain old_uuid where
        generation: "shard_generations old index shard = Some (Shard_generation old_uuid)"
        and old_blob: "repository_store (Shard_generation_blob index shard old_uuid)
                         = Some (Shard_generation_content entries)"
        by (auto simp: old_shard_entries_def)
      have root_old: "Shard_generation_blob index shard old_uuid \<in> referenced_blobs old"
        using generation by (auto simp: referenced_blobs_def shard_generation_blobs_def)
      from listed_file retained listed_files_retain_entries
      have "Stored_file uuid' \<in> listed_files entries" by blast
      with old_blob child_name
      have "blob_name \<in> blob_children repository_store (Shard_generation_blob index shard old_uuid)"
        by (auto simp: blob_children_def stored_data_blobs_def)
      with root_old show ?thesis by (auto simp: reachable_blobs_def blob_closure_def)
    qed
  qed
qed

subsection \<open>Where the footprint changes\<close>

text \<open>A start takes on the footprint of the position it begins at, and the delete had none.\<close>

lemma delete_protects_start:
  assumes "delete_start targets expected local shared local' shared'"
  shows "\<exists>position. local' = Some position
                    \<and> delete_protects local shared = {}
                    \<and> delete_protects local' shared' = delete_position_footprint (delete_store shared) position"
  using assms by (auto simp: delete_start_def delete_protects_def)

text \<open>
  The three steps that list the root, read the data and list the index containers read the store
  and move the delete on. They hold the expected generation throughout, and no blob of their own:
  the footprint does not change.
\<close>

lemma delete_protects_list_root_blobs:
  assumes "delete_list_root_blobs local shared local' shared'"
  shows "delete_protects local' shared' = delete_protects local shared"
proof -
  from assms obtain targets expected root_blobs where
    old: "local = Some (List_root_blobs targets expected)"
    and new: "local' = Some (Read_old_data targets expected root_blobs)"
    and store: "delete_store shared' = delete_store shared"
    by (auto simp: delete_list_root_blobs_def list_blobs_by_prefix_def)
  from old new store show ?thesis
    by (simp add: delete_protects_def delete_position_footprint_def delete_expected_protects_def)
qed

lemma delete_protects_read_old_data:
  assumes "delete_read_old_data local shared local' shared'"
  shows "delete_protects local' shared' = delete_protects local shared"
proof -
  from assms obtain targets expected root_blobs old where
    old: "local = Some (Read_old_data targets expected root_blobs)"
    and new: "local' = Some (List_index_containers targets expected root_blobs old)"
    and store: "delete_store shared' = delete_store shared"
    by (auto simp: delete_read_old_data_def read_blob_def split: if_splits)
  from old new store show ?thesis
    by (simp add: delete_protects_def delete_position_footprint_def delete_expected_protects_def)
qed

lemma delete_protects_list_index_containers:
  assumes "delete_list_index_containers local shared local' shared'"
  shows "delete_protects local' shared' = delete_protects local shared"
proof -
  from assms obtain targets expected root_blobs old run where
    old: "local = Some (List_index_containers targets expected root_blobs old)"
    and new: "local' = Some (Rewrite_shards run (initial_rewrites old targets))"
    and expected: "run_expected run = expected"
    and store: "delete_store shared' = delete_store shared"
    by (auto simp: delete_list_index_containers_def list_blobs_by_prefix_def)
  have "rewrite_updates (initial_rewrites old targets) = (\<lambda>key. None)"
    by (auto simp: rewrite_updates_def initial_rewrites_def split: if_splits)
  then have "written_shard_generation_blobs (rewrite_updates (initial_rewrites old targets)) = {}"
    by (simp add: written_shard_generation_blobs_def)
  with old new expected store show ?thesis
    by (simp add: delete_protects_def delete_position_footprint_def delete_expected_protects_def)
qed

text \<open>
  The new shard generation blobs the footprint holds are the ones of the shards whose progress
  records an update. A step that changes the progress of one shard adds at most the blob that shard
  has just written.
\<close>

lemma written_shard_generation_blobs_update:
  "written_shard_generation_blobs (rewrite_updates (rewrite_map(key \<mapsto> progress)))
     \<subseteq> written_shard_generation_blobs (rewrite_updates rewrite_map)
       \<union> (case progress of
            Shard_rewritten (Updated_shard_generation uuid) retained blobs \<Rightarrow>
              {Shard_generation_blob (fst key) (snd key) uuid}
          | _ \<Rightarrow> {})"
proof
  fix blob_name
  assume "blob_name \<in> written_shard_generation_blobs (rewrite_updates (rewrite_map(key \<mapsto> progress)))"
  then obtain index shard uuid where
    named: "blob_name = Shard_generation_blob index shard uuid"
    and update: "rewrite_updates (rewrite_map(key \<mapsto> progress)) (index, shard)
                  = Some (Updated_shard_generation uuid)"
    by (auto simp: written_shard_generation_blobs_def)
  show "blob_name \<in> written_shard_generation_blobs (rewrite_updates rewrite_map)
          \<union> (case progress of
               Shard_rewritten (Updated_shard_generation uuid) retained blobs \<Rightarrow>
                 {Shard_generation_blob (fst key) (snd key) uuid}
             | _ \<Rightarrow> {})"
  proof (cases "(index, shard) = key")
    case True
    with update named show ?thesis
      by (cases progress)
        (auto simp: rewrite_updates_def split: shard_progress.splits shard_update.splits)
  next
    case False
    with update named show ?thesis
      by (auto simp: rewrite_updates_def written_shard_generation_blobs_def)
  qed
qed

text \<open>
  Listing a shard, and reading its old shard generation blob, do not change what the footprint
  holds: the store is as it was, and the progress records no update except the deletion of a
  shard generation, which names no blob.
\<close>

lemma delete_protects_list_shard:
  assumes "delete_list_shard key local shared local' shared'"
  shows "delete_protects local' shared' \<subseteq> delete_protects local shared"
proof -
  from assms obtain run rewrite_map names where
    old: "local = Some (Rewrite_shards run rewrite_map)"
    and new: "local' = Some (Rewrite_shards run (rewrite_map(key \<mapsto> Shard_listed names)))"
    and store: "delete_store shared' = delete_store shared"
    by (auto simp: delete_list_shard_def list_blobs_by_prefix_def)
  from written_shard_generation_blobs_update[of rewrite_map key "Shard_listed names"]
  show ?thesis
    using old new store
    by (auto simp: delete_protects_def delete_position_footprint_def delete_expected_protects_def)
qed

lemma delete_protects_read_shard_generation:
  assumes "delete_read_shard_generation key local shared local' shared'"
  shows "delete_protects local' shared' \<subseteq> delete_protects local shared"
proof -
  from assms obtain run rewrite_map names entries repository_store' where
    old: "local = Some (Rewrite_shards run rewrite_map)"
    and reading: "(case shard_generations (run_old run) (fst key) (snd key) of
                     Some New_shard_generation \<Rightarrow> entries_empty entries
                     \<and> repository_store' = delete_store shared
                   | Some (Shard_generation uuid) \<Rightarrow>
                       (Blob_content (Shard_generation_content entries), repository_store') \<in>
                         read_blob (Shard_generation_blob (fst key) (snd key) uuid) (delete_store shared)
                   | None \<Rightarrow> False)"
    and new: "local' = Some (Rewrite_shards
                               run
                               (rewrite_map(key \<mapsto>
                                  (let retained = retain_entries
                                                    (surviving_names
                                                         (run_old run)
                                                         (run_targets run)
                                                         (fst key))
                                                    entries
                                   in if entries_empty retained
                                      then Shard_rewritten Deleted_shard_generation retained names
                                      else Shard_read names entries))))"
    and shared'_eq: "shared' = shared\<lparr>delete_store := repository_store'\<rparr>"
    unfolding delete_read_shard_generation_def by blast
  from reading have "repository_store' = delete_store shared"
    by (auto split: option.splits shard_generation.splits dest: read_blob_store)
  with shared'_eq have store: "delete_store shared' = delete_store shared" by simp
  obtain progress where
    new': "local' = Some (Rewrite_shards run (rewrite_map(key \<mapsto> progress)))"
    and progress: "progress = Shard_read names entries
                   \<or> (\<exists>retained. progress = Shard_rewritten Deleted_shard_generation retained names)"
    using new by (cases "entries_empty (retain_entries
                                          (surviving_names (run_old run) (run_targets run) (fst key))
                                          entries)")
      (auto simp: Let_def)
  from progress have "(case progress of
                         Shard_rewritten (Updated_shard_generation uuid) retained blobs \<Rightarrow>
                           {Shard_generation_blob (fst key) (snd key) uuid}
                       | _ \<Rightarrow> {}) = {}"
    by auto
  with written_shard_generation_blobs_update[of rewrite_map key progress]
  show ?thesis
    using old new' store
    by (auto simp: delete_protects_def delete_position_footprint_def delete_expected_protects_def)
qed

text \<open>
  The write of a new shard generation blob takes on that blob, and no other. The blob has a fresh
  name, so it is not one the old data references, and the write changes what the old data reaches
  in no way.
\<close>

lemma delete_protects_write_shard_generation_fresh:
  assumes "delete_write_shard_generation key local shared local' shared'"
    and "delete_guarantee local shared"
  shows "\<exists>uuid. delete_protects local' shared'
                  \<subseteq> insert (Shard_generation_blob (fst key) (snd key) uuid) (delete_protects local shared)
                \<and> uuid \<notin> chosen_uuids shared"
proof -
  from assms(1) obtain run rewrite_map names entries new_uuid response retained blobs where
    old: "local = Some (Rewrite_shards run rewrite_map)"
    and fresh: "new_uuid \<notin> chosen_uuids shared"
    and wrote: "(response, delete_store shared') \<in>
                  write_blob
                      False
                      (Shard_generation_blob (fst key) (snd key) new_uuid)
                      (Shard_generation_content retained)
                      (delete_store shared)"
    and new: "local' = Some (Rewrite_shards run
                               (rewrite_map(key \<mapsto> Shard_rewritten
                                                      (Updated_shard_generation new_uuid)
                                                      retained
                                                      blobs)))"
    by (auto simp: delete_write_shard_generation_def)
  from assms(2) old have ok: "delete_position_ok shared (Rewrite_shards run rewrite_map)"
    and used: "delete_uuid_blobs_used shared"
    by (simp_all add: delete_guarantee_def)
  from ok have at: "repository_data_at (delete_store shared) (run_expected run) = Some (run_old run)"
    and present: "references_present (delete_store shared) (run_old run)" by simp_all
  from wrote have store: "delete_store shared' = (delete_store shared)
                            (Shard_generation_blob (fst key) (snd key) new_uuid
                               \<mapsto> Shard_generation_content retained)"
    by (simp add: write_blob_overwrite)
  have absent: "delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) = None"
  proof (rule ccontr)
    assume "delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) \<noteq> None"
    with used fresh show False by (auto simp: delete_uuid_blobs_used_def)
  qed
  have not_referenced: "\<forall>blob_name \<in> referenced_blobs (run_old run).
                         delete_store shared' blob_name = delete_store shared blob_name"
  proof
    fix blob_name
    assume "blob_name \<in> referenced_blobs (run_old run)"
    then have "blob_name \<in> reachable_blobs (delete_store shared) (run_old run)"
      using referenced_blobs_reachable by blast
    with present have "delete_store shared blob_name \<noteq> None"
      by (auto simp: references_present_def present_blobs_def)
    with absent show "delete_store shared' blob_name = delete_store shared blob_name"
      by (auto simp: store)
  qed
  have same_data: "repository_data_at (delete_store shared') (run_expected run)
                    = repository_data_at (delete_store shared) (run_expected run)"
    by (intro repository_data_at_same_root) (simp add: store)
  have same_reach: "reachable_blobs (delete_store shared') (run_old run)
                    = reachable_blobs (delete_store shared) (run_old run)"
    by (rule reachable_blobs_same[OF not_referenced])
  from written_shard_generation_blobs_update[of rewrite_map key
      "Shard_rewritten (Updated_shard_generation new_uuid) retained blobs"]
  have written: "written_shard_generation_blobs
                   (rewrite_updates
                      (rewrite_map(key \<mapsto> Shard_rewritten
                                             (Updated_shard_generation new_uuid)
                                             retained
                                             blobs)))
                 \<subseteq> insert (Shard_generation_blob (fst key) (snd key) new_uuid)
                     (written_shard_generation_blobs (rewrite_updates rewrite_map))"
    by auto
  have "delete_protects local' shared'
          \<subseteq> insert (Shard_generation_blob (fst key) (snd key) new_uuid) (delete_protects local shared)"
    using old new at same_data same_reach written
    by (auto simp: delete_protects_def delete_position_footprint_def delete_expected_protects_def)
  then show ?thesis using fresh by blast
qed

lemma delete_protects_write_shard_generation:
  assumes "delete_write_shard_generation key local shared local' shared'"
    and "delete_guarantee local shared"
  shows "\<exists>uuid. delete_protects local' shared'
                  \<subseteq> insert (Shard_generation_blob (fst key) (snd key) uuid) (delete_protects local shared)"
  using delete_protects_write_shard_generation_fresh[OF assms] by blast

text \<open>
  Sending the request builds the new data. What it reaches was in the footprint already: the blobs
  the old data reached and the new shard generation blobs. The footprint shrinks to it: the
  expected generation is no longer relied on.
\<close>

lemma delete_protects_send_write_index_gen:
  assumes "delete_send_write_index_gen new_data expected local shared local' shared'"
    and "delete_guarantee local shared"
  shows "delete_protects local' shared' \<subseteq> delete_protects local shared"
proof -
  from assms(1) obtain run rewrite_map where
    old: "local = Some (Rewrite_shards run rewrite_map)"
    and rewritten: "shards_rewritten rewrite_map"
    and built: "new_data
                = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    and new: "local' = Some (Await_publication run rewrite_map new_data)"
    and store: "shared' = shared"
    by (auto simp: delete_send_write_index_gen_def)
  from assms(2) old have ok: "delete_position_ok shared (Rewrite_shards run rewrite_map)"
    by (simp add: delete_guarantee_def)
  then have at: "repository_data_at (delete_store shared) (run_expected run) = Some (run_old run)"
    and progress: "\<And>index shard progress. rewrite_map (index, shard) = Some progress
                     \<Longrightarrow> shard_progress_ok shared run (index, shard) progress"
    by auto
  have match: "\<And>index shard uuid.
                 rewrite_updates rewrite_map (index, shard) = Some (Updated_shard_generation uuid)
                 \<Longrightarrow> \<exists>retained. rewrite_matches
                                  (delete_store shared)
                                  (run_old run)
                                  (run_targets run)
                                  index
                                  shard
                                  (Updated_shard_generation uuid)
                                  retained"
  proof -
    fix index shard uuid
    assume "rewrite_updates rewrite_map (index, shard) = Some (Updated_shard_generation uuid)"
    then obtain retained blobs where
      rewritten_shard: "rewrite_map (index, shard)
              = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)"
      by (auto simp: rewrite_updates_def split: option.splits shard_progress.splits)
    from progress[OF rewritten_shard] show "\<exists>retained. rewrite_matches
                                                           (delete_store shared)
                                                           (run_old run)
                                                           (run_targets run)
                                                           index
                                                           shard
                                                           (Updated_shard_generation uuid)
                                                           retained"
      by auto
  qed
  from reachable_blobs_remove_snapshots[of "rewrite_updates rewrite_map" "delete_store shared"
      "run_old run" "run_targets run", OF match] built
  have "reachable_blobs (delete_store shared) new_data
          \<subseteq> reachable_blobs (delete_store shared) (run_old run)
            \<union> written_shard_generation_blobs (rewrite_updates rewrite_map)"
    by simp
  then show ?thesis
    using old new store at
    by (auto simp: delete_protects_def delete_position_footprint_def delete_expected_protects_def)
qed

text \<open>The commit adds the root blob that holds the new data to the footprint, and nothing else.\<close>

lemma delete_protects_receive_published:
  assumes "delete_receive_published new_generation preserved local shared local' shared'"
  shows "delete_protects local' shared'
          = delete_protects local shared \<union> {Index_generation_blob new_generation}"
  using assms
  by (auto simp: delete_receive_published_def delete_protects_def delete_position_footprint_def
      delete_expected_protects_def)

text \<open>The report, and the hand-over of the removal list, only shrink it: the delete ends.\<close>

lemma delete_protects_report_done:
  assumes "delete_report_done new_generation shard_gens local shared local' shared'"
  shows "delete_protects local' shared' \<subseteq> delete_protects local shared"
  using assms
  by (auto simp: delete_report_done_def delete_protects_def delete_position_footprint_def
      delete_expected_protects_def)

lemma delete_protects_emit_removal_list:
  assumes "delete_emit_removal_list blobs containers local shared local' shared'"
  shows "delete_protects local' shared' = {}"
  using assms by (auto simp: delete_emit_removal_list_def delete_protects_def)

subsection \<open>The footprint under the environment\<close>

text \<open>
  The footprint is stable under any step that satisfies the rely (D14): the same set after the
  step as before it. It needs the guarantee for the facts that make the sets well defined: the
  expected generation is intact, the references of the data built are present, so that the rely,
  which keeps present blobs present and replaces none, keeps what they reach the same.
\<close>

lemma delete_position_footprint_stable:
  assumes rely: "delete_rely (Some position) shared shared'"
    and ok: "delete_position_ok shared position"
  shows "delete_position_footprint (delete_store shared') position
          = delete_position_footprint (delete_store shared) position"
proof -
  from rely have expected_stay: "rely_delete_expected_stays (Some position) shared shared'"
    and references_stay: "rely_delete_references_stay (Some position) shared shared'"
    and write_once: "rely_delete_blobs_write_once shared shared'"
    by (simp_all add: delete_rely_def)
  from write_once have once: "blobs_write_once (delete_store shared) (delete_store shared')"
    by (simp add: rely_delete_blobs_write_once_def blobs_write_once_def)
  have expected: "delete_expected_protects (delete_store shared') position
                   = delete_expected_protects (delete_store shared) position"
  proof (cases "delete_position_expected position")
    case None
    then show ?thesis by (simp add: delete_expected_protects_def)
  next
    case (Some expected)
    from delete_position_ok_expected[OF ok Some] obtain repository_data where
      at: "repository_data_at (delete_store shared) expected = Some repository_data"
      and present: "references_present (delete_store shared) repository_data" by blast
    from expected_stay Some at
    have root: "expected \<noteq> empty_repo_gen \<longrightarrow> delete_store shared' (Index_generation_blob expected) \<noteq> None"
      and reach: "\<forall>blob_name \<in> reachable_blobs (delete_store shared) repository_data.
                    delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None"
      by (auto simp: rely_delete_expected_stays_def)
    have at': "repository_data_at (delete_store shared') expected = Some repository_data"
      by (rule repository_data_at_stable[OF once at root])
    have "reachable_blobs (delete_store shared') repository_data
            = reachable_blobs (delete_store shared) repository_data"
      by (rule reachable_blobs_stable[OF once present reach])
    with Some at at' show ?thesis by (simp add: delete_expected_protects_def)
  qed
  have protected: "delete_position_protected (delete_store shared') position
                    = delete_position_protected (delete_store shared) position"
  proof (cases position)
    case (Await_publication run rewrite_map new_data)
    from ok have present: "references_present (delete_store shared) new_data"
      unfolding Await_publication delete_position_ok.simps by blast
    from references_stay Await_publication
    have "\<forall>blob_name \<in> reachable_blobs (delete_store shared) new_data.
            delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None"
      by (auto simp: rely_delete_references_stay_def)
    from reachable_blobs_stable[OF once present this] Await_publication
    show ?thesis by simp
  next
    case (Report_deleted run rewrite_map new_data published removals)
    from ok have present: "references_present (delete_store shared) new_data"
      unfolding Report_deleted delete_position_ok.simps by blast
    from references_stay Report_deleted
    have "\<forall>blob_name \<in> reachable_blobs (delete_store shared) new_data.
            delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None"
      by (auto simp: rely_delete_references_stay_def)
    from reachable_blobs_stable[OF once present this] Report_deleted
    show ?thesis by simp
  qed simp_all
  show ?thesis
    unfolding delete_position_footprint_def expected protected ..
qed

lemma delete_protects_stable_after_rely:
  assumes "delete_rely local shared shared'" and "delete_guarantee local shared"
  shows "delete_protects local shared' = delete_protects local shared"
proof (cases local)
  case None
  then show ?thesis by (simp add: delete_protects_def)
next
  case (Some position)
  with assms(2) have "delete_position_ok shared position" by (simp add: delete_guarantee_def)
  from delete_position_footprint_stable[OF _ this] assms(1) Some
  show ?thesis
    by (simp add: delete_protects_def)
qed

subsection \<open>Removing blobs never grows the footprint\<close>

lemma delete_position_protected_removed:
  assumes "blobs_removed repository_store repository_store'"
  shows "delete_position_protected repository_store' position
          \<subseteq> delete_position_protected repository_store position"
  using reachable_blobs_removed[OF assms] by (cases position) auto

lemma delete_position_footprint_removed:
  assumes "blobs_removed repository_store repository_store'"
  shows "delete_position_footprint repository_store' position
          \<subseteq> delete_position_footprint repository_store position"
proof
  fix blob_name
  assume "blob_name \<in> delete_position_footprint repository_store' position"
  then consider
      (expected) "blob_name \<in> delete_expected_protects repository_store' position"
    | (protected) "blob_name \<in> delete_position_protected repository_store' position"
    by (auto simp: delete_position_footprint_def)
  then show "blob_name \<in> delete_position_footprint repository_store position"
  proof cases
    case expected
    then obtain expected_generation repository_data where
      position: "delete_position_expected position = Some expected_generation"
      and at': "repository_data_at repository_store' expected_generation = Some repository_data"
      and member: "blob_name \<in> (if expected_generation = empty_repo_gen then {}
                                  else {Index_generation_blob expected_generation})
                                 \<union> reachable_blobs repository_store' repository_data"
      by (auto simp: delete_expected_protects_def split: option.splits)
    from repository_data_at_removed[OF assms at'] reachable_blobs_removed[OF assms] member position
    show ?thesis
      by (auto simp: delete_position_footprint_def delete_expected_protects_def)
  next
    case protected
    with delete_position_protected_removed[OF assms]
    show ?thesis
      by (auto simp: delete_position_footprint_def)
  qed
qed

lemma delete_protects_removed:
  assumes "blobs_removed (delete_store shared) repository_store'"
  shows "delete_protects local (shared\<lparr>delete_store := repository_store'\<rparr>)
           \<subseteq> delete_protects local shared"
  using delete_position_footprint_removed[OF assms]
  by (cases local) (auto simp: delete_protects_def)

text \<open>The form the removal component's assumption takes.\<close>

lemma delete_protects_shrink_on_removal:
  "delete_protects local (shared\<lparr>delete_store := delete_blobs_effect blob_names (delete_store shared)\<rparr>)
     \<subseteq> delete_protects local shared"
  by (rule delete_protects_removed[OF delete_blobs_effect_removed])

subsection \<open>The footprint and the rely\<close>

text \<open>
  The two conjuncts of the rely that say that blobs stay are the footprint staying present: a step
  of the environment satisfies them exactly when it removes no blob of the footprint. With
  @{text delete_protects_shrink_on_removal} this is what discharges the removal component's
  guarantee for the delete's blobs.
\<close>

lemma delete_rely_stays_iff_protects:
  "(rely_delete_expected_stays local shared shared'
    \<and> rely_delete_references_stay local shared shared')
   = (\<forall>blob_name \<in> delete_protects local shared.
        delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None)"
proof (cases local)
  case None
  then show ?thesis
    by (simp add: delete_protects_def rely_delete_expected_stays_def rely_delete_references_stay_def)
next
  case (Some position)
  show ?thesis
  proof
    assume rely: "rely_delete_expected_stays local shared shared'
                  \<and> rely_delete_references_stay local shared shared'"
    show "\<forall>blob_name \<in> delete_protects local shared.
            delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None"
    proof
      fix blob_name
      assume "blob_name \<in> delete_protects local shared"
      with Some have "blob_name \<in> delete_position_footprint (delete_store shared) position"
        by (simp add: delete_protects_def)
      then consider
          (expected) "blob_name \<in> delete_expected_protects (delete_store shared) position"
        | (protected) "blob_name \<in> delete_position_protected (delete_store shared) position"
        by (auto simp: delete_position_footprint_def)
      then show "delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None"
      proof cases
        case expected
        with rely Some show ?thesis
          by (auto simp: delete_expected_protects_def rely_delete_expected_stays_def
              split: option.splits if_splits)
      next
        case protected
        with rely Some show ?thesis
          by (auto simp: rely_delete_references_stay_def)
      qed
    qed
  next
    assume stays: "\<forall>blob_name \<in> delete_protects local shared.
                     delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None"
    with Some have stays': "\<forall>blob_name \<in> delete_position_footprint (delete_store shared) position.
                     delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None"
      by (simp add: delete_protects_def)
    have "rely_delete_references_stay local shared shared'"
      using stays' Some
      by (auto simp: rely_delete_references_stay_def delete_position_footprint_def)
    moreover have "rely_delete_expected_stays local shared shared'"
      unfolding rely_delete_expected_stays_def
    proof (intro allI impI)
      fix other_position expected repository_data
      assume local: "local = Some other_position"
        and position: "delete_position_expected other_position = Some expected"
        and at: "repository_data_at (delete_store shared) expected = Some repository_data"
      from local Some have same: "other_position = position" by simp
      show "(expected \<noteq> empty_repo_gen \<longrightarrow> delete_store shared' (Index_generation_blob expected) \<noteq> None)
            \<and> (\<forall>blob_name \<in> reachable_blobs (delete_store shared) repository_data.
                 delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None)"
      proof (intro conjI impI ballI)
        assume not_empty: "expected \<noteq> empty_repo_gen"
        have "Index_generation_blob expected \<in> delete_position_footprint (delete_store shared) position"
          using position at not_empty same
          by (auto simp: delete_position_footprint_def delete_expected_protects_def)
        moreover from root_blob_data[OF at not_empty]
        have "delete_store shared (Index_generation_blob expected) \<noteq> None" by simp
        ultimately show "delete_store shared' (Index_generation_blob expected) \<noteq> None"
          using stays' by blast
      next
        fix blob_name
        assume "blob_name \<in> reachable_blobs (delete_store shared) repository_data"
          and present: "delete_store shared blob_name \<noteq> None"
        then have "blob_name \<in> delete_position_footprint (delete_store shared) position"
          using position at same
          by (auto simp: delete_position_footprint_def delete_expected_protects_def)
        with stays' present show "delete_store shared' blob_name \<noteq> None" by blast
      qed
    qed
    ultimately show "rely_delete_expected_stays local shared shared'
                     \<and> rely_delete_references_stay local shared shared'" by blast
  qed
qed

end
