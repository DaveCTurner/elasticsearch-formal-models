theory Delete_Snapshots_Guarantees
  imports Delete_Snapshots_Writes
begin

section \<open>The delete's guarantees\<close>

text \<open>
  The three obligations of the framework, the guarantee in every reachable state, and the named
  guarantees of the contract as consequences of it: DC-G4 (nothing is emitted for removal before
  the new root is published, the list is fixed only after it and the request to the root protocol
  goes only after the new shard generation blobs are written), DC-G5 (the data published is
  @{const remove_snapshots} of the data read for exactly the requested snapshots) and the removal
  list of DC-G1 and DC-G6. DC-G3 (completion before removal, a fact about the tails) and DC-G7 are
  not modelled here, and neither are the parts of DC-G1, DC-G2 and DC-G6 that concern a tail
  removing a blob.
\<close>

subsection \<open>The three obligations and the guarantee in every reachable state\<close>

lemma delete_guarantee_initial: "delete.guarantee_initial delete_guarantee"
  unfolding delete.guarantee_initial_def
  by (auto simp: delete_initial_def delete_guarantee_def delete_uuid_blobs_used_def)

lemma delete_guarantee_local_step: "delete.guarantee_local_step delete_guarantee"
  unfolding delete.guarantee_local_step_def delete.local_step_def
  using delete_step_guarantee by blast

lemma delete_guarantee_environment_step: "delete.guarantee_environment_step delete_guarantee"
  unfolding delete.guarantee_environment_step_def
  using delete_guarantee_after_rely by blast

text \<open>The guarantee holds in every reachable composite state of the delete.\<close>

theorem delete_guarantee_holds:
  "delete.reachable_state local shared \<Longrightarrow> delete_guarantee local shared"
  using delete.guarantee_holds[OF delete_guarantee_initial delete_guarantee_local_step
      delete_guarantee_environment_step] .

subsection \<open>What the delete writes\<close>

text \<open>
  No step replaces a blob, and the only blobs a step creates are shard generation blobs: the delete
  writes no root blob, no metadata blob, no shard snapshot blob and no data blob, and it removes
  nothing. This is the delete's side of the no-overwrite and confinement obligations of the other
  components (FN-R3, FN-R5, RP-R2, SH-R3).
\<close>

lemma delete_step_store:
  assumes "delete_guarantee local shared"
    and "delete_step local shared event local' shared'"
  shows "store_extends (delete_store shared) (delete_store shared')"
    and "\<And>blob_name. delete_store shared' blob_name \<noteq> delete_store shared blob_name
            \<Longrightarrow> \<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid"
proof -
  have store: "delete_store shared' = delete_store shared
               \<or> (\<exists>index shard uuid content.
                    delete_store shared (Shard_generation_blob index shard uuid) = None
                    \<and> delete_store shared'
                        = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content))"
    using assms(2) unfolding delete_step_def
  proof (elim disjE conjE exE)
    assume "delete_list_root_blobs local shared local' shared'"
    then show ?thesis
      by (auto simp: delete_list_root_blobs_def list_blobs_by_prefix_store)
  next
    assume "delete_read_old_data local shared local' shared'"
    then show ?thesis
      by (auto simp: delete_read_old_data_def read_blob_store split: if_splits)
  next
    assume "delete_list_index_containers local shared local' shared'"
    then show ?thesis
      by (auto simp: delete_list_index_containers_def list_blobs_by_prefix_store)
  next
    fix key
    assume "delete_list_shard key local shared local' shared'"
    then show ?thesis
      by (auto simp: delete_list_shard_def list_blobs_by_prefix_store)
  next
    fix key
    assume "delete_read_shard_generation key local shared local' shared'"
    then obtain run rewrite_map names entries repository_store' where
      position: "local = Some (Rewrite_shards run rewrite_map)"
      and listed: "rewrite_map key = Some (Shard_listed names)"
      and read: "case shard_generations (run_old run) (fst key) (snd key) of
            Some New_shard_generation \<Rightarrow> entries_empty entries
            \<and> repository_store' = delete_store shared
          | Some (Shard_generation uuid) \<Rightarrow>
              (Blob_content (Shard_generation_content entries), repository_store') \<in>
                read_blob (Shard_generation_blob (fst key) (snd key) uuid) (delete_store shared)
          | None \<Rightarrow> False"
      and shared': "shared' = shared\<lparr>delete_store := repository_store'\<rparr>"
      by (auto simp: delete_read_shard_generation_def)
    have "repository_store' = delete_store shared"
      using read read_blob_store by (auto split: option.splits shard_generation.splits)
    with shared' show ?thesis by simp
  next
    fix key
    assume "delete_write_shard_generation key local shared local' shared'"
    then obtain run rewrite_map names entries new_uuid response repository_store' where
      position: "local = Some (Rewrite_shards run rewrite_map)"
      and read: "rewrite_map key = Some (Shard_read names entries)"
      and written: "(response, repository_store') \<in>
          write_blob
              False
              (Shard_generation_blob (fst key) (snd key) new_uuid)
              (Shard_generation_content
                 (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))
              (delete_store shared)"
      and fresh: "new_uuid \<notin> chosen_uuids shared"
      and shared': "shared' = shared\<lparr>
        delete_store   := repository_store',
        chosen_uuids   := insert new_uuid (chosen_uuids shared),
        overwrote_blob := (overwrote_blob shared
                           \<or> delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) \<noteq> None)
      \<rparr>"
      by (auto simp: delete_write_shard_generation_def)
    from assms(1) have used: "delete_uuid_blobs_used shared" by (simp add: delete_guarantee_def)
    have absent: "delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) = None"
    proof (rule ccontr)
      assume present: "delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) \<noteq> None"
      have "blob_uuid (Shard_generation_blob (fst key) (snd key) new_uuid) = Some new_uuid" by simp
      with present used have "new_uuid \<in> chosen_uuids shared"
        unfolding delete_uuid_blobs_used_def by blast
      with fresh show False by blast
    qed
    from write_blob_overwrite[OF written] shared' absent
    show ?thesis by auto
  next
    fix targets expected
    assume "delete_start targets expected local shared local' shared'"
    then show ?thesis by (auto simp: delete_start_def)
  next
    fix new_data expected
    assume "delete_send_write_index_gen new_data expected local shared local' shared'"
    then show ?thesis by (auto simp: delete_send_write_index_gen_def)
  next
    fix new_generation preserved
    assume "delete_receive_published new_generation preserved local shared local' shared'"
    then show ?thesis by (auto simp: delete_receive_published_def)
  next
    fix new_generation shard_gens
    assume "delete_report_done new_generation shard_gens local shared local' shared'"
    then show ?thesis by (auto simp: delete_report_done_def)
  next
    fix blobs containers
    assume "delete_emit_removal_list blobs containers local shared local' shared'"
    then show ?thesis by (auto simp: delete_emit_removal_list_def)
  qed
  from store show "store_extends (delete_store shared) (delete_store shared')"
    by (auto simp: store_extends_refl store_extends_write)
  from store show "\<And>blob_name. delete_store shared' blob_name \<noteq> delete_store shared blob_name
            \<Longrightarrow> \<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid"
    by (auto split: if_splits)
qed

subsection \<open>DC-G4: publish before removal\<close>

text \<open>The labelled steps of the interface are the rules of the delete that emit or consume them.\<close>

lemma delete_step_send:
  assumes "delete_step
               local
               shared
               (Some (Delete_write_sent (Write_index_gen new_data expected)))
               local'
               shared'"
  shows "delete_send_write_index_gen new_data expected local shared local' shared'"
  using assms unfolding delete_step_def by simp


text \<open>
  The delete starts from the request: its snapshots and expected generation are the event's.
\<close>

lemma dc_g5_start_carries_targets:
  assumes "delete_step
               local
               shared
               (Some (Delete_requested (Delete_start targets expected)))
               local'
               shared'"
  shows "local' = Some (List_root_blobs targets expected)"
  using assms by (auto simp: delete_step_def delete_start_def)

text \<open>
  The request to the root protocol goes only after every shard to rewrite is rewritten (its new
  shard generation blob written, or the shard needing none), and the data sent references only
  blobs that are present: the root and metadata blobs and the blobs of the snapshots that stay, and
  the new shard generation blobs (RP-R3 for the delete, write-before-reference). Its history is
  sound.
\<close>

theorem dc_g4_write_before_reference:
  assumes "delete.reachable_state local shared"
    and "delete_step
             local
             shared
             (Some (Delete_write_sent (Write_index_gen new_data expected)))
             local'
             shared'"
  obtains run rewrite_map where
    "local = Some (Rewrite_shards run rewrite_map)"
    "expected = run_expected run"
    "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run).
       \<exists>update retained blobs. rewrite_map key = Some (Shard_rewritten update retained blobs)"
    "new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    "references_present (delete_store shared) new_data"
    "history_sound (delete_store shared) new_data"
proof -
  from delete_step_send[OF assms(2)] have send:
    "delete_send_write_index_gen new_data expected local shared local' shared'" .
  from send obtain run rewrite_map where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and rewritten: "shards_rewritten rewrite_map"
    and expected: "expected = run_expected run"
    and new: "new_data
              = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    and local': "local' = Some (Await_publication run rewrite_map new_data)"
    and shared': "shared' = shared"
    by (auto simp: delete_send_write_index_gen_def)
  from delete_guarantee_holds[OF assms(1)] have guarantee: "delete_guarantee local shared" .
  from delete_send_write_index_gen_guarantee[OF guarantee send]
  have "delete_guarantee local' shared'" .
  from delete_guarantee_position[OF this local'] obtain
    refs: "references_present (delete_store shared') new_data"
    and history: "history_sound (delete_store shared') new_data"
    by (auto simp only: delete_position_ok.simps)
  have same_store: "delete_store shared' = delete_store shared" using shared' by simp
  from refs have refs: "references_present (delete_store shared) new_data" by (simp add: same_store)
  from history have history: "history_sound (delete_store shared) new_data" by (simp add: same_store)
  from delete_guarantee_position[OF guarantee position]
  obtain
    complete: "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None"
    by (auto simp only: delete_position_ok.simps)
  have rewritten_all: "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run).
          \<exists>update retained blobs. rewrite_map key = Some (Shard_rewritten update retained blobs)"
  proof
    fix key
    assume "key \<in> shards_to_rewrite (run_old run) (run_targets run)"
    with complete obtain progress where known: "rewrite_map key = Some progress" by blast
    from rewritten have all: "\<forall>key progress. rewrite_map key = Some progress
        \<longrightarrow> (\<exists>update retained blobs. progress = Shard_rewritten update retained blobs)"
      unfolding shards_rewritten_def .
    from all[rule_format, OF known] obtain update retained blobs where
      "progress = Shard_rewritten update retained blobs" by blast
    with known show "\<exists>update retained blobs. rewrite_map key = Some (Shard_rewritten
                                                                         update
                                                                         retained
                                                                         blobs)"
      by blast
  qed
  show thesis by (rule that[OF position expected rewritten_all new refs history])
qed

text \<open>
  Nothing is emitted for removal before the new root is published. A step that emits the removal
  list leaves the position @{const Emit_removal_list}, which the delete reaches only by receiving
  @{const Published} and reporting done, and whose list was fixed at a generation above the expected
  one and above the empty generation. The delete removes nothing itself: the list is its only output
  towards removal.
\<close>

theorem dc_g4_removal_after_publication:
  assumes "delete.reachable_state local shared"
    and "delete_step
             local
             shared
             (Some (Removal_emitted (Delete_cleanup_list blobs containers)))
             local'
             shared'"
  obtains run rewrite_map new_data published where
    "local = Some (Emit_removal_list run rewrite_map new_data published (blobs, containers))"
    "empty_repo_gen < published" "run_expected run < published"
    "\<exists>preserved. (blobs, containers) = delete_removals run rewrite_map new_data published preserved"
proof -
  from assms(2) obtain run rewrite_map new_data published where
    position: "local = Some (Emit_removal_list
                                 run
                                 rewrite_map
                                 new_data
                                 published
                                 (blobs, containers))"
    by (auto simp: delete_step_def delete_emit_removal_list_def)
  from delete_guarantee_position[OF delete_guarantee_holds[OF assms(1)] position]
  obtain positive: "empty_repo_gen < published" "run_expected run < published"
    and list: "\<exists>preserved. (blobs, containers)
                           = delete_removals run rewrite_map new_data published preserved"
    by (auto simp only: delete_position_ok.simps)
  from position positive list show thesis by (rule that)
qed

text \<open>
  The list is fixed by the publication and never recomputed: the step that receives @{const Published}
  fixes it, as a function of the data and the generation, and the steps after it carry it unchanged.
\<close>

theorem dc_g4_list_fixed_by_publication:
  assumes "delete_step
               local
               shared
               (Some (Delete_published (Published new_generation) preserved))
               local'
               shared'"
  obtains run rewrite_map new_data where
    "local = Some (Await_publication run rewrite_map new_data)"
    "local' = Some (Report_deleted
                        run
                        rewrite_map
                        new_data
                        new_generation
                        (delete_removals run rewrite_map new_data new_generation preserved))"
  using assms by (auto simp: delete_step_def delete_receive_published_def)

theorem dc_g4_list_carried:
  assumes "delete_step local shared event local' shared'"
    and "local = Some (Report_deleted run rewrite_map new_data published removals)"
  shows "local' = Some (Emit_removal_list run rewrite_map new_data published removals)"
  using assms by (auto simp: delete_step_def delete_report_done_def delete_start_def
      delete_list_root_blobs_def delete_read_old_data_def delete_list_index_containers_def
      delete_list_shard_def delete_read_shard_generation_def delete_write_shard_generation_def
      delete_send_write_index_gen_def delete_receive_published_def delete_emit_removal_list_def)

subsection \<open>DC-G5: all or nothing\<close>

text \<open>
  The data published is @{const remove_snapshots} of the data read, for exactly the snapshots that
  were requested. They are gone, with their shards and index metadata blobs. Every other snapshot
  keeps its shards and its references. The names stay unique and the history stays sound. When the
  delete receives @{const Published}, the root blob of the generation holds that data.
\<close>

theorem dc_g5_published_data:
  assumes "delete.reachable_state local shared"
    and "delete_step
             local
             shared
             (Some (Delete_published (Published new_generation) preserved))
             local'
             shared'"
  obtains run rewrite_map new_data where
    "local = Some (Await_publication run rewrite_map new_data)"
    "delete_store shared (Index_generation_blob new_generation) = Some (Repository_data_blob new_data)"
    "new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    "\<forall>snapshot \<in> run_targets run. snapshot \<notin> snapshots new_data
                                  \<and> snapshot_shards new_data snapshot = {}
                                  \<and> (\<forall>index. index_meta_data_generations new_data snapshot index = None)"
    "snapshots new_data = snapshots (run_old run) - run_targets run"
    "keeps_remaining_snapshots (run_targets run) (run_old run) new_data"
    "inj_on snapshot_name_of (snapshots new_data)"
    "history_sound (delete_store shared) new_data"
proof -
  from assms(2) obtain run rewrite_map new_data where
    position: "local = Some (Await_publication run rewrite_map new_data)"
    and blob: "delete_store shared (Index_generation_blob new_generation) = Some (Repository_data_blob new_data)"
    by (auto simp: delete_step_def delete_receive_published_def)
  from delete_guarantee_position[OF delete_guarantee_holds[OF assms(1)] position]
  obtain
    member: "run_targets run \<subseteq> snapshots (run_old run)"
    and names: "inj_on snapshot_name_of (snapshots new_data)"
    and new: "new_data
              = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    and history: "history_sound (delete_store shared) new_data"
    by (auto simp only: delete_position_ok.simps)
  have gone: "\<forall>snapshot \<in> run_targets run. snapshot \<notin> snapshots new_data
                                           \<and> snapshot_shards new_data snapshot = {}
                                           \<and> (\<forall>index. index_meta_data_generations
                                                          new_data
                                                          snapshot
                                                          index
                                                      =
                                                       None)"
    unfolding new by (auto simp: remove_snapshots_def)
  have remaining: "snapshots new_data = snapshots (run_old run) - run_targets run"
    using new by simp
  have keeps: "keeps_remaining_snapshots (run_targets run) (run_old run) new_data"
    using new remove_snapshots_keeps_remaining_snapshots by simp
  from position blob new gone remaining keeps names history
  show thesis by (rule that)
qed

text \<open>
  The new shard generation blob of a shard lists exactly the entries of the snapshots that stay:
  those of the old blob, each unchanged, for the snapshots of the index that stay, and none for a
  snapshot that is removed (the snapshot names are unique). This is the sound, not exact, lower
  bound again: the entries a surviving snapshot's entry lists are kept as they were, so nothing a
  snapshot that stays used is dropped, and what is dropped is only what the removed snapshots'
  entries alone listed.
\<close>

theorem dc_g5_new_shard_generation_blob:
  assumes "delete.reachable_state local shared"
    and "delete_write_shard_generation key local shared local' shared'"
  obtains run rewrite_map entries retained new_uuid where
    "local = Some (Rewrite_shards run rewrite_map)"
    "old_shard_entries (delete_store shared) (run_old run) (fst key) (snd key) entries"
    "retained = retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries"
    "delete_store shared' (Shard_generation_blob (fst key) (snd key) new_uuid)
       = Some (Shard_generation_content retained)"
    "\<forall>snapshot \<in> run_targets run. retained (snapshot_name_of snapshot) = None"
    "\<forall>snapshot \<in> index_snapshots (run_old run) (fst key) - run_targets run.
       retained (snapshot_name_of snapshot) = entries (snapshot_name_of snapshot)"
proof -
  from assms(2) obtain run rewrite_map names entries new_uuid response repository_store' where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and read: "rewrite_map key = Some (Shard_read names entries)"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob (fst key) (snd key) new_uuid)
            (Shard_generation_content
               (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))
            (delete_store shared)"
    and shared': "shared' = shared\<lparr>
      delete_store   := repository_store',
      chosen_uuids   := insert new_uuid (chosen_uuids shared),
      overwrote_blob := (overwrote_blob shared
                         \<or> delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) \<noteq> None)
    \<rparr>"
    by (auto simp: delete_write_shard_generation_def)
  from delete_guarantee_position[OF delete_guarantee_holds[OF assms(1)] position]
  obtain
    member: "run_targets run \<subseteq> snapshots (run_old run)"
    and sound: "delete_data_sound (delete_store shared) (run_old run)"
    and progress: "\<forall>key progress. rewrite_map key = Some progress
          \<longrightarrow> key \<in> shards_to_rewrite (run_old run) (run_targets run)
            \<and> shard_progress_ok shared run key progress"
    by (auto simp only: delete_position_ok.simps)
  from progress read have "shard_progress_ok shared run key (Shard_read names entries)" by blast
  then have old_entries: "old_shard_entries
                              (delete_store shared)
                              (run_old run)
                              (fst key)
                              (snd key)
                              entries"
    by simp
  from sound have names: "inj_on snapshot_name_of (snapshots (run_old run))"
    by (simp add: delete_data_sound_def)
  from write_blob_overwrite[OF written] shared' have
    content: "delete_store shared' (Shard_generation_blob (fst key) (snd key) new_uuid)
                = Some (Shard_generation_content
                          (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))"
    by simp
  have gone: "\<forall>snapshot \<in> run_targets run.
      retain_entries
          (surviving_names (run_old run) (run_targets run) (fst key))
          entries
          (snapshot_name_of snapshot)
      =
       None"
    using retain_entries_removed_gone[OF names _ ] member by blast
  have kept: "\<forall>snapshot \<in> index_snapshots (run_old run) (fst key) - run_targets run.
      retain_entries
          (surviving_names (run_old run) (run_targets run) (fst key))
          entries
          (snapshot_name_of snapshot)
      =
       entries (snapshot_name_of snapshot)"
    by (auto simp: retain_entries_def surviving_names_def)
  show thesis by (rule that[OF position old_entries refl content gone kept])
qed

subsection \<open>DC-G1 and DC-G6: the removal list\<close>

text \<open>
  The removal list, once fixed, names nothing the new data reaches: no root blob of a snapshot that
  stays or of a generation that stays, no index metadata blob that a snapshot that stays shares, no
  blob a remaining snapshot or a new shard generation blob names, and nothing in a container the new
  data still has an index for. A data blob that several snapshots share is in the list only if no
  remaining snapshot lists it and the new shard generation blob does not (DC-G6). This is about the
  data that the new root holds: whether another operation's data names a blob in the list is DC-G2,
  which the removal tails prove.
\<close>

theorem dc_g6_removals_unreferenced:
  assumes "delete.reachable_state local shared"
    and "local = Some (Report_deleted run rewrite_map new_data published removals)"
  shows "\<exists>preserved. removals = delete_removals run rewrite_map new_data published preserved"
    and "removals_unreferenced (delete_store shared) new_data removals"
    and "delete_store shared (Index_generation_blob published) = Some (Repository_data_blob new_data)"
proof -
  from delete_guarantee_position[OF delete_guarantee_holds[OF assms(1)] assms(2)]
  obtain
    list: "\<exists>preserved. removals = delete_removals run rewrite_map new_data published preserved"
    and unreferenced: "removals_unreferenced (delete_store shared) new_data removals"
    and blob: "delete_store shared (Index_generation_blob published) = Some (Repository_data_blob new_data)"
    by (auto simp only: delete_position_ok.simps)
  show "\<exists>preserved. removals = delete_removals run rewrite_map new_data published preserved" by (rule list)
  show "removals_unreferenced (delete_store shared) new_data removals" by (rule unreferenced)
  show "delete_store shared (Index_generation_blob published) = Some (Repository_data_blob new_data)"
    by (rule blob)
qed

text \<open>
  The list is a function of the old and new data, the generation and what the delete listed, from the
  moment it is fixed until it is emitted (DC-G1: fixed once, not recomputed).
\<close>

theorem dc_g1_removals_fixed:
  assumes "delete.reachable_state local shared"
    and "local = Some (Emit_removal_list run rewrite_map new_data published removals)"
  shows "\<exists>preserved. removals = delete_removals run rewrite_map new_data published preserved"
proof -
  from delete_guarantee_position[OF delete_guarantee_holds[OF assms(1)] assms(2)]
  obtain
    list: "\<exists>preserved. removals = delete_removals run rewrite_map new_data published preserved"
    by (auto simp only: delete_position_ok.simps)
  show ?thesis by (rule list)
qed

subsection \<open>Nothing leaks, as far as the model can say\<close>

text \<open>
  The list contains every blob that the delete listed and that only the removed snapshots
  referenced. A root @{text "snap-"} or @{text "meta-"} blob that the new data does not reference,
  and a root generation below the new one, if the delete listed it:
\<close>

lemma stale_root_blobs_complete:
  assumes "blob_name \<in> listed" and "root_container_blob blob_name"
    and "blob_name \<notin> referenced_blobs new"
    and "\<forall>generation. blob_name = Index_generation_blob generation \<longrightarrow> generation < new_generation"
  shows "blob_name \<in> stale_root_blobs new new_generation listed"
  using assms
  by (cases blob_name)
    (auto simp: stale_root_blobs_def referenced_blobs_def snapshot_references_def)

text \<open>
  An index metadata blob that the old data references and the new data does not, in an index that
  still has a snapshot, is in the list: only removed snapshots used it.
\<close>

lemma unreferenced_index_metadata_complete:
  assumes "Index_metadata_blob index uuid \<in> referenced_blobs old"
    and "Index_metadata_blob index uuid \<notin> referenced_blobs (remove_snapshots removed updates old)"
    and "index \<in> data_indices (remove_snapshots removed updates old)"
  shows "Index_metadata_blob index uuid \<in> unreferenced_index_metadata old removed"
proof -
  from assms(1) obtain snapshot where member: "snapshot \<in> snapshots old"
    and meta: "index_meta_data_generations old snapshot index = Some uuid"
    by (auto simp: referenced_blobs_def snapshot_references_def shard_generation_blobs_def)
  have "snapshot \<in> removed"
  proof (rule ccontr)
    assume "snapshot \<notin> removed"
    with member meta have "Index_metadata_blob index uuid
        \<in> referenced_blobs (remove_snapshots removed updates old)"
      by (auto simp: referenced_blobs_def snapshot_references_def remove_snapshots_def)
    with assms(2) show False by blast
  qed
  have affected: "snapshot \<in> index_snapshots old index \<inter> removed"
    using member meta \<open>snapshot \<in> removed\<close> by (auto simp: index_snapshots_def)
  from assms(3) have surviving: "index_snapshots old index - removed \<noteq> {}"
    by (simp add: remove_snapshots_data_indices)
  have unused: "\<forall>other \<in> index_snapshots old index - removed.
                  index_meta_data_generations old other index \<noteq> Some uuid"
  proof
    fix other
    assume "other \<in> index_snapshots old index - removed"
    then have "other \<in> snapshots old" "other \<notin> removed" by (auto simp: index_snapshots_def)
    show "index_meta_data_generations old other index \<noteq> Some uuid"
    proof
      assume "index_meta_data_generations old other index = Some uuid"
      with \<open>other \<in> snapshots old\<close> \<open>other \<notin> removed\<close>
      have
        "Index_metadata_blob index uuid \<in> referenced_blobs (remove_snapshots removed updates old)"
        by (auto simp: referenced_blobs_def snapshot_references_def remove_snapshots_def)
      with assms(2) show False by blast
    qed
  qed
  have witness: "\<exists>other \<in> index_snapshots old index \<inter> removed.
                   index_meta_data_generations old other index = Some uuid"
    using affected meta by blast
  from affected surviving unused witness show ?thesis
    by (auto simp: unreferenced_index_metadata_def index_needs_processing_def)
qed

text \<open>An index container the delete listed and the new data has no snapshot for is in the list.\<close>

lemma removed_containers_complete:
  "index \<in> listed \<Longrightarrow> index \<notin> data_indices new \<Longrightarrow> index \<in> removed_containers new listed"
  by (simp add: removed_containers_def)

text \<open>
  In a rewritten shard, a blob the delete listed in the shard container is in the list if it is a
  shard generation blob, a shard-level @{text "snap-"} blob of a snapshot that does not stay, or a
  data blob that the new shard generation blob does not list. If no snapshot stays in the shard, all
  of them are. The Java leaves a blob that a snapshot that stays might use, and that is all it
  leaves.
\<close>

lemma shard_removal_blobs_complete:
  assumes "blob_name \<in> listed"
  shows "(\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid)
           \<Longrightarrow> blob_name \<in> shard_removal_blobs surviving retained listed"
    and "blob_name = Shard_snapshot_blob index shard snapshot \<Longrightarrow> snapshot \<notin> surviving
           \<Longrightarrow> blob_name \<in> shard_removal_blobs surviving retained listed"
    and "blob_name = Data_blob index shard uuid \<Longrightarrow> Stored_file uuid \<notin> listed_files retained
           \<Longrightarrow> blob_name \<in> shard_removal_blobs surviving retained listed"
    and "entries_empty retained \<Longrightarrow> blob_name \<in> shard_removal_blobs surviving retained listed"
  using assms by (auto simp: shard_removal_blobs_def)

end
