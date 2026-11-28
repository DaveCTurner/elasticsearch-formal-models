theory Generation_Preservation
  imports Generation_Invariants
begin

section \<open>Preservation of the generation invariant by every rule\<close>

text \<open>One preservation lemma per rule, and the lemma for every step.\<close>

lemma start_snapshot_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "start_snapshot state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain in_progress' where state': "state' = state\<lparr>snapshots_in_progress := in_progress'\<rparr>"
    by (auto simp: start_snapshot_def)
  show ?thesis
    by (rule generation_invariant_data_node_step[OF assms(1)])
      (use state' generation_invariant_stored_uuids[OF assms(1)]
         generation_invariant_shard_chosen_uuids[OF assms(1)] in
         \<open>auto split: if_splits\<close>)
qed

lemma start_snapshot_shard_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "start_snapshot_shard state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot index shard previous where
    state': "state' = state\<lparr>shard_in_flight := (shard_in_flight state)
                                ((index, shard) \<mapsto> initial_shard_position
                                                      snapshot
                                                      index
                                                      shard
                                                      previous)\<rparr>"
    by (auto simp: start_snapshot_shard_def)
  have "shard_chosen_uuids (initial_shard_position snapshot index shard previous) = {}"
    by (cases previous) simp_all
  then show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' generation_invariant_stored_uuids[OF assms(1)]
         generation_invariant_shard_chosen_uuids[OF assms(1)] in
         \<open>auto split: if_splits\<close>)
qed

lemma read_shard_generation_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "read_shard_generation state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot index shard previous history repository_store' where
    in_flight: "shard_in_flight state (index, shard) = Some (Read_shard_generation
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 previous)"
    and read: "(Blob_content (Shard_generation_content history), repository_store') \<in>
        read_blob (Shard_generation_blob index shard previous) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store      := repository_store',
      shard_in_flight := (shard_in_flight state)
                           ((index, shard) \<mapsto> Write_shard_generation_blob
                                                 snapshot
                                                 index
                                                 shard
                                                 history)
    \<rparr>"
    by (auto simp: read_shard_generation_def)
  from read_blob_store[OF read] have "repository_store' = blob_store state" .
  then show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' generation_invariant_stored_uuids[OF assms(1)]
         generation_invariant_shard_chosen_uuids[OF assms(1)] in \<open>auto split: if_splits\<close>)
qed

lemma write_data_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_data_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files outstanding uuid response
      repository_store' where
    in_flight: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 new_generation
                                                                 files
                                                                 outstanding)"
    and member: "uuid \<in> outstanding"
    and written: "(response, repository_store') \<in>
        write_blob False (Data_blob index shard uuid) Data_content (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation
                                                  files
                                                  (outstanding - {uuid})),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Data_blob index shard uuid) \<noteq> None)
    \<rparr>"
    by (auto simp: write_data_blob_def)
  from write_blob_overwrite[OF written]
  have store: "repository_store' = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content)"
    by simp
  have "stored_uuids repository_store' \<subseteq> stored_uuids (blob_store state)
          \<union> set_option (blob_uuid (Data_blob index shard uuid))"
    unfolding store by (rule stored_uuids_write)
  moreover have "shard_chosen_uuids (Write_data_blobs
                                         snapshot
                                         index
                                         shard
                                         new_generation
                                         files
                                         outstanding) \<subseteq> used_uuids state"
    by (rule generation_invariant_shard_chosen_uuids[OF assms(1) in_flight])
  ultimately show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' store member generation_invariant_stored_uuids[OF assms(1)]
         generation_invariant_shard_chosen_uuids[OF assms(1)] in
         \<open>auto simp: subset_iff split: if_splits\<close>)
qed

lemma write_shard_snapshot_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_shard_snapshot_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files response repository_store' where
    in_flight: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 new_generation
                                                                 files
                                                                 {})"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob index shard snapshot)
            (Shard_snapshot_content files)
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Report_shard_generation
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_snapshot_blob index shard snapshot) \<noteq> None)
    \<rparr>"
    by (auto simp: write_shard_snapshot_blob_def)
  from write_blob_overwrite[OF written]
  have store: "repository_store' = (blob_store state)
                (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    by simp
  have "stored_uuids repository_store' \<subseteq> stored_uuids (blob_store state)
          \<union> set_option (blob_uuid (Shard_snapshot_blob index shard snapshot))"
    unfolding store by (rule stored_uuids_write)
  moreover have "shard_chosen_uuids (Write_data_blobs snapshot index shard new_generation files {})
                   \<subseteq> used_uuids state"
    by (rule generation_invariant_shard_chosen_uuids[OF assms(1) in_flight])
  ultimately show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' store generation_invariant_stored_uuids[OF assms(1)]
         generation_invariant_shard_chosen_uuids[OF assms(1)] in
         \<open>auto simp: subset_iff split: if_splits\<close>)
qed

lemma report_shard_generation_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "report_shard_generation state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain in_progress' index shard where
    state': "state' = state\<lparr>
      snapshots_in_progress := in_progress',
      shard_in_flight       := (shard_in_flight state)((index, shard) := None)
    \<rparr>"
    by (auto simp: report_shard_generation_def)
  show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' generation_invariant_stored_uuids[OF assms(1)]
         generation_invariant_shard_chosen_uuids[OF assms(1)] in \<open>auto split: if_splits\<close>)
qed

lemma write_shard_generation_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_shard_generation_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot index shard history new_generation reused new_files response
      repository_store' where
    in_flight: "shard_in_flight state (index, shard) = Some (Write_shard_generation_blob
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 history)"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob index shard new_generation)
            (Shard_generation_content (history \<union> reused \<union> new_files))
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation
                                                  (reused \<union> new_files)
                                                  {uuid. Stored_file uuid \<in> new_files}),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_generation_blob index shard new_generation)
                             \<noteq> None),
      used_uuids       := used_uuids state
                          \<union> insert new_generation (data_file_uuid ` new_files)
    \<rparr>"
    by (auto simp: write_shard_generation_blob_def)
  from write_blob_overwrite[OF written]
  have store: "repository_store' = (blob_store state)
                  (Shard_generation_blob index shard new_generation \<mapsto>
                     Shard_generation_content (history \<union> reused \<union> new_files))"
    by simp
  have "stored_uuids repository_store' \<subseteq> stored_uuids (blob_store state)
          \<union> set_option (blob_uuid (Shard_generation_blob index shard new_generation))"
    unfolding store by (rule stored_uuids_write)
  moreover have "{uuid. Stored_file uuid \<in> new_files} \<subseteq> data_file_uuid ` new_files"
    by (auto simp: image_iff) (metis data_file_uuid.simps(1))
  ultimately show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' store generation_invariant_stored_uuids[OF assms(1)]
         generation_invariant_shard_chosen_uuids[OF assms(1)] in
         \<open>auto simp: subset_iff split: if_splits\<close>)
qed

lemma start_finalize_snapshot_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "start_finalize_snapshot state state'"
  shows "generation_invariant state'"
  using assms
  by (fastforce simp: start_finalize_snapshot_def generation_clause_defs)

lemma get_repository_data_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "get_repository_data state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected existing metas repository_store' where
    in_flight: "in_flight state = Some (Get_repository_data snapshot generations expected)"
    and read: "if expected = empty_repo_gen
               then existing = empty_repository_data \<and> repository_store' = blob_store state
               else (Blob_content (Repository_data_blob existing), repository_store') \<in>
                      read_blob (Index_generation_blob expected) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store := repository_store',
      in_flight  := Some (Write_metadata_blobs
                              snapshot
                              generations
                              expected
                              existing
                              metas
                              (snapshot_metadata_blobs snapshot metas)),
      used_uuids := used_uuids state \<union> {uuid. \<exists>index. metas index = Some uuid}
    \<rparr>"
    by (auto simp: get_repository_data_def)
  from read read_blob_store have store: "repository_store' = blob_store state"
    by (auto split: if_splits)
  have chosen: "{uuid. \<exists>blob_name \<in> snapshot_metadata_blobs snapshot metas.
                          blob_uuid blob_name = Some uuid}
                \<subseteq> {uuid. \<exists>index. metas index = Some uuid}"
    by (auto simp: snapshot_metadata_blobs_def)
  show ?thesis
    by (rule generation_invariant_frame[OF assms(1)])
      (use state' store in_flight chosen generation_invariant_stored_uuids[OF assms(1)]
         generation_invariant_shard_chosen_uuids[OF assms(1)] in
         \<open>auto simp: subset_iff split: if_splits\<close>)
qed

lemma write_metadata_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_metadata_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected existing metas outstanding blob_name response
      repository_store' where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            outstanding)"
    and member: "blob_name \<in> outstanding"
    and written: "(response, repository_store') \<in>
        write_blob False blob_name (metadata_blob_content blob_name) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      in_flight        := Some (Write_metadata_blobs
                                    snapshot
                                    generations
                                    expected
                                    existing
                                    metas
                                    (outstanding - {blob_name})),
      blob_overwritten := (blob_overwritten state \<or> blob_store state blob_name \<noteq> None)
    \<rparr>"
    by (auto simp: write_metadata_blob_def)
  from write_blob_overwrite[OF written]
  have store: "repository_store' = (blob_store state)(blob_name \<mapsto> metadata_blob_content blob_name)"
    by simp
  from generation_invariant_confined[OF assms(1) in_flight]
  have confined: "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas" by simp
  have not_root: "\<forall>blob_generation. blob_name \<noteq> Index_generation_blob blob_generation"
    using snapshot_metadata_blobs_not_root member confined by blast
  have "stored_uuids repository_store' \<subseteq> stored_uuids (blob_store state)
          \<union> set_option (blob_uuid blob_name)"
    unfolding store by (rule stored_uuids_write)
  moreover have chosen: "finalize_chosen_uuids (Write_metadata_blobs
                                                    snapshot
                                                    generations
                                                    expected
                                                    existing
                                                    metas
                                                    outstanding)
                           \<subseteq> used_uuids state"
    by (rule generation_invariant_finalize_chosen_uuids[OF assms(1) in_flight])
  ultimately have uuids: "stored_uuids repository_store' \<subseteq> used_uuids state"
    using member generation_invariant_stored_uuids[OF assms(1)]
    by (auto simp: subset_iff split: option.splits)
  show ?thesis
  proof (rule generation_invariant_frame[OF assms(1)])
    show "repository_metadata state' = repository_metadata state" using state' by simp
    show "index_blob_written_twice state' = index_blob_written_twice state" using state' by simp
    show "\<And>blob_generation. blob_store state' (Index_generation_blob blob_generation)
            = blob_store state (Index_generation_blob blob_generation)"
      using state' store not_root by fastforce
    show "\<And>operation. in_flight state' = Some operation \<Longrightarrow>
            \<exists>previous. in_flight state = Some previous
                       \<and> finalize_expected_generation operation = finalize_expected_generation previous
                       \<and> protocol_position operation = protocol_position previous"
      using state' in_flight by auto
    show "stored_uuids (blob_store state') \<subseteq> used_uuids state'"
      using state' uuids by auto
    show "\<And>key operation. shard_in_flight state' key = Some operation
            \<Longrightarrow> shard_chosen_uuids operation \<subseteq> used_uuids state'"
      using state' generation_invariant_shard_chosen_uuids[OF assms(1)] by auto
    show "\<And>operation. in_flight state' = Some operation
            \<Longrightarrow> finalize_chosen_uuids operation \<subseteq> used_uuids state'"
      using state' chosen by (auto simp: subset_iff)
    show "\<And>operation. in_flight state' = Some operation \<Longrightarrow> outstanding_confined operation"
      using state' confined by auto
  qed
qed

lemma start_write_index_gen_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "start_write_index_gen state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected existing metas where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            {})"
    and state': "state' = state\<lparr>
      in_flight := Some (Write_index_gen snapshot
                           (Set_pending_generation (add_snapshot snapshot generations metas existing)
                              expected))
    \<rparr>"
    by (auto simp: start_write_index_gen_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  show ?thesis
    using assms(1) state' generation
    unfolding generation_clause_defs
    by simp
qed

text \<open>
  A step of the root-blob protocol touches only the metadata, the root blobs and the master's
  record, which stays at a protocol position or ends. It preserves the clauses about UUIDs and
  confinement, so the rule has to show only the clauses about generations.
\<close>

lemma generation_invariant_protocol_step:
  assumes "generation_invariant state"
    and "in_flight state = Some (Write_index_gen snapshot position)"
    and "in_flight state' = None
         \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
    and "shard_in_flight state' = shard_in_flight state"
    and "used_uuids state' = used_uuids state"
    and "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)"
    and "\<not> index_blob_written_twice state'"
    and "generation_at_most_pending state'"
    and "pending_at_least_empty state'"
    and "index_blobs_not_above_pending state'"
    and "operation_generations state'"
  shows "generation_invariant state'"
proof -
  have uuids: "uuids_used state'"
    using assms(1,3,4,5,6) generation_invariant_stored_uuids[OF assms(1)]
      generation_invariant_shard_chosen_uuids[OF assms(1)]
    by (auto simp: uuids_used_def subset_iff)
  have confined: "finalize_writes_confined state'"
    using assms(3) by (auto simp: finalize_writes_confined_def)
  show ?thesis
    using assms(7,8,9,10,11) uuids confined
    by (simp add: generation_invariant_def no_index_blob_overwrite_def)
qed

lemma set_pending_generation_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "set_pending_generation state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_pending_generation repository_data expected))"
    and task: "(new, metadata') = set_pending_generation_task (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata := metadata',
      in_flight           := Some (Write_index_gen snapshot
                                     (Ensure_safe_generation_exists repository_data expected new))
    \<rparr>"
    by (auto simp: set_pending_generation_def)
  from task have new: "new = pending_generation (repository_metadata state) + 1"
    and metadata': "metadata' = repository_metadata state
                      \<lparr>pending_generation := pending_generation (repository_metadata state) + 1\<rparr>"
    by (simp_all add: set_pending_generation_task_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using state' by auto
    show "shard_in_flight state' = shard_in_flight state" using state' by simp
    show "used_uuids state' = used_uuids state" using state' by simp
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)" using state' by simp
    show "\<not> index_blob_written_twice state'" using state' twice by simp
    show "generation_at_most_pending state'"
      using state' metadata' at_most by (simp add: generation_at_most_pending_def)
    show "pending_at_least_empty state'"
      using state' metadata' at_least by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'"
      using state' metadata' not_above by (auto simp: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using state' metadata' new generation at_most not_above
      by (auto simp: operation_generations_def generation_at_most_pending_def
          index_blobs_not_above_pending_def less_Suc_eq_le)
  qed
qed

lemma ensure_safe_generation_exists_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "ensure_safe_generation_exists state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Ensure_safe_generation_exists
                                               repository_data
                                               expected
                                               new))"
    by (auto simp: ensure_safe_generation_exists_def)
  have store: "blob_store state' = blob_store state"
    using assms(2) in_flight
    by (auto simp: ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits)
  have metadata: "repository_metadata state' = repository_metadata state"
    and flag: "index_blob_written_twice state' = index_blob_written_twice state"
    and shard: "shard_in_flight state' = shard_in_flight state"
    and used: "used_uuids state' = used_uuids state"
    using assms(2) in_flight
    by (auto simp: ensure_safe_generation_exists_def split: if_splits)
  have in_flight': "\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position')
                                \<and> (position' = Write_index_blob repository_data expected new
                                   \<or> position' = Mark_repo_corrupted expected)"
    using assms(2) in_flight
    by (auto simp: ensure_safe_generation_exists_def split: if_splits)
  then obtain position' where
    in_flight': "in_flight state' = Some (Write_index_gen snapshot position')"
    and position': "position' = Write_index_blob repository_data expected new
                    \<or> position' = Mark_repo_corrupted expected"
    by blast
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have old: "generation (repository_metadata state) = expected"
    "pending_generation (repository_metadata state) = new
     \<and> expected < new
     \<and> (\<forall>blob_generation. blob_store state (Index_generation_blob blob_generation) \<noteq> None
         \<longrightarrow> blob_generation < new)"
    by simp_all
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using in_flight' by auto
    show "shard_in_flight state' = shard_in_flight state" by (rule shard)
    show "used_uuids state' = used_uuids state" by (rule used)
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)" using store by simp
    show "\<not> index_blob_written_twice state'" using flag twice by simp
    show "generation_at_most_pending state'" using at_most metadata
      by (simp add: generation_at_most_pending_def)
    show "pending_at_least_empty state'" using at_least metadata
      by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'" using not_above metadata store
      by (simp add: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using in_flight' position' metadata store old
      by (auto simp: operation_generations_def)
  qed
qed

lemma mark_repo_corrupted_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "mark_repo_corrupted state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot expected succeeded metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot (Mark_repo_corrupted expected))"
    and task: "(succeeded, metadata') = mark_repo_corrupted_task expected (repository_metadata state)"
    and state': "state' = state\<lparr>repository_metadata := metadata', in_flight := None\<rparr>"
    by (auto simp: mark_repo_corrupted_def)
  from task have metadata': "pending_generation metadata' = pending_generation (repository_metadata state)
                             \<and> (generation metadata' = generation (repository_metadata state)
                                \<or> generation metadata' = corrupted_repo_gen)"
    by (auto simp: mark_repo_corrupted_task_def split: if_splits)
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using state' by simp
    show "shard_in_flight state' = shard_in_flight state" using state' by simp
    show "used_uuids state' = used_uuids state" using state' by simp
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)" using state' by simp
    show "\<not> index_blob_written_twice state'" using state' twice by simp
    show "generation_at_most_pending state'"
      using state' metadata' at_most at_least
      by (auto simp: generation_at_most_pending_def pending_at_least_empty_def corrupted_repo_gen_def
          empty_repo_gen_def)
    show "pending_at_least_empty state'"
      using state' metadata' at_least by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'"
      using state' metadata' not_above by (simp add: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using state' by (simp add: operation_generations_def)
  qed
qed

lemma write_index_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_index_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response repository_store' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_blob repository_data expected new))"
    and written: "(response, repository_store') \<in> write_blob
                                                      True
                                                      (Index_generation_blob new)
                                                      (Repository_data_blob repository_data)
                                                      (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store               := repository_store',
      in_flight                := (case response of
                       Write_succeeded \<Rightarrow>
                         Some (Write_index_gen snapshot (Write_index_latest
                                                             repository_data
                                                             expected
                                                             new))
                     | Already_exists \<Rightarrow> None),
      index_blob_written_twice := (index_blob_written_twice state
                                   \<or> response = Already_exists),
      written_repository_data  := (case response of
                                    Write_succeeded \<Rightarrow>
                                      (written_repository_data state)(new \<mapsto> repository_data)
                                  | Already_exists \<Rightarrow> written_repository_data state)
    \<rparr>"
    by (auto simp: write_index_blob_def)
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have generation: "generation (repository_metadata state) = expected"
    and claim: "pending_generation (repository_metadata state) = new
                \<and> expected < new
                \<and> (\<forall>blob_generation.
                     blob_store state (Index_generation_blob blob_generation) \<noteq> None
                     \<longrightarrow> blob_generation < new)"
    by simp_all
  then have absent: "blob_store state (Index_generation_blob new) = None" by blast
  from write_blob_create_if_absent_missing[OF written absent]
  have response: "response = Write_succeeded"
    and store: "repository_store' = (blob_store state)(Index_generation_blob new \<mapsto>
      Repository_data_blob repository_data)"
    by simp_all
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using state' response by simp
    show "shard_in_flight state' = shard_in_flight state" using state' by simp
    show "used_uuids state' = used_uuids state" using state' by simp
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)"
      using state' store by (auto simp: stored_uuids_def)
    show "\<not> index_blob_written_twice state'" using state' response twice by simp
    show "generation_at_most_pending state'"
      using state' at_most by (simp add: generation_at_most_pending_def)
    show "pending_at_least_empty state'"
      using state' at_least by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'"
      using state' store claim not_above
      by (auto simp: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using state' response store claim generation
      by (auto simp: operation_generations_def)
  qed
qed

lemma write_index_latest_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_index_latest state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response repository_store' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_latest repository_data expected new))"
    and written: "(response, repository_store') \<in> write_blob
                                                      False
                                                      Index_latest_blob
                                                      (Index_latest_generation new)
                                                      (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store := repository_store',
      in_flight  := Some (Write_index_gen snapshot (Set_safe_generation repository_data expected new))
    \<rparr>"
    by (auto simp: write_index_latest_def)
  from write_blob_overwrite[OF written]
  have store: "repository_store' = (blob_store state)(Index_latest_blob \<mapsto> Index_latest_generation new)"
    by simp
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have generation: "generation (repository_metadata state) = expected"
    and claim: "pending_generation (repository_metadata state) = new
                \<and> expected < new"
    by simp_all
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using state' by simp
    show "shard_in_flight state' = shard_in_flight state" using state' by simp
    show "used_uuids state' = used_uuids state" using state' by simp
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)"
      using state' store by (auto simp: stored_uuids_def)
    show "\<not> index_blob_written_twice state'" using state' twice by simp
    show "generation_at_most_pending state'"
      using state' at_most by (simp add: generation_at_most_pending_def)
    show "pending_at_least_empty state'"
      using state' at_least by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'"
      using state' store not_above by (auto simp: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using state' store claim generation by (auto simp: operation_generations_def)
  qed
qed

lemma set_safe_generation_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "set_safe_generation state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new succeeded metadata' cleanups where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_safe_generation repository_data expected new))"
    and task: "(succeeded, metadata')
               = set_safe_generation_task expected new (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata      := metadata',
      in_flight                := None,
      snapshots_in_progress    := (if succeeded
                                   then complete_snapshot_task snapshot (snapshots_in_progress state)
                                   else snapshots_in_progress state),
      finalized                := (if succeeded then insert snapshot (finalized state)
                                   else finalized state),
      finalization_generations := (if succeeded
                                then (finalization_generations state)(snapshot \<mapsto> new)
                                else finalization_generations state),
      cleanup_in_flight        := cleanups
    \<rparr>"
    by (auto simp: set_safe_generation_def)
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have claim: "pending_generation (repository_metadata state) = new"
    by simp
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  have metadata': "generation metadata' \<le> pending_generation metadata'
                   \<and> empty_repo_gen \<le> pending_generation metadata'
                   \<and> pending_generation metadata' = pending_generation (repository_metadata state)"
    using task claim at_most at_least
    by (auto simp: set_safe_generation_task_def generation_at_most_pending_def
        pending_at_least_empty_def split: if_splits)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using state' by simp
    show "shard_in_flight state' = shard_in_flight state" using state' by simp
    show "used_uuids state' = used_uuids state" using state' by simp
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)" using state' by simp
    show "\<not> index_blob_written_twice state'" using state' twice by simp
    show "generation_at_most_pending state'"
      using state' metadata' by (simp add: generation_at_most_pending_def)
    show "pending_at_least_empty state'"
      using state' metadata' by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'"
      using state' metadata' not_above by (simp add: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using state' by (simp add: operation_generations_def)
  qed
qed

text \<open>A restore step changes only the restore records, which no clause mentions.\<close>

lemma restore_step_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "restore_step state state'"
  shows "generation_invariant state'"
  using assms restore_step_fields[OF assms(2)]
  unfolding generation_clause_defs by simp

text \<open>
  The cleanup deletes blobs, so the root blobs and the stored UUIDs only shrink, and nothing else
  that the clauses mention changes.
\<close>

lemma delete_old_metadata_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "delete_old_metadata_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain outstanding blob_name response repository_store' where
    deleted: "(response, repository_store')
              \<in> delete_blobs_ignoring_if_not_exists {blob_name} (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store        := repository_store',
      cleanup_in_flight := add_cleanup
                             (outstanding - {blob_name})
                             (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})
    \<rparr>"
    unfolding delete_old_metadata_blob_def by blast
  have shrink: "\<And>other. blob_store state' other \<noteq> None \<Longrightarrow> blob_store state' other = blob_store state other"
    using delete_blobs_keeps_content[OF deleted] state' by simp
  have stored: "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)"
    unfolding stored_uuids_def using shrink by fastforce
  from assms(1) have
    "generation_at_most_pending state" "pending_at_least_empty state"
    "index_blobs_not_above_pending state" "operation_generations state"
    "no_index_blob_overwrite state" "uuids_used state" "finalize_writes_confined state"
    by (simp_all add: generation_invariant_def)
  then show ?thesis
    using state' shrink stored
    unfolding generation_invariant_def generation_at_most_pending_def pending_at_least_empty_def
      index_blobs_not_above_pending_def operation_generations_def no_index_blob_overwrite_def
      uuids_used_def finalize_writes_confined_def
    by (auto 4 4 split: if_splits)
qed

theorem system_step_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "system_step state state'"
  shows "generation_invariant state'"
  using assms unfolding system_step_def
  by (blast intro:
      start_snapshot_preserves_generation_invariant
      start_snapshot_shard_preserves_generation_invariant
      read_shard_generation_preserves_generation_invariant
      write_shard_generation_blob_preserves_generation_invariant
      write_data_blob_preserves_generation_invariant
      write_shard_snapshot_blob_preserves_generation_invariant
      report_shard_generation_preserves_generation_invariant
      start_finalize_snapshot_preserves_generation_invariant
      get_repository_data_preserves_generation_invariant
      write_metadata_blob_preserves_generation_invariant
      start_write_index_gen_preserves_generation_invariant
      set_pending_generation_preserves_generation_invariant
      ensure_safe_generation_exists_preserves_generation_invariant
      mark_repo_corrupted_preserves_generation_invariant
      write_index_blob_preserves_generation_invariant
      write_index_latest_preserves_generation_invariant
      set_safe_generation_preserves_generation_invariant
      delete_old_metadata_blob_preserves_generation_invariant
      restore_step_preserves_generation_invariant)

end
