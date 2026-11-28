theory Generation_Preservation_Data_Node
  imports Generation_Invariants
begin

section \<open>Preservation of the generation invariant by the data node's rules\<close>

text \<open>One preservation lemma per rule of the snapshot start, of @{text snapshotShard} and of the data node's report.\<close>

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
            (Shard_generation_content (with_added_snapshot
                                           history
                                           (snapshot_name_of snapshot)
                                           (reused \<union> new_files)))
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
                     Shard_generation_content (with_added_snapshot
                                                   history
                                                   (snapshot_name_of snapshot)
                                                   (reused \<union> new_files)))"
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

end
