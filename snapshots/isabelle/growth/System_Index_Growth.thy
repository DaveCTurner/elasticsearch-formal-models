theory System_Index_Growth
  imports Snapshots.System_Container_Links
begin

section \<open>The indices a finalize or a delete names grow only from the data it reads\<close>

text \<open>
  The index ids a delete or a finalize names change in one place only, when it reads the data of
  its expected generation, or (for the finalize) when it starts with the results of its snapshot.
  Everything else keeps or shrinks the set.
\<close>

lemma data_indices_finalize_add_snapshot:
  "data_indices (finalize_add_snapshot snapshot_id results metas existing)
     \<subseteq> data_indices existing \<union> {index. \<exists>shard. results (index, shard) \<noteq> None}
       \<union> {index. metas index \<noteq> None}"
  by (auto simp: finalize_add_snapshot_def add_snapshot_def data_indices_def index_snapshots_def
      split: if_splits)

lemma delete_read_old_data_at:
  assumes "delete_read_old_data local shared local' shared'"
  shows "\<exists>targets expected root_blobs old.
           local = Some (Read_old_data targets expected root_blobs)
           \<and> local' = Some (List_index_containers targets expected root_blobs old)
           \<and> repository_data_at (delete_store shared) expected = Some old"
  using assms unfolding delete_read_old_data_def
proof (elim exE conjE)
  fix targets expected root_blobs old repository_store'
  assume "local = Some (Read_old_data targets expected root_blobs)"
    and read: "if expected = empty_repo_gen
          then old = empty_repository_data \<and> repository_store' = delete_store shared
          else (Blob_content (Repository_data_blob old), repository_store') \<in>
                 read_blob (Index_generation_blob expected) (delete_store shared)"
    and "local' = Some (List_index_containers targets expected root_blobs old)"
  then show ?thesis
    by (cases "expected = empty_repo_gen")
       (auto simp: repository_data_at_def read_blob_def split: option.splits)
qed

lemma delete_step_indices:
  assumes "delete_step local shared event local' shared'"
  shows "delete_indices local' \<subseteq> delete_indices local
         \<union> {index. \<exists>targets expected root_blobs.
                local = Some (Read_old_data targets expected root_blobs)
                \<and> index \<in> safe_data_indices (delete_store shared) expected}"
  using assms unfolding delete_step_def
proof (elim disjE)
  assume "event = None \<and> (delete_list_root_blobs local shared local' shared'
      \<or> delete_read_old_data local shared local' shared'
      \<or> delete_list_index_containers local shared local' shared'
      \<or> (\<exists>key. delete_list_shard key local shared local' shared'
              \<or> delete_read_shard_generation key local shared local' shared'
              \<or> delete_write_shard_generation key local shared local' shared'))"
  then have h: "delete_list_root_blobs local shared local' shared'
      \<or> delete_read_old_data local shared local' shared'
      \<or> delete_list_index_containers local shared local' shared'
      \<or> (\<exists>key. delete_list_shard key local shared local' shared'
              \<or> delete_read_shard_generation key local shared local' shared'
              \<or> delete_write_shard_generation key local shared local' shared')" by blast
  show ?thesis
  proof (cases "delete_read_old_data local shared local' shared'")
    case True
    from delete_read_old_data_at[OF True]
    show ?thesis by (auto simp: delete_indices_def safe_data_indices_def)
  next
    case False
    with h have "delete_list_root_blobs local shared local' shared'
      \<or> delete_list_index_containers local shared local' shared'
      \<or> (\<exists>key. delete_list_shard key local shared local' shared'
              \<or> delete_read_shard_generation key local shared local' shared'
              \<or> delete_write_shard_generation key local shared local' shared')" by blast
    note h' = this[unfolded delete_list_root_blobs_def delete_list_index_containers_def
      delete_list_shard_def delete_read_shard_generation_def delete_write_shard_generation_def]
    show ?thesis using h'
      apply (elim disjE)
      apply (elim exE conjE)
      apply (auto simp: delete_indices_def)
      done
  qed
next
  assume "\<exists>targets expected. event = Some (Delete_requested (Delete_start targets expected))
          \<and> delete_start targets expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_start_def delete_indices_def)
next
  assume "\<exists>new_data expected. event = Some (Delete_write_sent (Write_index_gen new_data expected))
          \<and> delete_send_write_index_gen new_data expected local shared local' shared'"
  then show ?thesis
    by (auto simp: delete_send_write_index_gen_def delete_indices_def remove_snapshots_data_indices remove_snapshots_index_snapshots data_indices_def)
next
  assume "\<exists>new_generation preserved. event = Some (Delete_published (Published new_generation) preserved)
          \<and> delete_receive_published new_generation preserved local shared local' shared'"
  then show ?thesis by (auto simp: delete_receive_published_def delete_indices_def)
next
  assume "\<exists>new_generation shard_gens. event = Some (Delete_reported (Delete_done new_generation shard_gens))
          \<and> delete_report_done new_generation shard_gens local shared local' shared'"
  then show ?thesis by (auto simp: delete_report_done_def delete_indices_def)
next
  assume "\<exists>blobs containers. event = Some (Removal_emitted (Delete_cleanup_list blobs containers))
          \<and> delete_emit_removal_list blobs containers local shared local' shared'"
  then show ?thesis by (auto simp: delete_emit_removal_list_def delete_indices_def)
qed

end
