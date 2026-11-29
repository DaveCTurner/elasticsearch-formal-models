theory Wip_Theory
  imports "Snapshots.System_Closure"
begin

definition store_typed :: "repository_blob_store \<Rightarrow> bool"
  where "store_typed repository_store =
    (\<forall>blob_name content. repository_store blob_name = Some content
       \<longrightarrow> content_fits blob_name content)"

lemma store_typed_write:
  assumes "store_typed repository_store" and "content_fits blob_name content"
    and "(response, repository_store') \<in> write_blob fail blob_name content repository_store"
  shows "store_typed repository_store'"
  using assms
  by (auto simp: store_typed_def write_blob_def write_blob_effect_def split: if_splits)

lemma content_fits_generation [simp]:
  "content_fits (Shard_generation_blob index shard uuid) (Shard_generation_content history)"
  "content_fits (Shard_snapshot_blob index shard snapshot_id) (Shard_snapshot_content files)"
  "content_fits (Data_blob index shard uuid) Data_content"
  "content_fits (Index_generation_blob root_generation) (Repository_data_blob repository_data)"
  by (simp_all add: content_fits_def)

lemma shard_step_typed:
  assumes "shard_snapshotter_step records shared event records' shared'"
    and "store_typed (shard_store shared)"
  shows "store_typed (shard_store shared')"
  using assms unfolding shard_snapshotter_step_def
proof (elim disjE conjE exE)
  assume "start_shard_snapshot records shared records' shared'"
  then show ?thesis using assms(2) by (auto simp: start_shard_snapshot_def)
next
  assume "read_shard_generation_blob records shared records' shared'"
  then show ?thesis using assms(2)
    by (auto simp: read_shard_generation_blob_def read_blob_def)
next
  assume hyp: "write_generation_blob records shared records' shared'"
  show ?thesis
    by (insert hyp[unfolded write_generation_blob_def]; elim exE conjE; simp; rule store_typed_write[OF assms(2) content_fits_generation(1)]; assumption)
next
  assume hyp: "upload_data_blob records shared records' shared'"
  show ?thesis
    by (insert hyp[unfolded upload_data_blob_def]; elim exE conjE; simp; rule store_typed_write[OF assms(2) content_fits_generation(3)]; assumption)
next
  assume hyp: "write_shard_level_snapshot_blob records shared records' shared'"
  show ?thesis
    by (insert hyp[unfolded write_shard_level_snapshot_blob_def]; elim exE conjE; simp; rule store_typed_write[OF assms(2) content_fits_generation(2)]; assumption)
next
  fix snapshot index shard new
  assume "report_shard_result snapshot index shard new records shared records' shared'"
  then show ?thesis using assms(2) by (auto simp: report_shard_result_def)
qed


lemma blob_exists_store: "(exists, store') \<in> blob_exists blob_name store \<Longrightarrow> store' = store"
  by (simp add: blob_exists_def)

lemma root_step_typed:
  assumes "root_protocol_step local shared event local' shared'"
    and "store_typed (root_store shared)"
  shows "store_typed (root_store shared')"
  using assms(1) unfolding root_protocol_step_def
proof (elim disjE conjE exE)
  assume "root_set_pending_generation local shared local' shared'"
  then show ?thesis using assms(2) by (auto simp: root_set_pending_generation_def)
next
  assume "root_ensure_safe_generation_exists local shared local' shared'"
  then show ?thesis using assms(2)
    by (auto simp: root_ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits)
next
  assume "root_mark_repo_corrupted local shared local' shared'"
  then show ?thesis using assms(2) by (auto simp: root_mark_repo_corrupted_def)
next
  assume hyp: "root_write_index_blob local shared local' shared'"
  show ?thesis
    by (insert hyp[unfolded root_write_index_blob_def]; elim exE conjE; simp;
        rule store_typed_write[OF assms(2) content_fits_generation(4)]; assumption)
next
  fix repository_data expected
  assume "root_start_write_index_gen repository_data expected local shared local' shared'"
  then show ?thesis using assms(2)
    by (auto simp: root_start_write_index_gen_def dest: blob_exists_store split: if_splits)
next
  fix new
  assume "root_set_safe_generation new local shared local' shared'"
  then show ?thesis using assms(2) by (auto simp: root_set_safe_generation_def)
qed

end
