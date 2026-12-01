theory System_Store_Typed
  imports System_Writers
begin

section \<open>Every blob of the store has the kind of content its name says\<close>

text \<open>
  A blob named as a root generation holds repository data, a shard generation blob holds shard
  generation entries, and so on (@{text content_fits}), or is a partial blob that a failed write
  left (@{text content_fits} holds of it for every name, and it is not a present blob). Every write
  of every component writes content that fits its name, so the store stays typed
  (@{text link_store_typed}). Only the complete blobs are read: the theorems that read a content
  take it from a present blob.
\<close>

definition store_typed :: "repository_blob_store \<Rightarrow> bool"
  where "store_typed repository_store =
    (\<forall>blob_name content. repository_store blob_name = Some content
       \<longrightarrow> content_fits blob_name content)"

text \<open>
  A write that fails, that reports failure after taking effect or that leaves a partial blob also
  leaves the store typed.
\<close>

lemma store_typed_write:
  assumes "store_typed repository_store" and "content_fits blob_name content"
    and "(response, repository_store') \<in> write_blob fail blob_name content repository_store"
  shows "store_typed repository_store'"
proof -
  from write_blob_store_cases[OF assms(3)] show ?thesis
  proof (elim disjE)
    assume "repository_store' = repository_store"
    with assms(1) show ?thesis by simp
  next
    assume "repository_store' = write_blob_effect fail blob_name content repository_store"
    with assms(1,2) show ?thesis by (auto simp: store_typed_def write_blob_effect_def split: if_splits)
  next
    assume "repository_store blob_name = None
            \<and> repository_store' = repository_store(blob_name \<mapsto> partial_content)"
    with assms(1) show ?thesis by (auto simp: store_typed_def content_fits_def)
  qed
qed

text \<open>
  The same for the overwrite that can destroy the old blob: the blob is then absent or partial, and
  both leave the store typed.
\<close>

lemma store_typed_write_overwriting:
  assumes "store_typed repository_store" and "content_fits blob_name content"
    and "(response, repository_store') \<in> write_blob_overwriting
                                             fail
                                             blob_name
                                             content
                                             repository_store"
  shows "store_typed repository_store'"
proof -
  from write_blob_overwriting_cases[OF assms(3)] show ?thesis
  proof (elim disjE)
    assume "repository_store' = repository_store"
    with assms(1) show ?thesis by simp
  next
    assume "repository_store' = write_blob_effect fail blob_name content repository_store"
    with assms(1,2) show ?thesis by (auto simp: store_typed_def write_blob_effect_def split: if_splits)
  next
    assume "repository_store blob_name = None
            \<and> repository_store' = repository_store(blob_name \<mapsto> partial_content)"
    with assms(1) show ?thesis by (auto simp: store_typed_def content_fits_def)
  next
    assume "repository_store blob_name \<noteq> None
            \<and> \<not> fail
            \<and> (repository_store' = repository_store(blob_name := None)
               \<or> repository_store' = repository_store(blob_name \<mapsto> partial_content))"
    then show ?thesis
    proof (elim conjE disjE)
      assume "repository_store' = repository_store(blob_name := None)"
      with assms(1) show ?thesis by (auto simp: store_typed_def split: if_splits)
    next
      assume "repository_store' = repository_store(blob_name \<mapsto> partial_content)"
      with assms(1) show ?thesis by (auto simp: store_typed_def content_fits_def split: if_splits)
    qed
  qed
qed

lemma store_typed_write_atomic:
  assumes "store_typed repository_store" and "content_fits blob_name content"
    and "(response, repository_store') \<in> write_blob_atomic fail blob_name content repository_store"
  shows "store_typed repository_store'"
  using assms write_blob_atomic_store_cases[OF assms(3)]
  by (auto simp: store_typed_def write_blob_effect_def split: if_splits)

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
  assume "start_shard_clone records shared records' shared'"
  then have "shared' = shared" by (rule start_shard_clone_shared)
  with assms(2) show ?thesis by simp
next
  assume hyp: "write_clone_snapshot_blob records shared records' shared'"
  show ?thesis
    by (insert hyp[unfolded write_clone_snapshot_blob_def]; elim exE conjE; simp; rule store_typed_write[OF assms(2) content_fits_generation(2)]; assumption)
next
  assume hyp: "write_clone_generation_blob records shared records' shared'"
  show ?thesis
    by (insert hyp[unfolded write_clone_generation_blob_def]; elim exE conjE; simp; rule store_typed_write[OF assms(2) content_fits_generation(1)]; assumption)
next
  fix snapshot index shard new
  assume "report_shard_result snapshot index shard new records shared records' shared'"
  then show ?thesis using assms(2) by (auto simp: report_shard_result_def)
next
  fix snapshot index shard
  assume "fail_shard_snapshot snapshot index shard records shared records' shared'"
  then show ?thesis unfolding fail_shard_snapshot_def
  proof (elim disjE)
    assume "fail_read_history snapshot index shard records shared records' shared'"
    then show ?thesis using assms(2) by (auto simp: fail_read_history_def answer_shard_status_def)
  next
    assume hyp: "fail_write_generation snapshot index shard records shared records' shared'"
    show ?thesis
      by (insert hyp[unfolded fail_write_generation_def]; elim exE conjE; simp add: answer_shard_status_def;
          rule store_typed_write[OF assms(2) content_fits_generation(1)]; assumption)
  next
    assume hyp: "fail_upload_data snapshot index shard records shared records' shared'"
    show ?thesis
      by (insert hyp[unfolded fail_upload_data_def]; elim exE conjE; simp add: answer_shard_status_def;
          rule store_typed_write[OF assms(2) content_fits_generation(3)]; assumption)
  next
    assume hyp: "fail_write_shard_level_snapshot_blob
                     snapshot
                     index
                     shard
                     records
                     shared
                     records'
                     shared'"
    show ?thesis
      by (insert hyp[unfolded fail_write_shard_level_snapshot_blob_def]; elim exE conjE; simp add: answer_shard_status_def;
          rule store_typed_write[OF assms(2) content_fits_generation(2)]; assumption)
  next
    assume hyp: "fail_write_clone_snapshot_blob snapshot index shard records shared records' shared'"
    show ?thesis
      by (insert hyp[unfolded fail_write_clone_snapshot_blob_def]; elim exE conjE; simp add: answer_shard_status_def;
          rule store_typed_write[OF assms(2) content_fits_generation(2)]; assumption)
  next
    assume hyp: "fail_write_clone_generation_blob
                     snapshot
                     index
                     shard
                     records
                     shared
                     records'
                     shared'"
    show ?thesis
      by (insert hyp[unfolded fail_write_clone_generation_blob_def]; elim exE conjE; simp add: answer_shard_status_def;
          rule store_typed_write[OF assms(2) content_fits_generation(1)]; assumption)
  next
    assume "abandon_shard_snapshot snapshot index shard records shared records' shared'"
    then show ?thesis using assms(2) by (auto simp: abandon_shard_snapshot_def answer_shard_status_def)
  qed
qed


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
        rule store_typed_write_atomic[OF assms(2) content_fits_generation(4)]; assumption)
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

lemma root_fault_alone_step_typed:
  assumes "root_fault_alone_step local shared local' shared'"
    and "store_typed (root_store shared)"
  shows "store_typed (root_store shared')"
  using assms(1) unfolding root_fault_alone_step_def
proof (elim disjE)
  assume hyp: "root_write_index_blob_failed local shared local' shared'"
  show ?thesis
    by (insert hyp[unfolded root_write_index_blob_failed_def]; elim exE conjE; simp;
        rule store_typed_write_atomic[OF assms(2) content_fits_generation(4)]; assumption)
next
  assume "root_start_resolution local shared local' shared'"
  then show ?thesis using assms(2) by (auto simp: root_start_resolution_def)
next
  assume "root_resolve_list local shared local' shared'"
  then show ?thesis using assms(2) by (auto simp: root_resolve_list_def list_blobs_by_prefix_def)
next
  assume "root_resolve_read local shared local' shared'"
  then show ?thesis using assms(2)
    by (auto simp: root_resolve_read_def read_blob_def split: if_splits)
next
  assume hyp: "root_resolve_copy local shared local' shared'"
  show ?thesis
    by (insert hyp[unfolded root_resolve_copy_def]; elim exE conjE; simp;
        rule store_typed_write_atomic[OF assms(2) content_fits_generation(4)]; assumption)
next
  assume "root_late_landing local shared local' shared'"
  then obtain landed repository_data where
    shared': "shared' = shared\<lparr>root_store := land_blob
                                                 True
                                                 (Index_generation_blob landed)
                                                 (Repository_data_blob repository_data)
                                                 (root_store shared)\<rparr>"
    by (auto simp: root_late_landing_def)
  with assms(2) show ?thesis
    by (auto simp: store_typed_def land_blob_def write_blob_effect_def content_fits_def split: if_splits)
qed

lemma root_step_typed_all:
  assumes "root_protocol_step local shared event local' shared'
           \<or> root_fault_alone_step local shared local' shared'
           \<or> root_adopt_step local shared local' shared'"
    and "store_typed (root_store shared)"
  shows "store_typed (root_store shared')"
  using assms(2)
proof -
  from assms(1) show ?thesis
  proof (elim disjE)
    assume "root_protocol_step local shared event local' shared'"
    from root_step_typed[OF this assms(2)] show ?thesis .
  next
    assume "root_fault_alone_step local shared local' shared'"
    from root_fault_alone_step_typed[OF this assms(2)]
    show ?thesis .
  next
    assume "root_adopt_step local shared local' shared'"
    from root_adopt_step_store[OF this] assms(2) show ?thesis by simp
  qed
qed

lemma finalizer_step_typed:
  assumes "finalizer_step local shared event local' shared'"
    and "finalizer_guarantee local shared"
    and "store_typed (finalize_store shared)"
  shows "store_typed (finalize_store shared')"
  using assms(1) unfolding finalizer_step_def
proof (elim disjE conjE exE)
  assume "finalize_read_existing_data local shared local' shared'"
  then show ?thesis using assms(3)
    by (auto simp: finalize_read_existing_data_def dest: read_blob_store split: if_splits)
next
  assume hyp: "finalize_write_metadata_blob local shared local' shared'"
  from hyp obtain snapshot results expected existing metas outstanding blob_name response
      repository_store' where
    position: "local = Some (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 outstanding)"
    and member: "blob_name \<in> outstanding"
    and written: "(Write_succeeded, repository_store') \<in>
        write_blob False blob_name (metadata_blob_content blob_name) (finalize_store shared)"
    and shared': "finalize_store shared' = repository_store'"
    by (auto simp: finalize_write_metadata_blob_def)
  from assms(2) position have "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas"
    by (auto simp: finalizer_guarantee_def)
  with member have "content_fits blob_name (metadata_blob_content blob_name)"
    by (auto intro: metadata_blob_content_fits)
  from store_typed_write[OF assms(3) this written] shared'
  show ?thesis by simp
next
  fix snapshot expected request_results
  assume "finalize_start snapshot expected request_results local shared local' shared'"
  then show ?thesis using assms(3) by (auto simp: finalize_start_def)
next
  fix new_data expected
  assume "finalize_send_write_index_gen new_data expected local shared local' shared'"
  then show ?thesis using assms(3) by (auto simp: finalize_send_write_index_gen_def)
next
  fix new_generation
  assume "finalize_receive_published new_generation local shared local' shared'"
  then show ?thesis using assms(3) by (auto simp: finalize_receive_published_def)
next
  fix cleanup_list
  assume "finalize_emit_cleanup_list cleanup_list local shared local' shared'"
  then show ?thesis using assms(3) by (auto simp: finalize_emit_cleanup_list_def)
qed

lemma finalizer_fault_step_typed:
  assumes "finalizer_fault_step local shared event local' shared'"
    and "finalizer_guarantee local shared"
    and "store_typed (finalize_store shared)"
  shows "store_typed (finalize_store shared')"
  using assms(1) unfolding finalizer_fault_step_def
proof (elim disjE conjE exE)
  assume "finalizer_step local shared event local' shared'"
  then show ?thesis using finalizer_step_typed[OF _ assms(2,3)] by blast
next
  fix snapshot
  assume hyp: "finalize_write_metadata_blob_failed local shared local' shared'"
  from hyp obtain snapshot results expected existing metas outstanding blob_name
      repository_store' where
    position: "local = Some (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 outstanding)"
    and member: "blob_name \<in> outstanding"
    and written: "(Write_failed, repository_store') \<in>
        write_blob_overwriting
            False
            blob_name
            (metadata_blob_content blob_name)
            (finalize_store shared)"
    and shared': "shared' = shared\<lparr>
      finalize_store := repository_store',
      overwrote_blob := (overwrote_blob shared
                         \<or> metadata_overwritten (finalize_store shared) blob_name)
    \<rparr>"
    by (auto simp: finalize_write_metadata_blob_failed_def)
  from assms(2) position have "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas"
    by (auto simp: finalizer_guarantee_def)
  with member have "content_fits blob_name (metadata_blob_content blob_name)"
    by (auto intro: metadata_blob_content_fits)
  from store_typed_write_overwriting[OF assms(3) this written] shared'
  show ?thesis by simp
next
  assume "finalize_receive_publish_failed local shared local' shared'"
  then show ?thesis using assms(3) by (auto simp: finalize_receive_publish_failed_def)
qed

lemma delete_step_typed:
  assumes "delete_step local shared event local' shared'"
    and "store_typed (delete_store shared)"
  shows "store_typed (delete_store shared')"
  using delete_step_fresh[OF assms(1)]
proof
  assume "delete_store shared' = delete_store shared"
  then show ?thesis using assms(2) by simp
next
  assume "\<exists>index shard uuid content.
      uuid \<notin> chosen_uuids shared
      \<and> uuid \<in> chosen_uuids shared'
      \<and> delete_store shared' = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content)
      \<and> content_fits (Shard_generation_blob index shard uuid) content"
  then obtain index shard uuid content where
    "delete_store shared' = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content)"
    and "content_fits (Shard_generation_blob index shard uuid) content" by blast
  with assms(2) show ?thesis by (auto simp: store_typed_def split: if_splits)
qed

lemma delete_fault_step_typed:
  assumes "delete_fault_step local shared event local' shared'"
    and "delete_guarantee local shared"
    and "store_typed (delete_store shared)"
  shows "store_typed (delete_store shared')"
  using delete_fault_step_fresh[OF assms(2,1)]
proof
  assume "delete_store shared' = delete_store shared"
  then show ?thesis using assms(3) by simp
next
  assume "\<exists>index shard uuid content.
      delete_store shared (Shard_generation_blob index shard uuid) = None
      \<and> uuid \<notin> chosen_uuids shared
      \<and> uuid \<in> chosen_uuids shared'
      \<and> delete_store shared' = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content)
      \<and> content_fits (Shard_generation_blob index shard uuid) content"
  then obtain index shard uuid content where
    "delete_store shared' = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content)"
    and "content_fits (Shard_generation_blob index shard uuid) content" by blast
  with assms(3) show ?thesis by (auto simp: store_typed_def split: if_splits)
qed

lemma removal_step_typed:
  assumes "system_removal.removal_guarantee local shared"
    and "system_removal.removal_step local shared event local' shared'"
    and "store_typed (removal_store shared)"
  shows "store_typed (removal_store shared')"
  using removal_step_store[OF assms(1,2)]
proof
  assume "removal_store shared' = removal_store shared"
  then show ?thesis using assms(3) by simp
next
  assume "\<exists>removed. removal_store shared' = delete_blobs_effect removed (removal_store shared)
                    \<and> removed \<inter> system_protected shared = {}"
  then obtain removed where "removal_store shared' = delete_blobs_effect removed (removal_store shared)" by blast
  with assms(3) show ?thesis by (auto simp: store_typed_def delete_blobs_effect_def split: if_splits)
qed


text \<open>
  Every stored blob holds content of the kind its name says (the typing of the store). Each writer
  writes content that is determined by the blob's name.
\<close>

definition link_store_typed :: "system \<Rightarrow> bool"
  where "link_store_typed sys = store_typed (system_store (system_common sys))"

lemma link_store_typed_initial:
  assumes "system_initial sys"
  shows "link_store_typed sys"
proof -
  from assms have "system_store (system_common sys) = Map.empty"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_store_typed_def store_typed_def)
qed

lemma link_store_typed_step:
  assumes guarantee: "system_guarantee sys" and typed: "link_store_typed sys"
    and step: "system_step participants sys sys'"
  shows "link_store_typed sys'"
proof -
  from guarantee have finalize_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    and delete_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    and removal_g: "system_removal.removal_guarantee (system_removal sys) (removal_shared_of sys)"
    by (simp_all add: system_guarantee_def)
  from typed have store: "store_typed (system_store (system_common sys))"
    by (simp add: link_store_typed_def)
  from system_step_writer[OF step] show ?thesis
  proof (elim disjE)
    assume "system_common sys' = system_common sys"
    with typed show ?thesis by (simp add: link_store_typed_def)
  next
    assume "snapshot_status_published sys sys'"
    with typed show ?thesis by (auto simp: snapshot_status_published_def link_store_typed_def)
  next
    assume "shard_writes participants sys sys'"
    then obtain event shared_after results where
      step': "shard_snapshotter_step
                  (system_shard sys)
                  (shard_view (system_common sys))
                  event
                  (system_shard sys')
                  shared_after"
      and "system_common sys' = shard_inject shared_after (system_common sys)"
      by (auto simp: shard_writes_def)
    with shard_step_typed[OF step'] store show ?thesis
      by (auto simp: link_store_typed_def shard_inject_def shard_view_def)
  next
    assume "root_writes participants sys sys'"
    then obtain event shared_after where
      step': "root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  event
                  (system_root sys')
                  shared_after
              \<or> root_fault_alone_step
                    (system_root sys)
                    (root_view (system_common sys))
                    (system_root sys')
                    shared_after
              \<or> root_adopt_step
                    (system_root sys)
                    (root_view (system_common sys))
                    (system_root sys')
                    shared_after"
      and "system_common sys' = root_inject shared_after (system_common sys)"
      by (auto simp: root_writes_def)
    with root_step_typed_all[OF step'] store show ?thesis
      by (auto simp: link_store_typed_def root_inject_def root_view_def)
  next
    assume "finalize_writes participants sys sys'"
    then obtain event shared_after where
      step': "finalizer_fault_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  event
                  (system_finalize sys')
                  shared_after"
      and "system_common sys' = finalize_inject shared_after (system_common sys)"
      by (auto simp: finalize_writes_def)
    with finalizer_fault_step_typed[OF step' finalize_g] store
    show ?thesis
      by (auto simp: link_store_typed_def finalize_inject_def finalize_view_def)
  next
    assume "delete_writes participants sys sys'"
    then obtain event shared_after where
      step': "delete_fault_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  event
                  (system_delete sys')
                  shared_after"
      and "system_common sys' = delete_inject shared_after (system_common sys)"
      by (auto simp: delete_writes_def)
    with delete_fault_step_typed[OF step' delete_g] store
    show ?thesis
      by (auto simp: link_store_typed_def delete_inject_def delete_view_def)
  next
    assume "removal_writes participants sys sys'"
    then obtain event shared_after where
      step': "system_removal.removal_step
                  (system_removal sys)
                  (removal_shared_of sys)
                  event
                  (system_removal sys')
                  shared_after"
      and "system_common sys' = removal_inject shared_after (system_common sys)"
      by (auto simp: removal_writes_def)
    with removal_step_typed[OF removal_g step'] store
    show ?thesis
      by (auto simp: link_store_typed_def removal_inject_def removal_shared_of_def)
  next
    assume "restore_writes participants sys sys'"
    then obtain event shared_after where
      step': "restore_step
                  (system_restore sys)
                  (restore_view (system_common sys))
                  event
                  (system_restore sys')
                  shared_after"
      and "system_common sys' = restore_inject shared_after (system_common sys)"
      by (auto simp: restore_writes_def)
    from restore_step_shared[OF step'] have "shared_after = restore_view (system_common sys)" by simp
    with typed show ?thesis
      by (auto simp: link_store_typed_def restore_inject_def restore_view_def \<open>system_common sys' = _\<close>)
  next
    assume "system_restart sys sys'"
    with typed show ?thesis by (simp add: link_store_typed_def)
  qed
qed

end
