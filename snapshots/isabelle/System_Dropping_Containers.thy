theory System_Dropping_Containers
  imports System_Restore_Rows
begin

section \<open>Every index of the system is minted, and so is the index of any blob in the store\<close>

text \<open>
  The live indices were all named by a create (A3 for index ids), or are named by the data of the
  register, and the data only names indices that were live: so every live index is minted. Every blob in
  the store is written by an operation that holds its index among its live indices, so the index of a
  blob in the store is minted too. That is what a container to drop needs: it must be an index no
  create can name again.
\<close>

definition live_minted :: "system \<Rightarrow> bool"
  where "live_minted sys = (live_indices sys \<subseteq> system_minted_indices sys)"

lemma live_minted_initial:
  assumes "system_initial sys"
  shows "live_minted sys"
proof -
  from assms have shard: "system_shard sys = Map.empty"
    and sip: "entries (system_sip sys) = []"
    and finalize: "system_finalize sys = None" and delete: "system_delete sys = None"
    and restore: "restore_runs (system_restore sys) = Map.empty"
    and store: "system_store (system_common sys) = Map.empty"
    and minted: "system_minted_indices sys = {}"
    and flight: "root_inflight (system_root sys) = {}"
    by (simp_all add: system_initial_def shard_initial_def sip_initial_def initial_sip_state_def
        finalizer_initial_def delete_initial_def restore_initial_def finalize_view_def delete_view_def
        shard_view_def root_initial_def)
  have "live_indices sys = {}"
    using shard sip finalize delete restore store minted flight
    by (auto simp: live_indices_def entry_indices_def shard_record_indices_def finalize_indices_def
        delete_indices_def restore_indices_def register_indices_def safe_data_indices_def
        unresolved_data_indices_def inflight_data_indices_def
        repository_data_at_def data_indices_def index_snapshots_def empty_repository_data_def
        snapshot_shards_def split: if_splits)
  then show ?thesis by (simp add: live_minted_def)
qed

lemma system_step_minted_mono:
  assumes "system_step participants sys sys'"
  shows "system_minted_indices sys \<subseteq> system_minted_indices sys'"
  using system_step_minted[OF assms] by blast

lemma live_minted_step:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_register_safe sys" and "link_expected_safe sys"
    and "link_snapshot_statuses_init sys" and "link_root_data sys" and "live_minted sys"
    and "system_step participants sys sys'"
  shows "live_minted sys'"
proof (unfold live_minted_def, rule subsetI)
  fix index
  assume "index \<in> live_indices sys'"
  from live_indices_step[OF assms(1-7) assms(9) this]
  show "index \<in> system_minted_indices sys'"
  proof
    assume "index \<in> live_indices sys"
    with assms(8) have "index \<in> system_minted_indices sys" by (auto simp: live_minted_def)
    with system_step_minted_mono[OF assms(9)] show ?thesis by blast
  qed simp
qed

subsection \<open>The indices of the blobs the components write\<close>

lemma shards_to_rewrite_index:
  assumes "key \<in> shards_to_rewrite old removed" and "removed \<subseteq> snapshots old"
  shows "fst key \<in> data_indices old"
proof -
  from assms(1) obtain index shard snapshot where key: "key = (index, shard)"
    and member: "snapshot \<in> removed" and shards: "(index, shard) \<in> snapshot_shards old snapshot"
    by (auto simp: shards_to_rewrite_def)
  with assms(2) have "snapshot \<in> index_snapshots old index"
    by (auto simp: index_snapshots_def)
  with key show ?thesis by (auto simp: data_indices_def)
qed

lemma shard_step_new_shard_blob:
  assumes "shard_snapshotter_step records shared event records' shared'"
    and "shard_store shared' blob_name \<noteq> shard_store shared blob_name"
    and "blob_shard blob_name = Some key"
  shows "records key \<noteq> None"
  using assms(1) unfolding shard_snapshotter_step_def
proof (elim disjE conjE exE)
  assume "start_shard_snapshot records shared records' shared'"
  with assms(2) show ?thesis unfolding start_shard_snapshot_def by auto
next
  assume "read_shard_generation_blob records shared records' shared'"
  then obtain repository_store' response index shard previous where
    "(response, repository_store') \<in> read_blob (Shard_generation_blob index shard previous) (shard_store shared)"
    "shared' = shared\<lparr>shard_store := repository_store'\<rparr>"
    unfolding read_shard_generation_blob_def by blast
  with assms(2) show ?thesis by (auto dest: read_blob_store)
next
  assume "write_generation_blob records shared records' shared'"
  then obtain index shard new_generation content response repository_store' history snapshot where
    current: "records (index, shard) = Some (Write_generation snapshot index shard history)"
    and written: "(Write_succeeded, repository_store') \<in> write_blob
                                                             False
                                                             (Shard_generation_blob
                                                                  index
                                                                  shard
                                                                  new_generation)
                                                             content
                                                             (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding write_generation_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3) current
  show ?thesis by (auto split: if_splits)
next
  assume "upload_data_blob records shared records' shared'"
  then obtain index shard uuid response repository_store' snapshot new_generation files outstanding history where
    current: "records (index, shard) = Some (Upload_data
                                                 snapshot
                                                 index
                                                 shard
                                                 new_generation
                                                 files
                                                 outstanding
                                                 history)"
    and written: "(Write_succeeded, repository_store') \<in> write_blob
                                                             False
                                                             (Data_blob index shard uuid)
                                                             Data_content
                                                             (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding upload_data_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3) current
  show ?thesis by (auto split: if_splits)
next
  assume "write_shard_level_snapshot_blob records shared records' shared'"
  then obtain snapshot index shard new files response repository_store' history where
    current: "records (index, shard) = Some (Upload_data snapshot index shard new files {} history)"
    and written: "(Write_succeeded, repository_store') \<in> write_blob
                                                             False
                                                             (Shard_snapshot_blob
                                                                  index
                                                                  shard
                                                                  snapshot)
                                                             (Shard_snapshot_content files)
                                                             (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding write_shard_level_snapshot_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3) current
  show ?thesis by (auto split: if_splits)
next
  fix snapshot index shard new
  assume "report_shard_result snapshot index shard new records shared records' shared'"
  with assms(2) show ?thesis unfolding report_shard_result_def by auto
qed

lemma finalizer_step_new_index_blob:
  assumes "finalizer_guarantee local shared" and "finalizer_step local shared event local' shared'"
    and "finalize_store shared' blob_name \<noteq> finalize_store shared blob_name"
    and "blob_index blob_name = Some index"
  shows "index \<in> finalize_indices local"
  using assms(2) unfolding finalizer_step_def
proof (elim disjE conjE exE)
  assume "finalize_read_existing_data local shared local' shared'"
  with assms(3) show ?thesis
    by (auto simp: finalize_read_existing_data_def dest!: read_blob_store split: if_splits option.splits)
next
  assume write_step: "finalize_write_metadata_blob local shared local' shared'"
  from write_step obtain snapshot results expected existing metas outstanding written response repository_store' where
    position: "local = Some (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 outstanding)"
    and member: "written \<in> outstanding"
    and written: "(Write_succeeded, repository_store') \<in> write_blob
                                                             False
                                                             written
                                                             (metadata_blob_content written)
                                                             (finalize_store shared)"
    and "finalize_store shared' = repository_store'"
    unfolding finalize_write_metadata_blob_def by auto
  from assms(1) position have "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas"
    by (auto simp: finalizer_guarantee_def)
  with member have in_metadata: "written \<in> snapshot_metadata_blobs snapshot metas" by blast
  from write_blob_overwrite[OF written] \<open>finalize_store shared' = repository_store'\<close> assms(3)
  have "blob_name = written" by (auto split: if_splits)
  with in_metadata assms(4) position show ?thesis
    by (auto simp: snapshot_metadata_blobs_def finalize_indices_def)
next
  fix snapshot expected request_results
  assume "finalize_start snapshot expected request_results local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_start_def)
next
  fix new_data expected
  assume "finalize_send_write_index_gen new_data expected local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_send_write_index_gen_def)
next
  fix new_generation
  assume "finalize_receive_published new_generation local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_receive_published_def)
next
  fix cleanup_list
  assume "finalize_emit_cleanup_list cleanup_list local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_emit_cleanup_list_def)
qed

lemma delete_step_new_shard_blob:
  assumes "delete_guarantee local shared" and "delete_step local shared event local' shared'"
    and "delete_store shared' blob_name \<noteq> delete_store shared blob_name"
    and "blob_shard blob_name = Some key"
  shows "fst key \<in> delete_indices local"
  using assms(2) unfolding delete_step_def
proof (elim disjE conjE exE)
  assume "delete_list_root_blobs local shared local' shared'"
  with assms(3) show ?thesis
    by (auto simp: delete_list_root_blobs_def dest!: list_blobs_by_prefix_store)
next
  assume "delete_read_old_data local shared local' shared'"
  with assms(3) show ?thesis
    by (auto simp: delete_read_old_data_def dest!: read_blob_store split: if_splits option.splits)
next
  assume "delete_list_index_containers local shared local' shared'"
  with assms(3) show ?thesis
    by (auto simp: delete_list_index_containers_def dest!: list_blobs_by_prefix_store)
next
  fix shard_key
  assume "delete_list_shard shard_key local shared local' shared'"
  with assms(3) show ?thesis
    by (auto simp: delete_list_shard_def dest!: list_blobs_by_prefix_store)
next
  fix shard_key
  assume step: "delete_read_shard_generation shard_key local shared local' shared'"
  have "delete_store shared' = delete_store shared"
    using step unfolding delete_read_shard_generation_def
    by (elim exE conjE) (auto split: option.splits shard_generation.splits; blast dest: read_blob_store)
  with assms(3) show ?thesis by simp
next
  fix shard_key
  assume "delete_write_shard_generation shard_key local shared local' shared'"
  then obtain run rewrite_map names entries new_uuid response repository_store' where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and rewrite: "rewrite_map shard_key = Some (Shard_read names entries)"
    and written: "(Write_succeeded, repository_store') \<in> write_blob
                                                             False
                                                             (Shard_generation_blob
                                                                  (fst shard_key)
                                                                  (snd shard_key)
                                                                  new_uuid)
                                                             (Shard_generation_content
                                                                (retain_entries
                                                                   (surviving_names
                                                                        (run_old run)
                                                                        (run_targets run)
                                                                        (fst shard_key))
                                                                   entries))
                                                             (delete_store shared)"
    and "delete_store shared' = repository_store'"
    unfolding delete_write_shard_generation_def by auto
  from assms(1) position have ok: "delete_position_ok shared (Rewrite_shards run rewrite_map)"
    by (simp add: delete_guarantee_def)
  then have targets: "run_targets run \<subseteq> snapshots (run_old run)"
    and all: "\<forall>index shard progress. rewrite_map (index, shard) = Some progress
                \<longrightarrow> (index, shard) \<in> shards_to_rewrite (run_old run) (run_targets run)"
    by auto
  from all rewrite have member: "shard_key \<in> shards_to_rewrite (run_old run) (run_targets run)"
    by (cases shard_key) auto
  from shards_to_rewrite_index[OF member targets] have indexed: "fst shard_key \<in> data_indices (run_old run)" .
  from write_blob_overwrite[OF written] \<open>delete_store shared' = repository_store'\<close> assms(3,4)
  have "blob_name = Shard_generation_blob (fst shard_key) (snd shard_key) new_uuid"
    by (auto split: if_splits)
  with assms(4) position indexed show ?thesis by (auto simp: delete_indices_def)
next
  fix targets expected
  assume "delete_start targets expected local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: delete_start_def)
next
  fix new_data expected
  assume "delete_send_write_index_gen new_data expected local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: delete_send_write_index_gen_def)
next
  fix new_generation preserved
  assume "delete_receive_published new_generation preserved local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: delete_receive_published_def)
next
  fix new_generation shard_gens
  assume "delete_report_done new_generation shard_gens local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: delete_report_done_def)
next
  fix blobs containers
  assume "delete_emit_removal_list blobs containers local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: delete_emit_removal_list_def)
qed

subsection \<open>The index of a blob in the store is minted\<close>

lemma system_step_shard_new_blob:
  assumes "system_step participants sys sys'" and "Shard_component \<in> participants"
    and "system_store (system_common sys) blob_name = None"
    and "system_store (system_common sys') blob_name \<noteq> None"
  shows "\<exists>event shard_after shared_after.
           shard_snapshotter_step
               (system_shard sys)
               (shard_view (system_common sys))
               event
               shard_after
               shared_after
           \<and> shard_store shared_after blob_name
               \<noteq> shard_store (shard_view (system_common sys)) blob_name"
  using assms(1,2)
proof (cases rule: system_step.cases)
  case (shard_alone shard_after shared_after)
  with assms(3,4) show ?thesis by (auto simp: shard_inject_def shard_view_def)
next
  case (shard_result result shard_after shared_after sip_after)
  with assms(3,4) show ?thesis by (auto simp: shard_inject_def shard_view_def)
qed auto

lemma delete_fault_step_new_shard_blob:
  assumes "delete_guarantee local shared" and "delete_fault_step local shared event local' shared'"
    and "delete_store shared' blob_name \<noteq> delete_store shared blob_name"
    and "blob_shard blob_name = Some key"
  shows "fst key \<in> delete_indices local"
  using assms(2) unfolding delete_fault_step_def
proof (elim disjE conjE exE)
  assume "delete_step local shared event local' shared'"
  then show ?thesis using delete_step_new_shard_blob[OF assms(1) _ assms(3,4)] by blast
next
  fix shard_key
  assume "delete_write_shard_generation_failed shard_key local shared local' shared'"
  then obtain run rewrite_map names entries new_uuid repository_store' where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and rewrite: "rewrite_map shard_key = Some (Shard_read names entries)"
    and written: "(Write_failed, repository_store') \<in> write_blob
                                                          False
                                                          (Shard_generation_blob
                                                               (fst shard_key)
                                                               (snd shard_key)
                                                               new_uuid)
                                                          (Shard_generation_content
                                                             (retain_entries
                                                                (surviving_names
                                                                     (run_old run)
                                                                     (run_targets run)
                                                                     (fst shard_key))
                                                                entries))
                                                          (delete_store shared)"
    and "delete_store shared' = repository_store'"
    unfolding delete_write_shard_generation_failed_def by auto
  from assms(1) position have ok: "delete_position_ok shared (Rewrite_shards run rewrite_map)"
    by (simp add: delete_guarantee_def)
  then have targets: "run_targets run \<subseteq> snapshots (run_old run)"
    and all: "\<forall>index shard progress. rewrite_map (index, shard) = Some progress
                \<longrightarrow> (index, shard) \<in> shards_to_rewrite (run_old run) (run_targets run)"
    by auto
  from all rewrite have member: "shard_key \<in> shards_to_rewrite (run_old run) (run_targets run)"
    by (cases shard_key) auto
  from shards_to_rewrite_index[OF member targets] have indexed: "fst shard_key \<in> data_indices (run_old run)" .
  from write_blob_frame[OF written] \<open>delete_store shared' = repository_store'\<close> assms(3,4)
  have "blob_name = Shard_generation_blob (fst shard_key) (snd shard_key) new_uuid"
    by (auto split: if_splits)
  with assms(4) position indexed show ?thesis by (auto simp: delete_indices_def)
next
  assume "delete_receive_publish_failed local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: delete_receive_publish_failed_def)
qed

lemma finalizer_fault_step_new_index_blob:
  assumes "finalizer_guarantee local shared" and "finalizer_fault_step
                                                      local
                                                      shared
                                                      event
                                                      local'
                                                      shared'"
    and "finalize_store shared' blob_name \<noteq> finalize_store shared blob_name"
    and "blob_index blob_name = Some index"
  shows "index \<in> finalize_indices local"
  using assms(2) unfolding finalizer_fault_step_def
proof (elim disjE conjE exE)
  assume "finalizer_step local shared event local' shared'"
  then show ?thesis using finalizer_step_new_index_blob[OF assms(1) _ assms(3,4)] by blast
next
  fix snapshot
  assume "finalize_write_metadata_blob_failed local shared local' shared'"
  then obtain snapshot results expected existing metas outstanding written repository_store' where
    position: "local = Some (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 outstanding)"
    and member: "written \<in> outstanding"
    and failed: "(Write_failed, repository_store') \<in> write_blob
                                                         False
                                                         written
                                                         (metadata_blob_content written)
                                                         (finalize_store shared)"
    and shared': "shared' = shared\<lparr>
      finalize_store := repository_store',
      overwrote_blob := (overwrote_blob shared \<or> finalize_store shared written \<noteq> None)
    \<rparr>"
    unfolding finalize_write_metadata_blob_failed_def by blast
  from assms(1) position have "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas"
    by (auto simp: finalizer_guarantee_def)
  with member have in_metadata: "written \<in> snapshot_metadata_blobs snapshot metas" by blast
  from write_blob_store_cases[OF failed] shared' assms(3)
  have "blob_name = written" by (auto simp: write_blob_effect_def split: if_splits)
  with in_metadata assms(4) position show ?thesis
    by (auto simp: snapshot_metadata_blobs_def finalize_indices_def)
next
  assume "finalize_receive_publish_failed local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_receive_publish_failed_def)
qed

lemma system_step_finalize_new_blob:
  assumes "system_step participants sys sys'" and "Finalize_component \<in> participants"
    and "is_metadata_blob blob_name"
    and "system_store (system_common sys) blob_name = None"
    and "system_store (system_common sys') blob_name \<noteq> None"
  shows "\<exists>event finalize_after shared_after.
           finalizer_fault_step
               (system_finalize sys)
               (finalize_view (system_common sys))
               event
               finalize_after
               shared_after
           \<and> finalize_store shared_after blob_name
               \<noteq> finalize_store (finalize_view (system_common sys)) blob_name"
  using assms(1,2)
proof (cases rule: system_step.cases)
  case (finalize_alone finalize_after shared_after)
  with assms(4,5) show ?thesis by (auto simp: finalize_inject_def finalize_view_def finalizer_fault_step_def)
next
  case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
  from root_publish_finalize have step: "root_protocol_step
                                             (system_root sys)
                                             (root_view (system_common sys))
                                             (Some (Root_answered (Published new_generation)))
                                             root_after
                                             shared_after"
    and eq: "sys' = sys\<lparr>
      system_root     := root_after,
      system_finalize := finalize_after,
      system_sip      := sip_after,
      system_common   := root_inject shared_after (system_common sys)
    \<rparr>"
    by blast+
  from root_step_store[OF step] assms(3,4,5) eq
  show ?thesis
    by (cases blob_name) (auto simp: root_inject_def root_view_def finalizer_fault_step_def split: if_splits)
next
  case (finalize_write_failed failed_id finalize_after shared_after sip_after)
  with assms(4,5) show ?thesis by (auto simp: finalize_inject_def finalize_view_def)
qed (use assms(4,5) in auto)

lemma system_step_delete_new_blob:
  assumes "system_step participants sys sys'" and "Delete_component \<in> participants"
    and "blob_shard blob_name \<noteq> None"
    and "system_store (system_common sys) blob_name = None"
    and "system_store (system_common sys') blob_name \<noteq> None"
  shows "\<exists>event delete_after shared_after.
           delete_fault_step
               (system_delete sys)
               (delete_view (system_common sys))
               event
               delete_after
               shared_after
           \<and> delete_store shared_after blob_name
               \<noteq> delete_store (delete_view (system_common sys)) blob_name"
  using assms(1,2)
proof (cases rule: system_step.cases)
  case (delete_alone delete_after shared_after)
  with assms(4,5) show ?thesis by (auto simp: delete_inject_def delete_view_def delete_fault_step_def)
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
  from root_publish_delete have step: "root_protocol_step
                                           (system_root sys)
                                           (root_view (system_common sys))
                                           (Some (Root_answered (Published publish_generation)))
                                           root_after
                                           shared_after"
    and eq: "sys' = sys\<lparr>
      system_root   := root_after,
      system_delete := delete_after,
      system_sip    := publish_sip,
      system_common := root_inject shared_after (system_common sys)
    \<rparr>"
    by blast+
  from root_step_store[OF step] assms(3,4,5) eq
  show ?thesis
    by (cases blob_name) (auto simp: root_inject_def root_view_def split: if_splits)
next
  case (delete_write_failed key delete_after shared_after sip_after)
  have step: "delete_fault_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  (Some (Delete_reported Delete_failed))
                  delete_after
                  shared_after"
    unfolding delete_fault_step_def using delete_write_failed(2) by blast
  from delete_write_failed(4) assms(4,5)
  have "delete_store shared_after blob_name \<noteq> delete_store (delete_view (system_common sys)) blob_name"
    by (auto simp: delete_inject_def delete_view_def)
  with step show ?thesis by blast
qed (use assms(4,5) in auto)

lemma system_step_new_blob_live:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "system_store (system_common sys) blob_name = None"
    and "system_store (system_common sys') blob_name \<noteq> None"
    and "blob_index blob_name = Some index"
  shows "index \<in> live_indices sys"
proof -
    from system_step_store(2)[OF assms(1,2)] assms(3) assms(4)
    have "new_blob_written participants (system_common sys) (system_common sys') blob_name" by blast
    then have "(Shard_component \<in> participants \<and> blob_shard blob_name \<noteq> None)
               \<or> (Finalize_component \<in> participants \<and> is_metadata_blob blob_name)
               \<or> (Root_component \<in> participants
                  \<and> (\<exists>root_generation. blob_name = Index_generation_blob root_generation))
               \<or> (Delete_component \<in> participants \<and> blob_shard blob_name \<noteq> None)"
      by (cases blob_name) (auto simp: new_blob_written_def)
    then show ?thesis
    proof (elim disjE)
      assume shard: "Shard_component \<in> participants \<and> blob_shard blob_name \<noteq> None"
      from shard obtain key where key: "blob_shard blob_name = Some key" by auto
      from key assms(5) have "fst key = index" by (cases blob_name) auto
      from system_step_shard_new_blob[OF assms(2) _ assms(3) assms(4)] shard
      obtain event shard_after shared_after where
        "shard_snapshotter_step
             (system_shard sys)
             (shard_view (system_common sys))
             event
             shard_after
             shared_after"
        and "shard_store shared_after blob_name
               \<noteq> shard_store (shard_view (system_common sys)) blob_name" by blast
      from shard_step_new_shard_blob[OF this key] have "system_shard sys key \<noteq> None" .
      with \<open>fst key = index\<close> have "index \<in> shard_record_indices (system_shard sys)"
        by (cases key) (auto simp: shard_record_indices_def)
      then show ?thesis by (simp add: live_indices_def)
    next
      assume "Finalize_component \<in> participants \<and> is_metadata_blob blob_name"
      then have "Finalize_component \<in> participants" and "is_metadata_blob blob_name" by simp_all
      from system_step_finalize_new_blob[OF assms(2) this assms(3) assms(4)]
      obtain event finalize_after shared_after where
        "finalizer_fault_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             event
             finalize_after
             shared_after"
        and "finalize_store shared_after blob_name
               \<noteq> finalize_store (finalize_view (system_common sys)) blob_name" by blast
      moreover from assms(1) have "finalizer_guarantee
                                     (system_finalize sys)
                                     (finalize_view (system_common sys))"
        by (simp add: system_guarantee_def)
      ultimately have "index \<in> finalize_indices (system_finalize sys)"
        using finalizer_fault_step_new_index_blob assms(5) by blast
      then show ?thesis by (simp add: live_indices_def)
    next
      assume "Root_component \<in> participants
              \<and> (\<exists>root_generation. blob_name = Index_generation_blob root_generation)"
      with assms(5) show ?thesis by auto
    next
      assume delete: "Delete_component \<in> participants \<and> blob_shard blob_name \<noteq> None"
      from delete obtain key where key: "blob_shard blob_name = Some key" by auto
      from key assms(5) have "fst key = index" by (cases blob_name) auto
      from delete have "Delete_component \<in> participants" and "blob_shard blob_name \<noteq> None" by simp_all
      from system_step_delete_new_blob[OF assms(2) this assms(3) assms(4)]
      obtain event delete_after shared_after where
        "delete_fault_step
             (system_delete sys)
             (delete_view (system_common sys))
             event
             delete_after
             shared_after"
        and "delete_store shared_after blob_name
               \<noteq> delete_store (delete_view (system_common sys)) blob_name" by blast
      moreover from assms(1) have "delete_guarantee
                                     (system_delete sys)
                                     (delete_view (system_common sys))"
        by (simp add: system_guarantee_def)
      ultimately have "fst key \<in> delete_indices (system_delete sys)"
        using delete_fault_step_new_shard_blob key by blast
      with \<open>fst key = index\<close> show ?thesis by (simp add: live_indices_def)
    qed
qed

definition link_store_minted :: "system \<Rightarrow> bool"
  where "link_store_minted sys =
    (\<forall>blob_name index. system_store (system_common sys) blob_name \<noteq> None
       \<longrightarrow> blob_index blob_name = Some index \<longrightarrow> index \<in> system_minted_indices sys)"

lemma link_store_minted_initial:
  assumes "system_initial sys"
  shows "link_store_minted sys"
proof -
  from assms have "system_store (system_common sys) = Map.empty"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_store_minted_def)
qed

lemma link_store_minted_step:
  assumes "system_guarantee sys" and "live_minted sys" and "link_store_minted sys"
    and "system_step participants sys sys'"
  shows "link_store_minted sys'"
  unfolding link_store_minted_def
proof (intro allI impI)
  fix blob_name index
  assume present': "system_store (system_common sys') blob_name \<noteq> None"
    and indexed: "blob_index blob_name = Some index"
  note mono = system_step_minted_mono[OF assms(4)]
  show "index \<in> system_minted_indices sys'"
  proof (cases "system_store (system_common sys) blob_name = None")
    case False
    with assms(3) indexed have "index \<in> system_minted_indices sys" by (auto simp: link_store_minted_def)
    with mono show ?thesis by blast
  next
    case True
    from system_step_new_blob_live[OF assms(1,4) True present' indexed]
    have "index \<in> live_indices sys" .
    with assms(2) mono show ?thesis by (auto simp: live_minted_def)
  qed
qed

section \<open>The containers a removal has still to drop\<close>

text \<open>
  The containers that a removal will drop, or is about to be told to: the containers its records have
  left, and those that a delete holds from its commit until it hands them over (the removals of
  the delete at its report and at its emission). Each is outside every live index and was minted, so
  no create can ever name it again (A3 for index ids).
\<close>

definition removal_left :: "removal_local \<Rightarrow> index_id set"
  where "removal_left local = \<Union> (removal_containers_left ` ran (removal_records local))"

definition delete_dropped :: "delete_local \<Rightarrow> index_id set"
  where "delete_dropped position =
    (case position of
       Some (Report_deleted run rewrite_map new_data published removals) \<Rightarrow> snd removals
     | Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> snd removals
     | _ \<Rightarrow> {})"

definition dropping :: "system \<Rightarrow> index_id set"
  where "dropping sys = removal_left (system_removal sys) \<union> delete_dropped (system_delete sys)"

definition dropping_containers :: "system \<Rightarrow> bool"
  where "dropping_containers sys =
    (\<forall>index \<in> dropping sys. index \<notin> live_indices sys \<and> index \<in> system_minted_indices sys)"

text \<open>
  The containers a delete's run listed are the containers of blobs that were in the store, so they
  are minted (@{const link_store_minted}), and stay minted.
\<close>

definition delete_run_containers :: "delete_local \<Rightarrow> index_id set"
  where "delete_run_containers position =
    (case position of
       Some (Rewrite_shards run rewrite_map) \<Rightarrow> run_containers run
     | Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) \<Rightarrow> run_containers run
     | Some (Report_deleted run rewrite_map new_data published removals) \<Rightarrow> run_containers run
     | Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> run_containers run
     | _ \<Rightarrow> {})"

definition link_runs_minted :: "system \<Rightarrow> bool"
  where "link_runs_minted sys = (delete_run_containers (system_delete sys) \<subseteq> system_minted_indices sys)"

lemma link_runs_minted_initial:
  assumes "system_initial sys"
  shows "link_runs_minted sys"
  using assms by (simp add: link_runs_minted_def delete_run_containers_def system_initial_def
      delete_initial_def delete_view_def)

lemma delete_step_dropped:
  assumes "delete_step local shared event local' shared'"
    and "\<forall>result preserved. event \<noteq> Some (Delete_published result preserved)"
  shows "delete_dropped local' \<subseteq> delete_dropped local"
  using assms(1) unfolding delete_step_def
proof (elim disjE conjE exE)
  assume "delete_list_root_blobs local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_root_blobs_def delete_dropped_def)
next
  assume "delete_read_old_data local shared local' shared'"
  then show ?thesis by (auto simp: delete_read_old_data_def delete_dropped_def)
next
  assume "delete_list_index_containers local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_index_containers_def delete_dropped_def)
next
  fix key
  assume "delete_list_shard key local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_shard_def delete_dropped_def)
next
  fix key
  assume "delete_read_shard_generation key local shared local' shared'"
  then show ?thesis by (auto simp: delete_read_shard_generation_def delete_dropped_def)
next
  fix key
  assume "delete_write_shard_generation key local shared local' shared'"
  then show ?thesis by (auto simp: delete_write_shard_generation_def delete_dropped_def)
next
  fix targets expected
  assume "delete_start targets expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_start_def delete_dropped_def)
next
  fix new_data expected
  assume "delete_send_write_index_gen new_data expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_send_write_index_gen_def delete_dropped_def)
next
  fix new_generation preserved
  assume "event = Some (Delete_published (Published new_generation) preserved)"
  with assms(2) show ?thesis by blast
next
  fix new_generation shard_gens
  assume "delete_report_done new_generation shard_gens local shared local' shared'"
  then show ?thesis by (auto simp: delete_report_done_def delete_dropped_def)
next
  fix blobs containers
  assume "delete_emit_removal_list blobs containers local shared local' shared'"
  then show ?thesis by (auto simp: delete_emit_removal_list_def delete_dropped_def)
qed

lemma delete_step_emit_dropped:
  assumes "delete_step
               local
               shared
               (Some (Removal_emitted (Delete_cleanup_list blobs containers)))
               local'
               shared'"
  shows "containers \<subseteq> delete_dropped local"
  using assms unfolding delete_step_def
  by (auto simp: delete_emit_removal_list_def delete_dropped_def)

lemma delete_step_run_containers:
  assumes "delete_step local shared event local' shared'"
  shows "delete_run_containers local'
           \<subseteq> delete_run_containers local
             \<union> {index. \<exists>blob_name. delete_store shared blob_name \<noteq> None
                                   \<and> blob_index blob_name = Some index}"
  using assms unfolding delete_step_def
proof (elim disjE conjE exE)
  assume "delete_list_root_blobs local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_root_blobs_def delete_run_containers_def)
next
  assume "delete_read_old_data local shared local' shared'"
  then show ?thesis by (auto simp: delete_read_old_data_def delete_run_containers_def)
next
  assume "delete_list_index_containers local shared local' shared'"
  then obtain targets expected root_blobs old names repository_store' where
    "(names, repository_store') \<in>
       list_blobs_by_prefix (\<lambda>blob_name unit. blob_index blob_name \<noteq> None) () (delete_store shared)"
    and "local' = Some (Rewrite_shards
                           \<lparr>
                             run_targets    = targets,
                             run_expected   = expected,
                             run_root_blobs = root_blobs,
                             run_old        = old,
                             run_containers = {index. \<exists>blob_name \<in> names. blob_index blob_name = Some index}
                           \<rparr>
                           (initial_rewrites old targets))"
    unfolding delete_list_index_containers_def by blast
  note listed = this(1) and local' = this(2)
  from list_blobs_by_prefix_response[OF listed]
  have "\<forall>blob_name \<in> names. delete_store shared blob_name \<noteq> None" by blast
  with local' show ?thesis by (auto simp: delete_run_containers_def; blast)
next
  fix key
  assume "delete_list_shard key local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_shard_def delete_run_containers_def)
next
  fix key
  assume "delete_read_shard_generation key local shared local' shared'"
  then show ?thesis by (auto simp: delete_read_shard_generation_def delete_run_containers_def)
next
  fix key
  assume "delete_write_shard_generation key local shared local' shared'"
  then show ?thesis by (auto simp: delete_write_shard_generation_def delete_run_containers_def)
next
  fix targets expected
  assume "delete_start targets expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_start_def delete_run_containers_def)
next
  fix new_data expected
  assume "delete_send_write_index_gen new_data expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_send_write_index_gen_def delete_run_containers_def)
next
  fix new_generation preserved
  assume "delete_receive_published new_generation preserved local shared local' shared'"
  then show ?thesis by (auto simp: delete_receive_published_def delete_run_containers_def)
next
  fix new_generation shard_gens
  assume "delete_report_done new_generation shard_gens local shared local' shared'"
  then show ?thesis by (auto simp: delete_report_done_def delete_run_containers_def)
next
  fix blobs containers
  assume "delete_emit_removal_list blobs containers local shared local' shared'"
  then show ?thesis by (auto simp: delete_emit_removal_list_def delete_run_containers_def)
qed

lemma link_runs_minted_step:
  assumes "link_store_minted sys" and "link_runs_minted sys" and "system_step participants sys sys'"
  shows "link_runs_minted sys'"
proof -
  note mono = system_step_minted_mono[OF assms(3)]
  from system_step_deleter[OF assms(3)] show ?thesis
  proof (elim disjE)
    assume "system_delete sys' = system_delete sys"
    with assms(2) mono show ?thesis by (auto simp: link_runs_minted_def)
  next
    assume "\<exists>event shared'. delete_step
                                (system_delete sys)
                                (delete_view (system_common sys))
                                event
                                (system_delete sys')
                                shared'"
    then obtain event shared' where "delete_step
                                         (system_delete sys)
                                         (delete_view (system_common sys))
                                         event
                                         (system_delete sys')
                                         shared'" by blast
    from delete_step_run_containers[OF this] assms(1,2) mono
    show ?thesis
      by (auto simp: link_runs_minted_def link_store_minted_def delete_view_def; blast)
  next
    assume "system_delete sys' = None"
    then show ?thesis using assms(2) by (simp add: link_runs_minted_def delete_run_containers_def)
  qed
qed

subsection \<open>What a step does to the containers a removal has left\<close>

lemma removal_step_left:
  assumes "system_removal.removal_step local shared event local' shared'"
  shows "removal_left local'
           \<subseteq> removal_left local
             \<union> (case event of
                   Some (Delete_list_received (Delete_cleanup_list blobs containers)) \<Rightarrow> containers
                 | _ \<Rightarrow> {})"
  using assms unfolding system_removal.removal_step_def
proof (elim disjE conjE exE)
  fix blobs
  assume "event = Some (Finalize_list_received (Cleanup_list blobs))"
    and "system_removal.removal_create_record blobs {} local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_create_record_def removal_left_def ran_def split: if_splits; blast)
next
  fix blobs containers
  assume "event = Some (Delete_list_received (Delete_cleanup_list blobs containers))"
    and "system_removal.removal_create_record blobs containers local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_create_record_def removal_left_def ran_def split: if_splits; blast)
next
  fix key blob_name
  assume "system_removal.removal_remove_blob key blob_name local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_remove_blob_def removal_left_def ran_def split: if_splits; blast)
next
  fix key container
  assume "system_removal.removal_list_container key container local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_list_container_def removal_left_def ran_def split: if_splits; blast)
next
  fix key blobs containers
  assume "system_removal.removal_abandon key blobs containers local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_abandon_def removal_left_def ran_def split: if_splits; blast)
next
  fix key
  assume "system_removal.removal_finish_record key local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_finish_record_def removal_left_def ran_def split: if_splits; blast)
qed

lemma system_step_removal_left:
  assumes "system_step participants sys sys'"
  shows "removal_left (system_removal sys')
           \<subseteq> removal_left (system_removal sys) \<union> delete_dropped (system_delete sys)"
proof (cases "Removal_component \<in> participants")
  case False
  with system_step_frame_locals[OF assms] show ?thesis by auto
next
  case True
  from assms True show ?thesis
  proof (cases rule: system_step.cases)
    case (removal_alone removal_after shared_after)
    from removal_alone have step: "system_removal.removal_step
                                       (system_removal sys)
                                       (removal_shared_of sys)
                                       None
                                       removal_after
                                       shared_after"
      and after: "system_removal sys' = removal_after" by auto
    from removal_step_left[OF step] after show ?thesis by auto
  next
    case (finalize_list request finalize_after removal_after)
    from finalize_list have step: "system_removal.removal_step
                                       (system_removal sys)
                                       (removal_shared_of sys)
                                       (Some (Finalize_list_received request))
                                       removal_after
                                       (removal_shared_of sys)"
      and after: "system_removal sys' = removal_after" by auto
    obtain blobs where "request = Cleanup_list blobs" by (cases request)
    with removal_step_left[OF step] after show ?thesis by auto
  next
    case (delete_list request delete_after removal_after)
    from delete_list have dstep: "delete_step
                                      (system_delete sys)
                                      (delete_view (system_common sys))
                                      (Some (Removal_emitted request))
                                      delete_after
                                      (delete_view (system_common sys))"
      and step: "system_removal.removal_step
                     (system_removal sys)
                     (removal_shared_of sys)
                     (Some (Delete_list_received request))
                     removal_after
                     (removal_shared_of sys)"
      and after: "system_removal sys' = removal_after" by auto
    obtain blobs containers where request: "request = Delete_cleanup_list blobs containers"
      by (cases request)
    from delete_step_emit_dropped[OF dstep[unfolded request]]
    have "containers \<subseteq> delete_dropped (system_delete sys)" .
    with removal_step_left[OF step[unfolded request]] after request
    show ?thesis by auto
  qed auto
qed

lemma system_step_delete_dropped:
  assumes "system_step participants sys sys'"
  shows "delete_dropped (system_delete sys') \<subseteq> delete_dropped (system_delete sys)
         \<or> (\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
              root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_answered (Published new_generation)))
                  root_after
                  shared_after
              \<and> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              new_data)
              \<and> delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
                    delete_after
                    (delete_view (system_common sys))
              \<and> sip_step
                    (system_sip sys)
                    (Some (Receive_delete_published new_generation (delete_done_shard_generations new_data)))
                    sip_after
              \<and> sys' = sys\<lparr>
                system_root   := root_after,
                system_delete := delete_after,
                system_sip    := sip_after,
                system_common := root_inject shared_after (system_common sys)
              \<rparr>)"
  using assms
proof (cases rule: system_step.cases)
  case (delete_alone delete_after shared_after)
  from delete_alone have step: "delete_step
                                    (system_delete sys)
                                    (delete_view (system_common sys))
                                    None
                                    delete_after
                                    shared_after"
    and after: "system_delete sys' = delete_after" by auto
  from delete_step_dropped[OF step] after show ?thesis by auto
next
  case (delete_request request sip_after delete_after)
  from delete_request have step: "delete_step
                                      (system_delete sys)
                                      (delete_view (system_common sys))
                                      (Some (Delete_requested request))
                                      delete_after
                                      (delete_view (system_common sys))"
    and after: "system_delete sys' = delete_after" by auto
  from delete_step_dropped[OF step] after show ?thesis by auto
next
  case (root_request_delete request delete_after root_after)
  from root_request_delete have step: "delete_step
                                           (system_delete sys)
                                           (delete_view (system_common sys))
                                           (Some (Delete_write_sent request))
                                           delete_after
                                           (delete_view (system_common sys))"
    and after: "system_delete sys' = delete_after" by auto
  from delete_step_dropped[OF step] after show ?thesis by auto
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
  then show ?thesis by blast
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  from delete_report have step: "delete_step
                                     (system_delete sys)
                                     (delete_view (system_common sys))
                                     (Some (Delete_reported (Delete_done reported_generation reported_shards)))
                                     delete_after
                                     (delete_view (system_common sys))"
    and after: "system_delete sys' = delete_after" by auto
  from delete_step_dropped[OF step] after show ?thesis by auto
next
  case (delete_list request delete_after removal_after)
  from delete_list have step: "delete_step
                                   (system_delete sys)
                                   (delete_view (system_common sys))
                                   (Some (Removal_emitted request))
                                   delete_after
                                   (delete_view (system_common sys))"
    and after: "system_delete sys' = delete_after" by auto
  from delete_step_dropped[OF step] after show ?thesis by auto
next
  case (delete_write_failed key delete_after shared_after sip_after)
  from dc_g3_failed_delete_ends[OF delete_write_failed(2)] delete_write_failed(4)
  show ?thesis by (auto simp: delete_dropped_def)
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  from delete_fault_step_publish_failed[OF root_fail_answer_delete(4)] root_fail_answer_delete(6)
  show ?thesis by (auto simp: delete_dropped_def)
qed auto

subsection \<open>The commit of a delete fixes the containers to drop\<close>

lemma finalize_indices_idle:
  assumes "link_finalize_slot sys" and "link_delete_slot sys"
    and "system_delete sys = Some position" and "\<not> delete_position_emitting position"
  shows "finalize_indices (system_finalize sys) = {}"
proof (cases "system_finalize sys")
  case None
  then show ?thesis by (simp add: finalize_indices_def)
next
  case (Some finalize_position)
  show ?thesis
  proof (cases "finalize_position_emitting finalize_position")
    case True
    with Some show ?thesis by (cases finalize_position) (auto simp: finalize_indices_def)
  next
    case False
    from slots_exclusive[OF assms(1,2) Some False assms(3,4)]
    show ?thesis by simp
  qed
qed

lemma shard_record_indices_entries:
  assumes "link_records_active sys"
  shows "shard_record_indices (system_shard sys) \<subseteq> entry_indices (system_sip sys)"
proof
  fix index
  assume "index \<in> shard_record_indices (system_shard sys)"
  then obtain shard shard_record where "system_shard sys (index, shard) = Some shard_record"
    by (auto simp: shard_record_indices_def)
  with assms have "\<exists>entry \<in> set (entries (system_sip sys)). has_active entry (index, shard)"
    unfolding link_records_active_def by blast
  then obtain entry where "entry \<in> set (entries (system_sip sys))"
    and "has_active entry (index, shard)" by blast
  then show "index \<in> entry_indices (system_sip sys)"
    by (auto simp: entry_indices_def has_active_def)
qed

lemma sip_step_publish_entry_indices:
  assumes "sip_step state (Some (Receive_delete_published published news)) state'"
  shows "entry_indices state' = entry_indices state"
  using assms
proof (cases rule: sip_step.cases)
  case publish_delete_snapshots
  then have eq: "entries state' = rebase_entries (safe_generation state) published (entries state)"
    by (simp add: publish_delete_state_def Let_def)
  show ?thesis
  proof (intro set_eqI iffI)
    fix index
    assume "index \<in> entry_indices state'"
    then obtain entry shard where "entry \<in> set (entries state')" "shards entry (index, shard) \<noteq> None"
      by (auto simp: entry_indices_def)
    with eq obtain other where other: "other \<in> set (entries state)" "shards other = shards entry"
      using rebase_entries_held by metis
    from other(2) \<open>shards entry (index, shard) \<noteq> None\<close>
    have "shards other (index, shard) \<noteq> None" by simp
    with other(1) show "index \<in> entry_indices state" unfolding entry_indices_def by blast
  next
    fix index
    assume "index \<in> entry_indices state"
    then obtain other shard where other: "other \<in> set (entries state)" "shards other (index, shard) \<noteq> None"
      by (auto simp: entry_indices_def)
    let ?moved = "if repository_state_id other = safe_generation state
                  then other\<lparr>repository_state_id := published\<rparr> else other"
    have "?moved \<in> set (entries state')" using eq other(1) by (auto simp: rebase_entries_def)
    moreover have "shards ?moved (index, shard) \<noteq> None" using other(2) by simp
    ultimately show "index \<in> entry_indices state'" unfolding entry_indices_def by blast
  qed
qed

lemma dropping_commit:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_records_active sys" and "link_runs_minted sys" and "link_restore_data sys"
    and "system_step participants sys sys'"
    and rstep: "root_protocol_step
                    (system_root sys)
                    (root_view (system_common sys))
                    (Some (Root_answered (Published gen)))
                    root_after
                    shared_after"
    and dstep: "delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    (Some (Delete_published (Published gen) (entry_indices (system_sip sys))))
                    delete_after
                    (delete_view (system_common sys))"
    and sipstep: "sip_step (system_sip sys) (Some (Receive_delete_published gen news)) sip_after"
    and eq: "sys' = sys\<lparr>
      system_root   := root_after,
      system_delete := delete_after,
      system_sip    := sip_after,
      system_common := root_inject shared_after (system_common sys)
    \<rparr>"
  shows "\<forall>index \<in> delete_dropped (system_delete sys').
           index \<notin> live_indices sys' \<and> index \<in> system_minted_indices sys'"
proof -
  from dstep have recv: "delete_receive_published
                             gen
                             (entry_indices (system_sip sys))
                             (system_delete sys)
                             (delete_view (system_common sys))
                             delete_after
                             (delete_view (system_common sys))"
    unfolding delete_step_def by auto
  then obtain run rewrite_map new_data where
    pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                        run
                                        rewrite_map
                                        new_data)"
    and gen_ok: "empty_repo_gen < gen"
    and stored: "delete_store (delete_view (system_common sys)) (Index_generation_blob gen)
                   = Some (Repository_data_blob new_data)"
    and pos': "delete_after = Some (Report_deleted
                                        run
                                        rewrite_map
                                        new_data
                                        gen
                                        (delete_removals
                                             run
                                             rewrite_map
                                             new_data
                                             gen
                                             (entry_indices (system_sip sys))))"
    unfolding delete_receive_published_def by blast
  from eq pos' have after: "system_delete sys' = delete_after" by simp
  have sip': "entry_indices (system_sip sys') = entry_indices (system_sip sys)"
    using eq sip_step_publish_entry_indices[OF sipstep] by simp
  have shard': "system_shard sys' = system_shard sys"
    and finalize': "system_finalize sys' = system_finalize sys"
    and restore': "system_restore sys' = system_restore sys"
    using eq by simp_all
  from root_step_published[OF rstep]
  have generation: "generation (root_metadata shared_after) = gen" .
  from root_step_store[OF rstep] stored
  have store_after: "root_store shared_after (Index_generation_blob gen) = Some (Repository_data_blob new_data)"
    by (auto simp: root_view_def delete_view_def split: if_splits)
  from eq generation store_after gen_ok
  have register': "register_indices sys' = data_indices new_data"
    by (simp add: register_indices_def safe_data_indices_def repository_data_at_def root_inject_def)
  from root_step_published_pending[OF rstep]
  have pending: "pending_generation (root_metadata shared_after) = gen" .
  have unresolved': "unresolved_data_indices (system_store (system_common sys')) (system_metadata (system_common sys')) = {}"
    using eq generation pending by (auto simp: unresolved_data_indices_def root_inject_def)
  have inflight': "inflight_data_indices (system_root sys') (system_metadata (system_common sys')) = {}"
    using eq generation pending by (auto simp: inflight_data_indices_def root_inject_def)
  have idle: "finalize_indices (system_finalize sys) = {}"
    by (rule finalize_indices_idle[OF assms(2,3) pos]) simp
  from assms(6)[unfolded link_restore_data_def, rule_format, OF root_published_not_failing[OF rstep]] pos
  have restore_ok: "restore_indices (system_restore sys) \<subseteq> data_indices new_data" by blast
  note records = shard_record_indices_entries[OF assms(4)]
  show ?thesis
  proof (intro ballI conjI)
    fix index
    assume dropped: "index \<in> delete_dropped (system_delete sys')"
    with after pos' have member: "index \<in> removed_containers new_data (run_containers run)
                                             - entry_indices (system_sip sys)"
      by (simp add: delete_dropped_def delete_removals_def)
    then have listed: "index \<in> run_containers run" and not_data: "index \<notin> data_indices new_data"
      and not_entry: "index \<notin> entry_indices (system_sip sys)"
      by (auto simp: removed_containers_def)
    from assms(5) pos listed have "index \<in> system_minted_indices sys"
      by (auto simp: link_runs_minted_def delete_run_containers_def)
    with system_step_minted_mono[OF assms(7)] show "index \<in> system_minted_indices sys'" by blast
    from not_entry records have not_record: "index \<notin> shard_record_indices (system_shard sys)" by blast
    from restore_ok not_data have not_restore: "index \<notin> restore_indices (system_restore sys)" by blast
    show "index \<notin> live_indices sys'"
      using sip' shard' finalize' restore' after pos' register' idle not_data not_entry not_record
        not_restore
      by (auto simp: live_indices_def delete_indices_def unresolved' inflight')
  qed
qed

lemma dropping_containers_initial:
  assumes "system_initial sys"
  shows "dropping_containers sys"
proof -
  from assms have "removal_records (system_removal sys) = Map.empty" and "system_delete sys = None"
    by (simp_all add: system_initial_def system_removal.removal_initial_def delete_initial_def
        delete_view_def)
  then show ?thesis by (simp add: dropping_containers_def dropping_def removal_left_def delete_dropped_def)
qed

lemma dropping_containers_step:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_register_safe sys" and "link_expected_safe sys"
    and "link_snapshot_statuses_init sys" and "link_root_data sys" and "link_records_active sys"
    and "link_runs_minted sys" and "link_restore_data sys" and "dropping_containers sys"
    and "system_step participants sys sys'"
  shows "dropping_containers sys'"
proof -
  note mono = system_step_minted_mono[OF assms(12)]
  have old: "\<forall>index \<in> dropping sys.
               index \<notin> live_indices sys' \<and> index \<in> system_minted_indices sys'"
  proof (intro ballI conjI)
    fix index
    assume member: "index \<in> dropping sys"
    with assms(11) have not_live: "index \<notin> live_indices sys"
      and minted: "index \<in> system_minted_indices sys" by (auto simp: dropping_containers_def)
    from minted mono show "index \<in> system_minted_indices sys'" by blast
    show "index \<notin> live_indices sys'"
    proof
      assume "index \<in> live_indices sys'"
      from live_indices_step[OF assms(1-7) assms(12) this] not_live minted
      show False by blast
    qed
  qed
  from system_step_removal_left[OF assms(12)]
  have removal: "removal_left (system_removal sys')
                   \<subseteq> removal_left (system_removal sys) \<union> delete_dropped (system_delete sys)" .
  from system_step_delete_dropped[OF assms(12)] show ?thesis
  proof
    assume "delete_dropped (system_delete sys') \<subseteq> delete_dropped (system_delete sys)"
    with removal have "dropping sys' \<subseteq> dropping sys" by (auto simp: dropping_def)
    with old show ?thesis by (auto simp: dropping_containers_def)
  next
    assume "\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
              root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_answered (Published new_generation)))
                  root_after
                  shared_after
              \<and> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              new_data)
              \<and> delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
                    delete_after
                    (delete_view (system_common sys))
              \<and> sip_step
                    (system_sip sys)
                    (Some (Receive_delete_published new_generation (delete_done_shard_generations new_data)))
                    sip_after
              \<and> sys' = sys\<lparr>
                system_root   := root_after,
                system_delete := delete_after,
                system_sip    := sip_after,
                system_common := root_inject shared_after (system_common sys)
              \<rparr>"
    then obtain new_generation root_after shared_after delete_after sip_after publish_run publish_rewrite publish_data where
      rstep: "root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_answered (Published new_generation)))
                  root_after
                  shared_after"
      and dstep: "delete_step
                      (system_delete sys)
                      (delete_view (system_common sys))
                      (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
                      delete_after
                      (delete_view (system_common sys))"
      and pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              publish_run
                                              publish_rewrite
                                              publish_data)"
      and sip: "sip_step
                    (system_sip sys)
                    (Some (Receive_delete_published new_generation (delete_done_shard_generations publish_data)))
                    sip_after"
      and eq: "sys' = sys\<lparr>
        system_root   := root_after,
        system_delete := delete_after,
        system_sip    := sip_after,
        system_common := root_inject shared_after (system_common sys)
      \<rparr>" by blast
    from dropping_commit[OF assms(1,2,3,8,9,10,12) rstep dstep sip eq]
    have commit: "\<forall>index \<in> delete_dropped (system_delete sys').
                    index \<notin> live_indices sys' \<and> index \<in> system_minted_indices sys'" .
    from eq have "removal_left (system_removal sys') = removal_left (system_removal sys)" by simp
    then have "dropping sys' \<subseteq> dropping sys \<union> delete_dropped (system_delete sys')"
      by (auto simp: dropping_def)
    with old commit show ?thesis by (auto simp: dropping_containers_def)
  qed
qed

lemma dropping_containers_live_containers:
  assumes "dropping_containers sys"
  shows "live_containers sys"
  using assms
  by (auto simp: live_containers_def dropping_containers_def dropping_def removal_left_def live_indices_def)

end
