theory System_Minted_Indices
  imports "System_Restore_Rows"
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
  assume "start_shard_clone records shared records' shared'"
  then have "shared' = shared" by (rule start_shard_clone_shared)
  with assms(2) show ?thesis by simp
next
  assume "write_clone_snapshot_blob records shared records' shared'"
  then obtain snapshot index shard files response repository_store' history where
    current: "records (index, shard) = Some (Clone_write_snapshot snapshot index shard history files)"
    and written: "(Write_succeeded, repository_store') \<in> write_blob
                                                             False
                                                             (Shard_snapshot_blob
                                                                  index
                                                                  shard
                                                                  snapshot)
                                                             (Shard_snapshot_content files)
                                                             (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding write_clone_snapshot_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3) current
  show ?thesis by (auto split: if_splits)
next
  assume "write_clone_generation_blob records shared records' shared'"
  then obtain index shard new_generation snapshot history files response repository_store' where
    current: "records (index, shard) = Some (Clone_write_generation
                                                 snapshot
                                                 index
                                                 shard
                                                 history
                                                 files)"
    and written: "(Write_succeeded, repository_store') \<in> write_blob
                                                             False
                                                             (Shard_generation_blob
                                                                  index
                                                                  shard
                                                                  new_generation)
                                                             (Shard_generation_content (with_added_snapshot
                                                                                            history
                                                                                            (snapshot_name_of snapshot)
                                                                                            files))
                                                             (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding write_clone_generation_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3) current
  show ?thesis by (auto split: if_splits)
next
  fix snapshot index shard new
  assume "report_shard_result snapshot index shard new records shared records' shared'"
  with assms(2) show ?thesis unfolding report_shard_result_def by auto
next
  fix snapshot index shard
  assume "fail_shard_snapshot snapshot index shard records shared records' shared'"
  from fail_shard_snapshot_effect[OF this] have none_same: "records (index, shard) = None \<Longrightarrow> shard_store shared' = shard_store shared"
    and store: "shard_store shared' = shard_store shared
                \<or> (\<exists>written content. shard_store shared' = (shard_store shared)(written \<mapsto> content)
                                     \<and> blob_shard written = Some (index, shard))" by blast+
  show ?thesis
  proof (cases "records (index, shard)")
    case None
    with none_same assms(2,3) show ?thesis by simp
  next
    case (Some operation)
    with store assms(2,3) show ?thesis by (auto split: if_splits)
  qed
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
    and failed: "(Write_failed, repository_store') \<in> write_blob_overwriting
                                                         False
                                                         written
                                                         (metadata_blob_content written)
                                                         (finalize_store shared)"
    and shared': "shared' = shared\<lparr>
      finalize_store := repository_store',
      overwrote_blob := (overwrote_blob shared
                         \<or> metadata_overwritten (finalize_store shared) written)
    \<rparr>"
    unfolding finalize_write_metadata_blob_failed_def by blast
  from assms(1) position have "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas"
    by (auto simp: finalizer_guarantee_def)
  with member have in_metadata: "written \<in> snapshot_metadata_blobs snapshot metas" by blast
  from write_blob_overwriting_cases[OF failed] shared' assms(3)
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

end
