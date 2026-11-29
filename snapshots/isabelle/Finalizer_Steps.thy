theory Finalizer_Steps
  imports Finalizer_Rely
begin

section \<open>The finalizer's rules keep the guarantee\<close>

text \<open>
  The local-step obligation of the framework, one lemma per rule. Each lemma assumes the guarantee
  before the step and proves it after.
\<close>

subsection \<open>The data a finalize builds\<close>

text \<open>FN-G4: adding a snapshot that is already in the data returns the data unchanged.\<close>

lemma fn_g4_add_snapshot_idempotent:
  "snapshot \<in> snapshots repository_data
    \<Longrightarrow> finalize_add_snapshot snapshot results metas repository_data = repository_data"
  by (simp add: finalize_add_snapshot_def)

lemma finalize_add_snapshot_member:
  "snapshot \<in> snapshots (finalize_add_snapshot snapshot results metas repository_data)"
  by (simp add: finalize_add_snapshot_def add_snapshot_def)

text \<open>
  The new data keeps every snapshot of the old, with the same shards and references. If the
  snapshot is already in the data, the data is unchanged. Otherwise the id is new and
  @{const add_snapshot} keeps the others.
\<close>

lemma finalize_add_snapshot_keeps_snapshots:
  "keeps_snapshots repository_data (finalize_add_snapshot snapshot results metas repository_data)"
proof (cases "snapshot \<in> snapshots repository_data")
  case True
  then show ?thesis by (simp add: finalize_add_snapshot_def keeps_snapshots_def)
next
  case False
  then show ?thesis
    using add_snapshot_keeps_snapshots by (simp add: finalize_add_snapshot_def)
qed

text \<open>
  The references of the new data are present, given the old data's, the snapshot's own metadata
  blobs and complete shard results.
\<close>

lemma finalize_add_snapshot_references_present:
  assumes "references_present repository_store repository_data"
    and "snapshot_metadata_blobs snapshot metas \<subseteq> present_blobs repository_store"
    and "finalize_results_ok repository_store snapshot results"
  shows "references_present repository_store
           (finalize_add_snapshot snapshot results metas repository_data)"
proof (cases "snapshot \<in> snapshots repository_data")
  case True
  with assms(1) show ?thesis by (simp add: finalize_add_snapshot_def)
next
  case False
  have "reachable_blobs repository_store (add_snapshot snapshot results metas repository_data)
          \<subseteq> present_blobs repository_store"
  proof (rule reachable_blobs_add_snapshot)
    from assms(1) show "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
      by (simp add: references_present_def)
    from assms(2) show "snapshot_metadata_blobs snapshot metas \<subseteq> present_blobs repository_store" .
    fix index shard generation
    assume "results (index, shard) = Some generation"
    with assms(3) show
      "shard_snapshot_blob_ok repository_store index shard snapshot
       \<and> (\<forall>uuid. generation = Shard_generation uuid
            \<longrightarrow> shard_generation_blob_ok repository_store index shard uuid)"
      by (auto simp: finalize_results_ok_def)
  qed
  with False show ?thesis by (simp add: finalize_add_snapshot_def references_present_def)
qed

subsection \<open>Helper lemmas\<close>

text \<open>A step that changes the position only, on shared state that is unchanged, keeps the guarantee.\<close>

lemma finalizer_guarantee_with_position:
  assumes "finalizer_guarantee local shared"
    and "shared' = shared"
    and "\<And>position. local' = Some position \<Longrightarrow> finalize_position_ok shared position"
  shows "finalizer_guarantee local' shared'"
  using assms by (auto simp: finalizer_guarantee_def)

lemma finalizer_guarantee_position:
  "finalizer_guarantee local shared \<Longrightarrow> local = Some position \<Longrightarrow> finalize_position_ok shared position"
  by (auto simp: finalizer_guarantee_def)

subsection \<open>The rules\<close>

lemma finalize_start_guarantee:
  assumes "finalizer_guarantee local shared"
    and "finalize_start snapshot expected request_results local shared local' shared'"
  shows "finalizer_guarantee local' shared'"
proof (rule finalizer_guarantee_with_position[OF assms(1)])
  from assms(2) show "shared' = shared" by (auto simp: finalize_start_def)
  fix position
  assume "local' = Some position"
  with assms(2) show "finalize_position_ok shared position"
    by (auto simp: finalize_start_def)
qed

lemma finalize_read_existing_data_guarantee:
  assumes "finalizer_guarantee local shared"
    and "finalize_read_existing_data local shared local' shared'"
  shows "finalizer_guarantee local' shared'"
proof -
  from assms(2) obtain snapshot results expected existing metas repository_store' where
    position: "local = Some (Read_existing_data snapshot results expected)"
    and read: "if expected = empty_repo_gen
               then existing = empty_repository_data \<and> repository_store' = finalize_store shared
               else (Blob_content (Repository_data_blob existing), repository_store') \<in>
                      read_blob (Index_generation_blob expected) (finalize_store shared)"
    and fresh: "\<forall>index uuid. (index, uuid) \<in> fresh_index_metadata existing metas
                  \<longrightarrow> uuid \<notin> chosen_uuids shared"
    and local': "local' = Some (Write_snapshot_metadata
                                    snapshot
                                    results
                                    expected
                                    existing
                                    metas
                                    (new_metadata_blobs snapshot existing metas))"
    and shared': "shared' = shared\<lparr>
      finalize_store := repository_store',
      chosen_uuids   := chosen_uuids shared
                               \<union> {uuid. \<exists>index. (index, uuid) \<in> fresh_index_metadata existing metas}
    \<rparr>"
    by (auto simp: finalize_read_existing_data_def)
  from read read_blob_store have store: "repository_store' = finalize_store shared"
    by (auto split: if_splits)
  from finalizer_guarantee_position[OF assms(1) position]
  obtain
    intact: "intact (finalize_store shared) expected"
    and ok: "finalize_results_ok (finalize_store shared) snapshot results"
    and info: "finalize_store shared (Snapshot_info_blob snapshot) = None"
    and global: "finalize_store shared (Global_metadata_blob snapshot) = None"
    by (auto simp only: finalize_position_ok.simps)
  have data: "repository_data_at (finalize_store shared) expected = Some existing"
  proof (cases "expected = empty_repo_gen")
    case True
    with read show ?thesis by (simp add: repository_data_at_def)
  next
    case False
    with read have "(Blob_content (Repository_data_blob existing), repository_store') \<in>
        read_blob (Index_generation_blob expected) (finalize_store shared)" by simp
    then have "finalize_store shared (Index_generation_blob expected)
               = Some (Repository_data_blob existing)"
      by (simp add: read_blob_def split: option.splits)
    with False show ?thesis by (simp add: repository_data_at_def)
  qed
  from intact data have refs: "references_present (finalize_store shared) existing"
    by (auto simp: intact_def references_present_def)
  from assms(1) have overwritten: "\<not> overwrote_blob shared"
    and used: "finalize_uuid_blobs_used shared"
    by (simp_all add: finalizer_guarantee_def)
  have outstanding_absent: "\<forall>blob_name \<in> new_metadata_blobs snapshot existing metas.
      finalize_store shared blob_name = None
      \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid
            \<longrightarrow> uuid \<in> chosen_uuids shared
                  \<union> {uuid. \<exists>index. (index, uuid) \<in> fresh_index_metadata existing metas})"
  proof
    fix blob_name
    assume "blob_name \<in> new_metadata_blobs snapshot existing metas"
    then consider "blob_name = Snapshot_info_blob snapshot" | "blob_name = Global_metadata_blob snapshot"
      | index uuid where "blob_name = Index_metadata_blob index uuid"
        "(index, uuid) \<in> fresh_index_metadata existing metas"
      by (auto simp: new_metadata_blobs_def)
    then show "finalize_store shared blob_name = None
               \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid
                     \<longrightarrow> uuid \<in> chosen_uuids shared
                           \<union> {uuid. \<exists>index. (index, uuid) \<in> fresh_index_metadata existing metas})"
    proof cases
      case 1 with info show ?thesis by simp
    next
      case 2 with global show ?thesis by simp
    next
      case (3 index uuid)
      with fresh have "uuid \<notin> chosen_uuids shared" by blast
      with used 3 have "finalize_store shared (Index_metadata_blob index uuid) = None"
        by (auto simp: finalize_uuid_blobs_used_def)
      with 3 show ?thesis by auto
    qed
  qed
  have confined: "new_metadata_blobs snapshot existing metas \<subseteq> snapshot_metadata_blobs snapshot metas"
    by (auto simp: new_metadata_blobs_def snapshot_metadata_blobs_def fresh_index_metadata_def)
  have others: "snapshot_metadata_blobs snapshot metas - new_metadata_blobs snapshot existing metas
                  \<subseteq> present_blobs (finalize_store shared)"
  proof
    fix blob_name
    assume "blob_name \<in> snapshot_metadata_blobs snapshot metas
                          - new_metadata_blobs snapshot existing metas"
    then obtain index uuid where name: "blob_name = Index_metadata_blob index uuid"
      and meta: "metas index = Some uuid"
      and reused: "reuses_index_metadata existing index uuid"
      by (auto simp: snapshot_metadata_blobs_def new_metadata_blobs_def fresh_index_metadata_def)
    from reused obtain other where
      "other \<in> snapshots existing"
      "index_meta_data_generations existing other index = Some uuid"
      by (auto simp: reuses_index_metadata_def)
    then have "blob_name \<in> referenced_blobs existing"
      using name by (auto simp: referenced_blobs_def snapshot_references_def)
    with refs show "blob_name \<in> present_blobs (finalize_store shared)"
      using referenced_blobs_reachable
      by (auto simp: references_present_def)
  qed
  have position: "finalize_position_ok shared' (Write_snapshot_metadata
                                                    snapshot
                                                    results
                                                    expected
                                                    existing
                                                    metas
                                                    (new_metadata_blobs snapshot existing metas))"
    using data refs ok confined outstanding_absent others shared' store by simp
  have "finalize_uuid_blobs_used shared'"
    using used shared' store by (auto simp: finalize_uuid_blobs_used_def)
  with position overwritten show ?thesis
    using local' shared' by (simp add: finalizer_guarantee_def)
qed

lemma finalize_write_metadata_blob_guarantee:
  assumes "finalizer_guarantee local shared"
    and "finalize_write_metadata_blob local shared local' shared'"
  shows "finalizer_guarantee local' shared'"
proof -
  from assms(2) obtain snapshot results expected existing metas outstanding blob_name response
      repository_store' where
    position: "local = Some (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 outstanding)"
    and member: "blob_name \<in> outstanding"
    and written: "(response, repository_store') \<in>
        write_blob False blob_name (metadata_blob_content blob_name) (finalize_store shared)"
    and local': "local' = Some (Write_snapshot_metadata
                                    snapshot
                                    results
                                    expected
                                    existing
                                    metas
                                    (outstanding - {blob_name}))"
    and shared': "shared' = shared\<lparr>
      finalize_store := repository_store',
      overwrote_blob := (overwrote_blob shared \<or> finalize_store shared blob_name \<noteq> None)
    \<rparr>"
    by (auto simp: finalize_write_metadata_blob_def)
  from write_blob_overwrite[OF written]
  have store: "repository_store' = (finalize_store shared)(blob_name \<mapsto> metadata_blob_content blob_name)"
    by simp
  from finalizer_guarantee_position[OF assms(1) position]
  obtain
    data: "repository_data_at (finalize_store shared) expected = Some existing"
    and refs: "references_present (finalize_store shared) existing"
    and ok: "finalize_results_ok (finalize_store shared) snapshot results"
    and confined: "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas"
    and absent: "\<forall>blob_name \<in> outstanding. finalize_store shared blob_name = None
                                           \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared)"
    and others: "snapshot_metadata_blobs snapshot metas - outstanding
                   \<subseteq> present_blobs (finalize_store shared)"
    by (auto simp only: finalize_position_ok.simps)
  from absent member have blob_absent: "finalize_store shared blob_name = None"
    and blob_used: "\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared"
    by blast+
  have extends: "store_extends (finalize_store shared) repository_store'"
    using store blob_absent store_extends_write by simp
  have written_blob: "repository_store' blob_name \<noteq> None" using store by simp
  have data': "repository_data_at repository_store' expected = Some existing"
    using repository_data_at_extends[OF extends data] .
  have refs': "references_present repository_store' existing"
    using reachable_blobs_present_extends[OF extends] refs
    by (simp add: references_present_def)
  have ok': "finalize_results_ok repository_store' snapshot results"
    using ok shard_snapshot_blob_ok_extends[OF extends] shard_generation_blob_ok_extends[OF extends]
    unfolding finalize_results_ok_def by blast
  have absent': "\<forall>other \<in> outstanding - {blob_name}. repository_store' other = None
                                                     \<and> (\<forall>uuid. blob_uuid other = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared)"
    using absent store by auto
  have others': "snapshot_metadata_blobs snapshot metas - (outstanding - {blob_name})
                   \<subseteq> present_blobs repository_store'"
    using others store_extends_present[OF extends] member confined written_blob
    by (auto simp: present_blobs_def)
  have position': "finalize_position_ok shared' (Write_snapshot_metadata
                                                     snapshot
                                                     results
                                                     expected
                                                     existing
                                                     metas
                                                     (outstanding - {blob_name}))"
    using data' refs' ok' confined absent' others' shared' by auto
  from assms(1) have overwritten: "\<not> overwrote_blob shared"
    and used: "finalize_uuid_blobs_used shared"
    by (simp_all add: finalizer_guarantee_def)
  have "\<not> overwrote_blob shared'"
    using overwritten blob_absent shared' by simp
  moreover have "finalize_uuid_blobs_used shared'"
    using used blob_used shared' store by (auto simp: finalize_uuid_blobs_used_def split: if_splits)
  ultimately show ?thesis using position' local' by (simp add: finalizer_guarantee_def)
qed

lemma finalize_send_write_index_gen_guarantee:
  assumes "finalizer_guarantee local shared"
    and "finalize_send_write_index_gen new_data expected local shared local' shared'"
  shows "finalizer_guarantee local' shared'"
proof (rule finalizer_guarantee_with_position[OF assms(1)])
  from assms(2) show "shared' = shared" by (auto simp: finalize_send_write_index_gen_def)
  fix position
  assume position': "local' = Some position"
  from assms(2) obtain snapshot results existing metas where
    position: "local = Some (Write_snapshot_metadata snapshot results expected existing metas {})"
    and new_data: "new_data = finalize_add_snapshot snapshot results metas existing"
    and local': "local' = Some (Await_publication snapshot expected existing new_data)"
    by (auto simp: finalize_send_write_index_gen_def)
  from finalizer_guarantee_position[OF assms(1) position]
  obtain
    refs: "references_present (finalize_store shared) existing"
    and ok: "finalize_results_ok (finalize_store shared) snapshot results"
    and others: "snapshot_metadata_blobs snapshot metas \<subseteq> present_blobs (finalize_store shared)"
    by (auto simp only: finalize_position_ok.simps)
  from position' local' have position_def: "position
                                            = Await_publication snapshot expected existing new_data"
    by simp
  from assms(1) have uuids: "finalize_uuid_blobs_used shared" by (simp add: finalizer_guarantee_def)
  have used: "shard_generations_used shared existing"
    unfolding shard_generations_used_def
  proof (intro allI impI)
    fix index shard uuid
    assume "shard_generations existing index shard = Some (Shard_generation uuid)"
    then have "Shard_generation_blob index shard uuid \<in> referenced_blobs existing"
      by (auto simp: referenced_blobs_def shard_generation_blobs_def)
    from referenced_blob_uuid_used[OF refs _ this] uuids
    show "uuid \<in> chosen_uuids shared"
      by (auto simp: finalize_uuid_blobs_used_def)
  qed
  show "finalize_position_ok shared position"
    using used finalize_add_snapshot_references_present[OF refs others ok]
      finalize_add_snapshot_member[of snapshot results metas existing]
      finalize_add_snapshot_keeps_snapshots[of existing snapshot results metas] new_data
    by (simp add: position_def)
qed

lemma finalize_receive_published_guarantee:
  assumes "finalizer_guarantee local shared"
    and "finalize_receive_published new_generation local shared local' shared'"
  shows "finalizer_guarantee local' shared'"
proof (rule finalizer_guarantee_with_position[OF assms(1)])
  from assms(2) show "shared' = shared" by (auto simp: finalize_receive_published_def)
  fix position
  assume position': "local' = Some position"
  from assms(2) obtain snapshot expected existing new_data where
    position0: "local = Some (Await_publication snapshot expected existing new_data)"
    and above: "empty_repo_gen < new_generation"
    and blob: "finalize_store shared (Index_generation_blob new_generation)
                 = Some (Repository_data_blob new_data)"
    and local': "local' = Some (Report_finalized
                                    snapshot
                                    expected
                                    existing
                                    new_data
                                    new_generation
                                    (cleanup_old_metadata_blobs
                                         expected
                                         new_generation
                                         existing
                                         new_data))"
    by (auto simp: finalize_receive_published_def)
  from finalizer_guarantee_position[OF assms(1) position0]
  have "references_present (finalize_store shared) new_data"
    "snapshot \<in> snapshots new_data" "keeps_snapshots existing new_data"
    "shard_generations_used shared existing"
    by (simp_all only: finalize_position_ok.simps)
  with above blob position' local' show "finalize_position_ok shared position" by (auto simp: finalize_position_ok.simps)
qed

lemma finalize_report_done_guarantee:
  assumes "finalizer_guarantee local shared"
    and "finalize_report_done snapshot new_generation local shared local' shared'"
  shows "finalizer_guarantee local' shared'"
proof (rule finalizer_guarantee_with_position[OF assms(1)])
  from assms(2) show "shared' = shared" by (auto simp: finalize_report_done_def)
  fix position
  assume position': "local' = Some position"
  from assms(2) obtain expected existing new_data cleanup_list where
    position0: "local = Some (Report_finalized
                                  snapshot
                                  expected
                                  existing
                                  new_data
                                  new_generation
                                  cleanup_list)"
    and local': "local' = Some (Emit_cleanup_list
                                    snapshot
                                    expected
                                    existing
                                    new_data
                                    new_generation
                                    cleanup_list)"
    by (auto simp: finalize_report_done_def)
  from finalizer_guarantee_position[OF assms(1) position0]
  have "shard_generations_used shared existing
        \<and> snapshot \<in> snapshots new_data
        \<and> keeps_snapshots existing new_data
        \<and> cleanup_list = cleanup_old_metadata_blobs expected new_generation existing new_data"
    by (simp only: finalize_position_ok.simps)
  with position' local' show "finalize_position_ok shared position" by (auto simp: finalize_position_ok.simps)
qed

lemma finalize_emit_cleanup_list_guarantee:
  assumes "finalizer_guarantee local shared"
    and "finalize_emit_cleanup_list cleanup_list local shared local' shared'"
  shows "finalizer_guarantee local' shared'"
proof (rule finalizer_guarantee_with_position[OF assms(1)])
  from assms(2) show "shared' = shared" by (auto simp: finalize_emit_cleanup_list_def)
  fix position
  from assms(2) show "local' = Some position \<Longrightarrow> finalize_position_ok shared position"
    by (simp add: finalize_emit_cleanup_list_def)
qed

text \<open>Every step of the finalizer keeps the guarantee.\<close>

lemma finalizer_step_guarantee:
  assumes "finalizer_guarantee local shared" and "finalizer_step local shared event local' shared'"
  shows "finalizer_guarantee local' shared'"
  using assms(2) unfolding finalizer_step_def
proof (elim disjE conjE exE)
  assume "finalize_read_existing_data local shared local' shared'"
  from finalize_read_existing_data_guarantee[OF assms(1) this]
  show ?thesis .
next
  assume "finalize_write_metadata_blob local shared local' shared'"
  from finalize_write_metadata_blob_guarantee[OF assms(1) this]
  show ?thesis .
next
  fix snapshot expected request_results
  assume "finalize_start snapshot expected request_results local shared local' shared'"
  from finalize_start_guarantee[OF assms(1) this] show ?thesis .
next
  fix new_data expected
  assume "finalize_send_write_index_gen new_data expected local shared local' shared'"
  from finalize_send_write_index_gen_guarantee[OF assms(1) this]
  show ?thesis .
next
  fix new_generation
  assume "finalize_receive_published new_generation local shared local' shared'"
  from finalize_receive_published_guarantee[OF assms(1) this]
  show ?thesis .
next
  fix snapshot new_generation
  assume "finalize_report_done snapshot new_generation local shared local' shared'"
  from finalize_report_done_guarantee[OF assms(1) this]
  show ?thesis .
next
  fix cleanup_list
  assume "finalize_emit_cleanup_list cleanup_list local shared local' shared'"
  from finalize_emit_cleanup_list_guarantee[OF assms(1) this]
  show ?thesis .
qed

end
