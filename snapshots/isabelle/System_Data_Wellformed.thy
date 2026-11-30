theory System_Data_Wellformed
  imports System_Settled_Links
begin

section \<open>Every repository data names shard generations only for the indices that have a snapshot_id\<close>

text \<open>
  A shard root_generation of repository data is set only for an index that some snapshot_id of the data
  has (the finalize sets it for the shards of the snapshot_id it adds; the delete drops the generations
  of an index with no remaining snapshot_id). Hence every blob that the data reaches lies in the
  container of an index of the data. This is the content of the protected set's confinement to the
  live indices (lemma P), and it is a property of every root blob in the store: the root protocol
  writes the data a finalize or a delete built.
\<close>

definition data_wellformed :: "repository_data \<Rightarrow> bool"
  where "data_wellformed repository_data =
    (\<forall>index shard. shard_generations repository_data index shard \<noteq> None
       \<longrightarrow> index \<in> data_indices repository_data)"

lemma data_wellformedD:
  "\<lbrakk> data_wellformed repository_data; shard_generations repository_data index shard \<noteq> None \<rbrakk>
   \<Longrightarrow> index \<in> data_indices repository_data"
  unfolding data_wellformed_def by blast

lemma data_wellformed_empty: "data_wellformed empty_repository_data"
  by (simp add: data_wellformed_def empty_repository_data_def)

lemma data_wellformed_remove_snapshots: "data_wellformed (remove_snapshots removed updates old)"
  unfolding data_wellformed_def
proof (intro allI impI)
  fix index shard
  assume "shard_generations (remove_snapshots removed updates old) index shard \<noteq> None"
  then have "index_snapshots old index - removed \<noteq> {}"
    by (auto simp: remove_snapshots_def split: if_splits)
  then show "index \<in> data_indices (remove_snapshots removed updates old)"
    by (simp add: remove_snapshots_data_indices)
qed

lemma data_wellformed_add_snapshot:
  assumes "data_wellformed old" and "snapshot_id \<notin> snapshots old"
  shows "data_wellformed (add_snapshot snapshot_id generations metas old)"
  unfolding data_wellformed_def
proof (intro allI impI)
  fix index shard
  assume present: "shard_generations (add_snapshot snapshot_id generations metas old) index shard \<noteq> None"
  show "index \<in> data_indices (add_snapshot snapshot_id generations metas old)"
  proof (cases "generations (index, shard)")
    case (Some root_generation)
    have "snapshot_id \<in> index_snapshots (add_snapshot snapshot_id generations metas old) index"
      using Some by (auto simp: index_snapshots_def add_snapshot_def)
    then show ?thesis by (auto simp: data_indices_def)
  next
    case None
    with present have "shard_generations old index shard \<noteq> None"
      by (simp add: add_snapshot_def)
    with assms(1) have "index \<in> data_indices old" unfolding data_wellformed_def by blast
    then obtain other where other: "other \<in> index_snapshots old index"
      by (auto simp: data_indices_def)
    with assms(2) have different: "other \<noteq> snapshot_id" by (auto simp: index_snapshots_def)
    from other have "other \<in> index_snapshots (add_snapshot snapshot_id generations metas old) index"
      using different by (auto simp: index_snapshots_def add_snapshot_def)
    then show ?thesis by (auto simp: data_indices_def)
  qed
qed

lemma data_wellformed_finalize_add_snapshot:
  assumes "data_wellformed old"
  shows "data_wellformed (finalize_add_snapshot snapshot_id results metas old)"
  using assms data_wellformed_add_snapshot[OF assms] by (simp add: finalize_add_snapshot_def)

subsection \<open>The blobs the data reaches are in the containers of its indices\<close>

lemma blob_children_index:
  assumes "child \<in> blob_children repository_store root"
  shows "blob_index child = blob_index root"
  using assms
  by (cases root)
    (auto simp: blob_children_def stored_data_blobs_def split: option.splits blob_content.splits)

lemma blob_closure_index:
  assumes "\<forall>root \<in> roots. \<forall>index. blob_index root = Some index \<longrightarrow> index \<in> indices"
    and "blob_name \<in> blob_closure repository_store roots" and "blob_index blob_name = Some index"
  shows "index \<in> indices"
proof -
  from assms(2) have "blob_name \<in> roots
                      \<or> (\<exists>root \<in> roots. blob_name \<in> blob_children repository_store root)"
    by (auto simp: blob_closure_def)
  then show ?thesis
  proof
    assume "blob_name \<in> roots"
    with assms(1,3) show ?thesis by blast
  next
    assume "\<exists>root \<in> roots. blob_name \<in> blob_children repository_store root"
    then obtain root where root: "root \<in> roots" and child: "blob_name \<in> blob_children repository_store root"
      by blast
    from blob_children_index[OF child] assms(3) have "blob_index root = Some index" by simp
    with assms(1) root show ?thesis by blast
  qed
qed

lemma referenced_blobs_index:
  assumes "data_wellformed repository_data" and "blob_name \<in> referenced_blobs repository_data"
    and "blob_index blob_name = Some index"
  shows "index \<in> data_indices repository_data"
proof -
  from assms(2) have "(\<exists>snapshot_id \<in> snapshots repository_data.
                          blob_name \<in> snapshot_references repository_data snapshot_id)
                      \<or> blob_name \<in> shard_generation_blobs repository_data"
    by (auto simp: referenced_blobs_def)
  then show ?thesis
  proof
    assume "\<exists>snapshot_id \<in> snapshots repository_data.
               blob_name \<in> snapshot_references repository_data snapshot_id"
    then obtain snapshot_id where member: "snapshot_id \<in> snapshots repository_data"
      and refs: "blob_name \<in> snapshot_references repository_data snapshot_id" by blast
    from refs assms(3) member
    have "snapshot_id \<in> index_snapshots repository_data index"
      by (auto simp: snapshot_references_def index_snapshots_def)
    then show ?thesis by (auto simp: data_indices_def)
  next
    assume "blob_name \<in> shard_generation_blobs repository_data"
    with assms(3) obtain shard uuid
      where "shard_generations repository_data index shard = Some (Shard_generation uuid)"
      by (auto simp: shard_generation_blobs_def)
    from data_wellformedD[OF assms(1), of index shard] this
    show ?thesis by simp
  qed
qed

lemma reachable_blobs_index:
  assumes "data_wellformed repository_data" and "blob_name \<in> reachable_blobs repository_store repository_data"
    and "blob_index blob_name = Some index"
  shows "index \<in> data_indices repository_data"
  unfolding reachable_blobs_def
proof (rule blob_closure_index[where roots = "referenced_blobs repository_data"])
  show "\<forall>root \<in> referenced_blobs repository_data. \<forall>index. blob_index root = Some index
          \<longrightarrow> index \<in> data_indices repository_data"
    using referenced_blobs_index[OF assms(1)] by blast
  show "blob_name \<in> blob_closure repository_store (referenced_blobs repository_data)"
    using assms(2) by (simp add: reachable_blobs_def)
  show "blob_index blob_name = Some index" by (rule assms(3))
qed

subsection \<open>The positions that hold data\<close>

definition finalize_data_wellformed :: "finalize_local \<Rightarrow> bool"
  where "finalize_data_wellformed local =
    (case local of
       None \<Rightarrow> True
     | Some (Read_existing_data snapshot_id results expected) \<Rightarrow> True
     | Some (Write_snapshot_metadata snapshot_id results expected existing metas outstanding) \<Rightarrow>
         data_wellformed existing
     | Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data) \<Rightarrow>
         data_wellformed new_data

     | Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list) \<Rightarrow>
         data_wellformed new_data)"

definition delete_data_wellformed :: "delete_local \<Rightarrow> bool"
  where "delete_data_wellformed local =
    (case local of
       None \<Rightarrow> True
     | Some (List_root_blobs targets expected) \<Rightarrow> True
     | Some (Read_old_data targets expected root_blobs) \<Rightarrow> True
     | Some (List_index_containers targets expected root_blobs old) \<Rightarrow> True
     | Some (Rewrite_shards run rewrite_map) \<Rightarrow>
         (\<forall>key. rewrite_map key \<noteq> None \<longrightarrow> fst key \<in> data_indices (run_old run))
     | Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) \<Rightarrow> data_wellformed new_data
     | Some (Report_deleted run rewrite_map new_data published removals) \<Rightarrow> data_wellformed new_data
     | Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> data_wellformed new_data)"

lemma finalizer_step_read_existing:
  assumes "finalizer_step local shared event local' shared'"
    and "local = Some (Read_existing_data snapshot_id results expected)"
  shows "\<exists>existing metas outstanding.
           local' = Some (Write_snapshot_metadata
                              snapshot_id
                              results
                              expected
                              existing
                              metas
                              outstanding)
           \<and> (if expected = empty_repo_gen then existing = empty_repository_data
              else finalize_store shared (Index_generation_blob expected)
                     = Some (Repository_data_blob existing))"
  using assms
  unfolding finalizer_step_def finalize_read_existing_data_def finalize_write_metadata_blob_def
    finalize_start_def finalize_send_write_index_gen_def finalize_receive_published_def
    finalize_emit_cleanup_list_def
  by (elim disjE exE conjE) (auto simp: read_blob_def split: option.splits blob_content.splits)

lemma finalizer_step_data_wellformed:
  assumes "finalizer_step local shared event local' shared'"
    and "finalize_data_wellformed local"
    and "\<forall>root_generation data. repository_data_at (finalize_store shared) root_generation = Some data
           \<longrightarrow> data_wellformed data"
  shows "finalize_data_wellformed local'"
  using finalizer_step_shape[OF assms(1)]
proof (elim disjE exE conjE)
  fix snapshot_id expected results
  assume "local' = Some (Read_existing_data snapshot_id results expected)"
  then show ?thesis by (simp add: finalize_data_wellformed_def)
next
  fix snapshot_id results expected existing metas outstanding
  assume local: "local = Some (Read_existing_data snapshot_id results expected)"
    and local': "local' = Some (Write_snapshot_metadata
                                    snapshot_id
                                    results
                                    expected
                                    existing
                                    metas
                                    outstanding)"
  from finalizer_step_read_existing[OF assms(1) local] local'
  obtain existing' metas' outstanding' where
    "Some (Write_snapshot_metadata snapshot_id results expected existing metas outstanding)
       = Some (Write_snapshot_metadata snapshot_id results expected existing' metas' outstanding')"
    and read: "if expected = empty_repo_gen then existing' = empty_repository_data
               else finalize_store shared (Index_generation_blob expected)
                      = Some (Repository_data_blob existing')"
    by auto
  then have same: "existing = existing'" by simp
  have "data_wellformed existing'"
  proof (cases "expected = empty_repo_gen")
    case True
    with read show ?thesis by (simp add: data_wellformed_empty)
  next
    case False
    with read have "repository_data_at (finalize_store shared) expected = Some existing'"
      by (simp add: repository_data_at_def)
    with assms(3) show ?thesis by blast
  qed
  with same local' show ?thesis by (simp add: finalize_data_wellformed_def)
qed (use assms(2) in \<open>auto simp: finalize_data_wellformed_def data_wellformed_finalize_add_snapshot\<close>)

lemma delete_step_data_wellformed:
  assumes "delete_step local shared event local' shared'" and "delete_data_wellformed local"
  shows "delete_data_wellformed local'"
  using assms
  unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE)
    (auto simp: delete_data_wellformed_def data_wellformed_remove_snapshots initial_rewrites_def shards_to_rewrite_def
      index_needs_processing_def data_indices_def)

subsection \<open>The root blobs of the store\<close>

lemma root_step_blob_data:
  assumes "root_protocol_step local shared event local' shared'"
    and "root_store shared (Index_generation_blob root_generation) = None"
    and "root_store shared' (Index_generation_blob root_generation) = Some content"
  shows "\<exists>operation data. root_operation local = Some operation
                          \<and> root_write_data operation = Some data
                          \<and> content = Repository_data_blob data"
  using assms unfolding root_protocol_step_def
proof (elim disjE conjE exE)
  assume "root_set_pending_generation local shared local' shared'"
  with assms(2,3) show ?thesis by (auto simp: root_set_pending_generation_def)
next
  assume "root_ensure_safe_generation_exists local shared local' shared'"
  then have "root_store shared' = root_store shared"
    by (auto simp: root_ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits)
  with assms(2,3) show ?thesis by simp
next
  assume "root_mark_repo_corrupted local shared local' shared'"
  with assms(2,3) show ?thesis by (auto simp: root_mark_repo_corrupted_def)
next
  assume "root_write_index_blob local shared local' shared'"
  then obtain repository_data expected new response repository_store' where
    operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
    and written: "(response, repository_store') \<in>
        write_blob
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    and not_failed: "response \<noteq> Write_failed"
    by (auto simp: root_write_index_blob_def)
  show ?thesis
  proof (cases "root_generation = new")
    case True
    from write_blob_create_if_absent_absent[OF written _ not_failed] assms(2) True
    have "repository_store' = (root_store shared)(Index_generation_blob new \<mapsto> Repository_data_blob repository_data)"
      by simp
    with assms(3) shared' True operation show ?thesis by auto
  next
    case False
    from write_blob_frame[OF written] False have "repository_store' (Index_generation_blob root_generation)
        = root_store shared (Index_generation_blob root_generation)" by simp
    with assms(2,3) shared' show ?thesis by simp
  qed
next
  fix repository_data expected
  assume "root_start_write_index_gen repository_data expected local shared local' shared'"
  with assms(2,3) show ?thesis by (auto simp: root_start_write_index_gen_def)
next
  fix new
  assume "root_set_safe_generation new local shared local' shared'"
  with assms(2,3) show ?thesis by (auto simp: root_set_safe_generation_def)
qed

lemma system_step_root_blob_cases:
  assumes "system_step participants sys sys'" and "Root_component \<in> participants"
  shows "(\<exists>event root_after shared_after.
            root_protocol_step
                (system_root sys)
                (root_view (system_common sys))
                event
                root_after
                shared_after
            \<and> system_store (system_common sys') = root_store shared_after)
         \<or> system_store (system_common sys') = system_store (system_common sys)"
  using assms
  by (cases rule: system_step.cases) (auto simp: root_inject_def)

lemma system_step_root_blob_written:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "system_store (system_common sys) (Index_generation_blob root_generation) = None"
    and "system_store (system_common sys') (Index_generation_blob root_generation) = Some content"
  shows "\<exists>operation data. root_operation (system_root sys) = Some operation
                          \<and> root_write_data operation = Some data
                          \<and> content = Repository_data_blob data"
proof -
  have "system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None"
    using assms(4) by simp
  from system_step_store(2)[OF assms(1,2), rule_format, OF assms(3) this]
  have "Root_component \<in> participants" by (auto simp: new_blob_written_def)
  from system_step_root_blob_cases[OF assms(2) this]
  show ?thesis
  proof
    assume "\<exists>event root_after shared_after.
              root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  event
                  root_after
                  shared_after
              \<and> system_store (system_common sys') = root_store shared_after"
    then obtain event root_after shared_after where
      step: "root_protocol_step
                 (system_root sys)
                 (root_view (system_common sys))
                 event
                 root_after
                 shared_after"
      and store: "system_store (system_common sys') = root_store shared_after" by blast
    from root_step_blob_data[OF step _ assms(4)[unfolded store]] assms(3)
    show ?thesis by simp
  next
    assume "system_store (system_common sys') = system_store (system_common sys)"
    with assms(3,4) show ?thesis by simp
  qed
qed

subsection \<open>The link\<close>

text \<open>
  The root blobs of the store hold well-formed data, and the data that the finalize and the delete
  in flight hold is well-formed. The delete's rewritten shards are shards of indices of its old data.
\<close>

definition link_data_wellformed :: "system \<Rightarrow> bool"
  where "link_data_wellformed sys =
    ((\<forall>root_generation data. repository_data_at (system_store (system_common sys)) root_generation = Some data
        \<longrightarrow> data_wellformed data)
     \<and> finalize_data_wellformed (system_finalize sys)
     \<and> delete_data_wellformed (system_delete sys))"

lemma link_data_wellformed_initial:
  assumes "system_initial sys"
  shows "link_data_wellformed sys"
proof -
  from assms have "system_finalize sys = None" "system_delete sys = None"
    and "system_store (system_common sys) = Map.empty"
    by (simp_all add: system_initial_def finalizer_initial_def delete_initial_def)
  then show ?thesis
    by (simp add: link_data_wellformed_def finalize_data_wellformed_def delete_data_wellformed_def repository_data_at_def
        data_wellformed_empty)
qed

lemma link_data_wellformed_step:
  assumes "system_guarantee sys" and "link_data_wellformed sys" and "link_root_data sys"
    and step: "system_step participants sys sys'"
  shows "link_data_wellformed sys'"
proof -
  from assms(2) have store_wellformed: "\<forall>root_generation data.
        repository_data_at (system_store (system_common sys)) root_generation = Some data
        \<longrightarrow> data_wellformed data"
    and finalize_wellformed: "finalize_data_wellformed (system_finalize sys)"
    and delete_wellformed: "delete_data_wellformed (system_delete sys)" by (simp_all add: link_data_wellformed_def)
  have "\<forall>root_generation data. repository_data_at (system_store (system_common sys')) root_generation = Some data
          \<longrightarrow> data_wellformed data"
  proof (intro allI impI)
    fix root_generation data
    assume at: "repository_data_at (system_store (system_common sys')) root_generation = Some data"
    show "data_wellformed data"
    proof (cases "root_generation = empty_repo_gen")
      case True
      with at show ?thesis by (simp add: repository_data_at_def data_wellformed_empty)
    next
      case False
      with at obtain content where blob': "system_store (system_common sys') (Index_generation_blob root_generation)
                                           = Some (Repository_data_blob data)"
        by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
      show ?thesis
      proof (cases "system_store (system_common sys) (Index_generation_blob root_generation)")
        case None
        from system_step_root_blob_written[OF assms(1) step None blob']
        obtain operation data' where operation: "root_operation (system_root sys) = Some operation"
          and written: "root_write_data operation = Some data'" and same: "data = data'" by auto
        from assms(3)[unfolded link_root_data_def, rule_format, OF operation written]
        show ?thesis
        proof
          assume "\<exists>snapshot_id expected existing.
                    system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                    snapshot_id
                                                    expected
                                                    existing
                                                    data')"
          then show ?thesis using finalize_wellformed same by (auto simp: finalize_data_wellformed_def)
        next
          assume "\<exists>run rewrite_map.
                    system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                  run
                                                  rewrite_map
                                                  data')"
          then show ?thesis using delete_wellformed same by (auto simp: delete_data_wellformed_def)
        qed
      next
        case (Some old)
        from system_step_store(1)[OF assms(1) step, rule_format, of "Index_generation_blob root_generation"] Some blob'
        have "system_store (system_common sys) (Index_generation_blob root_generation)
                = Some (Repository_data_blob data)" by auto
        with False have "repository_data_at (system_store (system_common sys)) root_generation = Some data"
          by (simp add: repository_data_at_def)
        with store_wellformed show ?thesis by blast
      qed
    qed
  qed
  moreover have "finalize_data_wellformed (system_finalize sys')"
    using system_step_finalizer[OF step]
  proof (elim disjE)
    assume "system_finalize sys' = system_finalize sys"
    with finalize_wellformed show ?thesis by simp
  next
    assume "\<exists>event shared'.
              finalizer_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  event
                  (system_finalize sys')
                  shared'
              \<and> (\<forall>snapshot_id expected request_results.
                   event = Some (Finalize_requested (Finalize_start
                                                         snapshot_id
                                                         expected
                                                         request_results))
                   \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                               \<and> request_results = entry_shard_results entry))"
    then obtain event shared' where "finalizer_step
                                         (system_finalize sys)
                                         (finalize_view (system_common sys))
                                         event
                                         (system_finalize sys')
                                         shared'" by blast
    from finalizer_step_data_wellformed[OF this finalize_wellformed] store_wellformed
    show ?thesis by simp
  next
    assume "system_finalize sys' = None
            \<and> (\<exists>snapshot_id shared'.
                 finalizer_fault_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Finalize_failure_reported snapshot_id))
                     None
                     shared')"
    then show ?thesis by (simp add: finalize_data_wellformed_def)
  qed
  moreover have "delete_data_wellformed (system_delete sys')"
    using system_step_deleter[OF step]
  proof (elim disjE)
    assume "system_delete sys' = system_delete sys"
    with delete_wellformed show ?thesis by simp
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
    from delete_step_data_wellformed[OF this delete_wellformed]
    show ?thesis .
  next
  assume "system_delete sys' = None"
  then show ?thesis by (simp add: delete_data_wellformed_def)
  qed
  ultimately show ?thesis by (simp add: link_data_wellformed_def)
qed

end
