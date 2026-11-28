theory Finalizer_Guarantees
  imports Finalizer_Steps
begin

section \<open>The finalizer's guarantees\<close>

text \<open>
  The three obligations of the framework, the guarantee in every reachable state, and the named
  guarantees FN-G1, FN-G2, FN-G4 and FN-G5 of the contract as consequences of it. FN-G3 (a failure
  leaves only orphans) is not modelled: no write fails. FN-G4 is
  @{thm fn_g4_add_snapshot_idempotent}, proved in the previous theory.
\<close>

subsection \<open>The three obligations and the guarantee in every reachable state\<close>

lemma finalizer_guarantee_initial: "finalizer.guarantee_initial finalizer_guarantee"
  unfolding finalizer.guarantee_initial_def
  by (auto simp: finalizer_initial_def finalizer_guarantee_def finalize_uuid_blobs_used_def)

lemma finalizer_guarantee_local_step: "finalizer.guarantee_local_step finalizer_guarantee"
  unfolding finalizer.guarantee_local_step_def finalizer.local_step_def
  using finalizer_step_guarantee by blast

lemma finalizer_guarantee_environment_step: "finalizer.guarantee_environment_step finalizer_guarantee"
  unfolding finalizer.guarantee_environment_step_def
  using finalizer_guarantee_after_rely by blast

text \<open>The guarantee holds in every reachable composite state of the finalizer.\<close>

theorem finalizer_guarantee_holds:
  "finalizer.reachable_state local shared \<Longrightarrow> finalizer_guarantee local shared"
  using finalizer.guarantee_holds[OF finalizer_guarantee_initial finalizer_guarantee_local_step
      finalizer_guarantee_environment_step] .

subsection \<open>What the finalizer writes\<close>

text \<open>
  No step replaces a blob, and the only blobs a step creates are metadata blobs: the finalizer
  writes no root blob, no shard generation blob, no shard snapshot blob and no data blob. This is
  the finalizer's side of the no-overwrite and confinement obligations of the shard snapshotter and
  of the root protocol (SH-R3, RP-R2, RP-R5, FN-R5).
\<close>

lemma finalizer_step_store:
  assumes "finalizer_guarantee local shared"
    and "finalizer_step local shared event local' shared'"
  shows "store_extends (finalize_store shared) (finalize_store shared')"
    and "\<And>blob_name. finalize_store shared' blob_name \<noteq> finalize_store shared blob_name
            \<Longrightarrow> is_metadata_blob blob_name"
proof -
  have store: "finalize_store shared' = finalize_store shared
               \<or> (\<exists>blob_name content. finalize_store shared blob_name = None
                                      \<and> is_metadata_blob blob_name
                                      \<and> finalize_store shared' = (finalize_store shared)(blob_name \<mapsto> content))"
    using assms(2) unfolding finalizer_step_def
  proof (elim disjE conjE exE)
    assume "finalize_read_existing_data local shared local' shared'"
    then show ?thesis
      by (auto simp: finalize_read_existing_data_def read_blob_store split: if_splits)
  next
    assume "finalize_write_metadata_blob local shared local' shared'"
    then obtain snapshot results expected existing metas outstanding blob_name response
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
      and shared': "shared' = shared\<lparr>
        finalize_store       := repository_store',
        finalize_overwritten := (finalize_overwritten shared
                                 \<or> finalize_store shared blob_name \<noteq> None)
      \<rparr>"
      by (auto simp: finalize_write_metadata_blob_def)
    from write_blob_overwrite[OF written]
    have store: "repository_store' = (finalize_store shared)(blob_name \<mapsto> metadata_blob_content blob_name)"
      by simp
    from finalizer_guarantee_position[OF assms(1) position] member
    have
      "finalize_store shared blob_name = None" "blob_name \<in> snapshot_metadata_blobs snapshot metas"
      by (auto simp only: finalize_position_ok.simps)
    then show ?thesis
      using store shared' by (auto simp: snapshot_metadata_blobs_def)
  next
    fix snapshot expected
    assume "finalize_start snapshot expected local shared local' shared'"
    then show ?thesis by (auto simp: finalize_start_def)
  next
    fix new_data expected
    assume "finalize_send_write_index_gen new_data expected local shared local' shared'"
    then show ?thesis by (auto simp: finalize_send_write_index_gen_def)
  next
    fix new_generation
    assume "finalize_receive_published new_generation local shared local' shared'"
    then show ?thesis by (auto simp: finalize_receive_published_def)
  next
    fix snapshot new_generation
    assume "finalize_report_done snapshot new_generation local shared local' shared'"
    then show ?thesis by (auto simp: finalize_report_done_def)
  next
    fix cleanup_list
    assume "finalize_emit_cleanup_list cleanup_list local shared local' shared'"
    then show ?thesis by (auto simp: finalize_emit_cleanup_list_def)
  qed
  from store show "store_extends (finalize_store shared) (finalize_store shared')"
    by (auto simp: store_extends_refl store_extends_write)
  from store show "\<And>blob_name. finalize_store shared' blob_name \<noteq> finalize_store shared blob_name
            \<Longrightarrow> is_metadata_blob blob_name"
    by (auto split: if_splits)
qed

subsection \<open>FN-G1 and FN-G2\<close>

text \<open>
  FN-G1 (publication). When the finalize reports done, the root blob of the generation it was
  published as holds the data it built. That data contains the snapshot, keeps every snapshot of
  the data the finalize read, and every blob it references is present (the root blob and the
  metadata blobs it wrote, the shard generation, shard snapshot and data blobs of the shard
  results, and everything the earlier snapshots reference). The generation is then intact, which is
  what makes the snapshot restorable at the system layer.
\<close>

theorem fn_g1_publication:
  assumes "finalizer.reachable_state local shared"
    and "finalizer_step
             local
             shared
             (Some (Finalize_reported (Finalize_done snapshot new_generation)))
             local'
             shared'"
  obtains new_data existing where
    "finalize_store shared (Index_generation_blob new_generation) = Some (Repository_data_blob new_data)"
    "intact (finalize_store shared) new_generation"
    "snapshot \<in> snapshots new_data"
    "keeps_snapshots existing new_data"
proof -
  from assms(2) obtain expected existing new_data cleanup_list where
    position: "local = Some (Report_finalized
                                 snapshot
                                 expected
                                 existing
                                 new_data
                                 new_generation
                                 cleanup_list)"
    by (auto simp: finalizer_step_def finalize_report_done_def)
  from finalizer_guarantee_position[OF finalizer_guarantee_holds[OF assms(1)] position]
  have blob: "finalize_store shared (Index_generation_blob new_generation)
                = Some (Repository_data_blob new_data)"
    and refs: "finalize_references_present (finalize_store shared) new_data"
    and member: "snapshot \<in> snapshots new_data"
    and keeps: "keeps_snapshots existing new_data"
    by (simp_all only: finalize_position_ok.simps)
  have above: "empty_repo_gen < new_generation"
    using finalizer_guarantee_position[OF finalizer_guarantee_holds[OF assms(1)] position]
    by (simp only: finalize_position_ok.simps)
  with blob have "intact (finalize_store shared) new_generation"
    using refs by (auto simp: intact_def repository_data_at_def finalize_references_present_def)
  with blob member keeps that show thesis by blast
qed

text \<open>
  FN-G2 (write-before-reference). The request that names the snapshot is sent only when every
  blob the data references is present, and the finalizer has written no root blob before (the
  previous lemma). So no generation containing the snapshot is written while a blob it references
  is missing.
\<close>

theorem fn_g2_write_before_reference:
  assumes "finalizer.reachable_state local shared"
    and "finalizer_step
             local
             shared
             (Some (Root_write_sent (Write_index_gen new_data expected)))
             local'
             shared'"
  obtains snapshot existing where
    "reachable_blobs (finalize_store shared) new_data \<subseteq> present_blobs (finalize_store shared)"
    "snapshot \<in> snapshots new_data"
    "keeps_snapshots existing new_data"
proof -
  from assms(2) have send: "finalize_send_write_index_gen
                                new_data
                                expected
                                local
                                shared
                                local'
                                shared'"
    by (auto simp: finalizer_step_def)
  then obtain snapshot results existing metas where
    shared: "shared' = shared"
    and local': "local' = Some (Await_publication snapshot expected existing new_data)"
    by (auto simp: finalize_send_write_index_gen_def)
  note holds = finalizer_guarantee_holds[OF assms(1)]
  from finalizer_step_guarantee[OF holds assms(2)] local'
  have
    "finalize_position_ok shared' (Await_publication snapshot expected existing new_data)"
    by (auto simp: finalizer_guarantee_def)
  with shared that show thesis by (auto simp: finalize_references_present_def)
qed

text \<open>
  The component-level fact that the system layer needs of the finalizer. When the finalizer
  receives @{const Published}, the data of the new generation, which is the data sent, contains
  the snapshot and keeps every snapshot of the data the finalize built on. The other half, that every
  generation written from then on was built on data that contains the snapshot, is the root
  protocol's (a write builds on the safe generation, which is this one or a later one).
\<close>

theorem fn_published_contains_snapshot:
  assumes "finalizer.reachable_state local shared"
    and "finalizer_step
             local
             shared
             (Some (Root_published (Published new_generation)))
             local'
             shared'"
  obtains snapshot expected existing new_data where
    "finalize_store shared (Index_generation_blob new_generation) = Some (Repository_data_blob new_data)"
    "expected < new_generation"
    "snapshot \<in> snapshots new_data"
    "keeps_snapshots existing new_data"
proof -
  from assms(2) obtain snapshot expected existing new_data where
    position: "local = Some (Await_publication snapshot expected existing new_data)"
    and "expected < new_generation"
    and "finalize_store shared (Index_generation_blob new_generation) = Some (Repository_data_blob new_data)"
    by (auto simp: finalizer_step_def finalize_receive_published_def)
  moreover from finalizer_guarantee_position[OF finalizer_guarantee_holds[OF assms(1)] position]
  have "snapshot \<in> snapshots new_data" "keeps_snapshots existing new_data"
    by (simp_all only: finalize_position_ok.simps)
  ultimately show thesis using that by blast
qed

subsection \<open>FN-G5: the cleanup list\<close>

text \<open>The blobs that the references of data never name: a root blob is never referenced.\<close>

lemma finalize_referenced_blobs_not_root:
  "blob_name \<in> referenced_blobs repository_data \<Longrightarrow> blob_name \<noteq> Index_generation_blob root_generation"
  by (auto simp: referenced_blobs_def snapshot_references_def shard_generation_blobs_def)

text \<open>
  FN-G5 (cleanup list), the content. The list contains no blob that the new data references, in
  any store, whatever the old data and the generations. The list holds root blobs and shard
  generation blobs only, and the new data names a shard generation blob only if it is the latest of
  its shard, in which case the old data's blob has been replaced.
\<close>

theorem fn_g5_cleanup_list_unreferenced:
  assumes "blob_name \<in> cleanup_old_metadata_blobs expected new_generation existing new_data"
  shows "blob_name \<notin> reachable_blobs repository_store new_data"
proof -
  from assms have kind: "cleanup_blob blob_name" by (rule cleanup_old_metadata_blobs_kind)
  have "blob_name \<notin> referenced_blobs new_data"
  proof (cases blob_name)
    case (Index_generation_blob root_generation)
    then show ?thesis using finalize_referenced_blobs_not_root by blast
  next
    case (Shard_generation_blob index shard uuid)
    with assms show ?thesis
      using cleanup_old_metadata_blobs_shard_generation(2) by blast
  qed (use kind in simp_all)
  with reachable_blobs_cleanup_blob[OF kind] show ?thesis by simp
qed

text \<open>
  FN-G5, the list is fixed at the commit step. The step that receives @{const Published} computes
  it from the expected and new generations and the existing and new data, and the later steps carry
  it unchanged. Nothing recomputes it.
\<close>

theorem fn_g5_cleanup_list_fixed:
  assumes "finalize_receive_published new_generation local shared local' shared'"
  obtains snapshot expected existing new_data where
    "local' = Some (Report_finalized
                        snapshot
                        expected
                        existing
                        new_data
                        new_generation
                        (cleanup_old_metadata_blobs expected new_generation existing new_data))"
  using assms by (auto simp: finalize_receive_published_def)

lemma fn_g5_cleanup_list_carried:
  assumes "finalize_report_done snapshot new_generation local shared local' shared'"
    and "local = Some (Report_finalized
                           snapshot
                           expected
                           existing
                           new_data
                           new_generation
                           cleanup_list)"
  shows "local' = Some (Emit_cleanup_list
                            snapshot
                            expected
                            existing
                            new_data
                            new_generation
                            cleanup_list)"
  using assms by (auto simp: finalize_report_done_def)

text \<open>
  The list that is emitted is the function of the generations and the two data that it was fixed as,
  and it names no blob that the new data references.
\<close>

theorem fn_g5_emitted_list:
  assumes "finalizer.reachable_state local shared"
    and "finalizer_step
             local
             shared
             (Some (Cleanup_emitted (Cleanup_list cleanup_list)))
             local'
             shared'"
  obtains snapshot expected existing new_data new_generation where
    "cleanup_list = cleanup_old_metadata_blobs expected new_generation existing new_data"
    "snapshot \<in> snapshots new_data"
    "keeps_snapshots existing new_data"
    "\<And>blob_name repository_store. blob_name \<in> cleanup_list
       \<Longrightarrow> blob_name \<notin> reachable_blobs repository_store new_data"
proof -
  from assms(2) obtain snapshot expected existing new_data new_generation where
    position: "local = Some (Emit_cleanup_list
                                 snapshot
                                 expected
                                 existing
                                 new_data
                                 new_generation
                                 cleanup_list)"
    by (auto simp: finalizer_step_def finalize_emit_cleanup_list_def)
  from finalizer_guarantee_position[OF finalizer_guarantee_holds[OF assms(1)] position]
  have list: "cleanup_list = cleanup_old_metadata_blobs expected new_generation existing new_data"
    and "snapshot \<in> snapshots new_data" "keeps_snapshots existing new_data"
    by (simp_all only: finalize_position_ok.simps)
  with fn_g5_cleanup_list_unreferenced that show thesis by blast
qed

end
