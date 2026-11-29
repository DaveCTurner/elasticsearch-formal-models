theory Finalizer_Faults
  imports Finalizer_Footprint Finalizer_Guarantees
begin

section \<open>The finalizer under a failed write\<close>

text \<open>
  FN-G3. A finalize fails in two places. A write of one of its metadata blobs can fail
  (@{const Write_failed}), possibly after the blob landed: the finalize answers the failure to the
  master and ends, and the blobs it wrote stay in the store, listed by no root data (orphans, left
  in place, the Java removes nothing on a failed finalize). The writes still outstanding are not
  modelled once the failure is reported: each would only add one more orphan of the same kind. The
  root protocol can fail the write of the new root (@{const Publish_failed}): the finalize then
  ends too, and the new root blob may be in the store above the safe generation.
\<close>

text \<open>
  A metadata blob write that fails (the listener of the grouped writes in
  @{text "BlobStoreRepository.java:1996-2102"} fails on the first failure): the position ends and the
  failure is reported. The store changes at most at the blob written.
\<close>

definition finalize_write_metadata_blob_failed ::
  "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_local \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "finalize_write_metadata_blob_failed local shared local' shared' =
    (\<exists>snapshot results expected existing metas outstanding blob_name repository_store'.
       local = Some (Write_snapshot_metadata snapshot results expected existing metas outstanding)
       \<and> blob_name \<in> outstanding
       \<and> (Write_failed, repository_store') \<in>
           write_blob False blob_name (metadata_blob_content blob_name) (finalize_store shared)
       \<and> local' = None
       \<and> shared' = shared\<lparr>
         finalize_store := repository_store',
         overwrote_blob := (overwrote_blob shared
                            \<or> finalize_store shared blob_name \<noteq> None)
       \<rparr>)"

text \<open>
  The root protocol reports that the write of the new root failed (the event
  @{const Publish_failed}): the finalize ends, the failure goes to the master with the same event
  (the master's side is the commit-free answer of the joint step). Nothing is shared.
\<close>

definition finalize_receive_publish_failed ::
  "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalize_local \<Rightarrow> finalize_shared \<Rightarrow> bool"
  where "finalize_receive_publish_failed local shared local' shared' =
    (\<exists>snapshot expected existing new_data.
       local = Some (Await_publication snapshot expected existing new_data)
       \<and> local' = None
       \<and> shared' = shared)"

definition finalizer_fault_step ::
  "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> finalizer_event option \<Rightarrow> finalize_local \<Rightarrow> finalize_shared
    \<Rightarrow> bool"
  where "finalizer_fault_step local shared event local' shared' =
    (finalizer_step local shared event local' shared'
     \<or> (\<exists>snapshot.
          event = Some (Finalize_failure_reported snapshot)
          \<and> (\<exists>results expected existing metas outstanding.
               local = Some (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 outstanding))
          \<and> finalize_write_metadata_blob_failed local shared local' shared')
     \<or> (event = Some (Root_published Publish_failed)
        \<and> finalize_receive_publish_failed local shared local' shared'))"

lemma finalize_write_metadata_blob_failed_guarantee:
  assumes "finalizer_guarantee local shared"
    and "finalize_write_metadata_blob_failed local shared local' shared'"
  shows "finalizer_guarantee local' shared'"
proof -
  from assms(2) obtain snapshot results expected existing metas outstanding blob_name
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
        write_blob False blob_name (metadata_blob_content blob_name) (finalize_store shared)"
    and local': "local' = None"
    and shared': "shared' = shared\<lparr>
      finalize_store := repository_store',
      overwrote_blob := (overwrote_blob shared \<or> finalize_store shared blob_name \<noteq> None)
    \<rparr>"
    by (auto simp: finalize_write_metadata_blob_failed_def)
  from finalizer_guarantee_position[OF assms(1) position]
  obtain absent: "\<forall>blob_name \<in> outstanding. finalize_store shared blob_name = None
                                            \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared)"
    by (auto simp only: finalize_position_ok.simps)
  from absent member have blob_absent: "finalize_store shared blob_name = None"
    and blob_used: "\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared"
    by blast+
  from assms(1) have overwritten: "\<not> overwrote_blob shared"
    and used: "finalize_uuid_blobs_used shared"
    by (simp_all add: finalizer_guarantee_def)
  from write_blob_store_cases[OF written]
  have store: "repository_store' = finalize_store shared
               \<or> repository_store' = (finalize_store shared)(blob_name \<mapsto> metadata_blob_content blob_name)"
    using blob_absent by (auto simp: write_blob_effect_def)
  have "finalize_uuid_blobs_used shared'"
    unfolding finalize_uuid_blobs_used_def
  proof (intro allI impI)
    fix other uuid
    assume present: "finalize_store shared' other \<noteq> None" and named: "blob_uuid other = Some uuid"
    have chosen: "chosen_uuids shared' = chosen_uuids shared" using shared' by simp
    show "uuid \<in> chosen_uuids shared'"
    proof (cases "other = blob_name")
      case True
      with blob_used named chosen show ?thesis by simp
    next
      case False
      with store shared' present have "finalize_store shared other \<noteq> None" by auto
      with used named chosen show ?thesis by (auto simp: finalize_uuid_blobs_used_def)
    qed
  qed
  moreover have "\<not> overwrote_blob shared'"
    using overwritten blob_absent shared' by simp
  ultimately show ?thesis using local' by (simp add: finalizer_guarantee_def)
qed

lemma finalize_receive_publish_failed_guarantee:
  assumes "finalizer_guarantee local shared"
    and "finalize_receive_publish_failed local shared local' shared'"
  shows "finalizer_guarantee local' shared'"
  using assms by (auto simp: finalize_receive_publish_failed_def finalizer_guarantee_def)

theorem finalizer_fault_step_guarantee:
  assumes "finalizer_guarantee local shared" and "finalizer_fault_step
                                                      local
                                                      shared
                                                      event
                                                      local'
                                                      shared'"
  shows "finalizer_guarantee local' shared'"
  using assms(2) unfolding finalizer_fault_step_def
  using finalizer_step_guarantee[OF assms(1)]
    finalize_write_metadata_blob_failed_guarantee[OF assms(1)]
    finalize_receive_publish_failed_guarantee[OF assms(1)]
  by blast

text \<open>
  FN-G3: a failed finalize leaves no position, and what it changed in the store is the blob that
  failed, which is an orphan if it landed: the store is unchanged or extended at that blob only.
\<close>

lemma fn_g3_failed_finalize_ends:
  assumes "finalize_write_metadata_blob_failed local shared local' shared'"
  shows "local' = None
         \<and> (\<exists>blob_name. \<forall>other. other \<noteq> blob_name \<longrightarrow> finalize_store shared' other = finalize_store shared other)"
proof -
  from assms obtain blob_name repository_store' content where
    "(Write_failed, repository_store') \<in> write_blob False blob_name content (finalize_store shared)"
    "finalize_store shared' = repository_store'" "local' = None"
    by (auto simp: finalize_write_metadata_blob_failed_def)
  then show ?thesis using write_blob_frame by metis
qed

end
