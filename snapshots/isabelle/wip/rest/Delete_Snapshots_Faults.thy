theory Delete_Snapshots_Faults
  imports Delete_Snapshots_Footprint Delete_Snapshots_Guarantees
begin

section \<open>The delete under a failed write\<close>

text \<open>
  DC-G3. A delete fails in two places. The write of a new shard generation blob can fail
  (@{const Write_failed}), possibly after the blob landed: the delete answers
  @{const Delete_failed} and ends. The blobs it wrote stay in the store, named by no root data
  (orphans, left in place: the Java removes nothing on a failed delete). The shards still to be
  rewritten are not modelled once the failure is reported. The root protocol can fail the write of
  the new root (@{const Publish_failed}): the delete ends too, and the new root blob may be in the
  store above the safe generation.
\<close>

definition delete_write_shard_generation_failed ::
  "index_id \<times> shard_id \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_write_shard_generation_failed key local shared local' shared' =
    (\<exists>run rewrite_map names entries new_uuid repository_store'.
       local = Some (Rewrite_shards run rewrite_map)
       \<and> rewrite_map key = Some (Shard_read names entries)
       \<and> new_uuid \<notin> chosen_uuids shared
       \<and> (Write_failed, repository_store') \<in>
           write_blob
               False
               (Shard_generation_blob (fst key) (snd key) new_uuid)
               (Shard_generation_content
                  (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))
               (delete_store shared)
       \<and> local' = None
       \<and> shared' = shared\<lparr>
         delete_store   := repository_store',
         chosen_uuids   := insert new_uuid (chosen_uuids shared),
         overwrote_blob := (overwrote_blob shared
                            \<or> delete_store shared (Shard_generation_blob
                                                       (fst key)
                                                       (snd key)
                                                       new_uuid) \<noteq> None)
       \<rparr>)"

text \<open>The root protocol reports that the write of the new root failed: the delete ends.\<close>

definition delete_receive_publish_failed ::
  "delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_receive_publish_failed local shared local' shared' =
    (\<exists>run rewrite_map new_data.
       local = Some (Await_publication run rewrite_map new_data)
       \<and> local' = None
       \<and> shared' = shared)"

definition delete_fault_step ::
  "delete_local \<Rightarrow> delete_shared \<Rightarrow> delete_event option \<Rightarrow> delete_local \<Rightarrow> delete_shared \<Rightarrow> bool"
  where "delete_fault_step local shared event local' shared' =
    (delete_step local shared event local' shared'
     \<or> (event = Some (Delete_reported Delete_failed)
        \<and> (\<exists>key. delete_write_shard_generation_failed key local shared local' shared'))
     \<or> (\<exists>preserved. event = Some (Delete_published Publish_failed preserved)
                    \<and> delete_receive_publish_failed local shared local' shared'))"

lemma delete_write_shard_generation_failed_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_write_shard_generation_failed key local shared local' shared'"
  shows "delete_guarantee local' shared'"
proof -
  from assms(2) obtain run rewrite_map names entries new_uuid repository_store' where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and read: "rewrite_map key = Some (Shard_read names entries)"
    and fresh: "new_uuid \<notin> chosen_uuids shared"
    and written: "(Write_failed, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob (fst key) (snd key) new_uuid)
            (Shard_generation_content
               (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))
            (delete_store shared)"
    and local': "local' = None"
    and shared': "shared' = shared\<lparr>
      delete_store   := repository_store',
      chosen_uuids   := insert new_uuid (chosen_uuids shared),
      overwrote_blob := (overwrote_blob shared
                         \<or> delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) \<noteq> None)
    \<rparr>"
    by (auto simp: delete_write_shard_generation_failed_def)
  from assms(1) have used: "delete_uuid_blobs_used shared" and overwritten: "\<not> overwrote_blob shared"
    by (simp_all add: delete_guarantee_def)
  have absent: "delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) = None"
  proof (rule ccontr)
    assume present: "delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) \<noteq> None"
    have "blob_uuid (Shard_generation_blob (fst key) (snd key) new_uuid) = Some new_uuid" by simp
    with present used have "new_uuid \<in> chosen_uuids shared"
      unfolding delete_uuid_blobs_used_def by blast
    with fresh show False by blast
  qed
  from write_blob_store_cases[OF written] absent
  have store: "repository_store' = delete_store shared
               \<or> repository_store' = (delete_store shared)(Shard_generation_blob
                                                               (fst key)
                                                               (snd key)
                                                               new_uuid
                    \<mapsto> Shard_generation_content
                          (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))
               \<or> repository_store' = (delete_store shared)(Shard_generation_blob
                                                               (fst key)
                                                               (snd key)
                                                               new_uuid \<mapsto> Partial_blob_content)"
    by (auto simp: write_blob_effect_def)
  have "delete_uuid_blobs_used shared'"
    unfolding delete_uuid_blobs_used_def
  proof (intro allI impI)
    fix other uuid
    assume present: "delete_store shared' other \<noteq> None" and named: "blob_uuid other = Some uuid"
    have chosen: "chosen_uuids shared' = insert new_uuid (chosen_uuids shared)" using shared' by simp
    show "uuid \<in> chosen_uuids shared'"
    proof (cases "other = Shard_generation_blob (fst key) (snd key) new_uuid")
      case True
      with named chosen show ?thesis by simp
    next
      case False
      with store shared' present have "delete_store shared other \<noteq> None" by auto
      with used named chosen show ?thesis by (auto simp: delete_uuid_blobs_used_def)
    qed
  qed
  moreover have "\<not> overwrote_blob shared'" using overwritten absent shared' by simp
  ultimately show ?thesis using local' by (simp add: delete_guarantee_def)
qed

lemma delete_receive_publish_failed_guarantee:
  assumes "delete_guarantee local shared"
    and "delete_receive_publish_failed local shared local' shared'"
  shows "delete_guarantee local' shared'"
  using assms by (auto simp: delete_receive_publish_failed_def delete_guarantee_def)

theorem delete_fault_step_guarantee:
  assumes "delete_guarantee local shared" and "delete_fault_step local shared event local' shared'"
  shows "delete_guarantee local' shared'"
  using assms(2) unfolding delete_fault_step_def
  using delete_step_guarantee[OF assms(1)]
    delete_write_shard_generation_failed_guarantee[OF assms(1)]
    delete_receive_publish_failed_guarantee[OF assms(1)]
  by blast

text \<open>
  DC-G3: a failed delete leaves no position, and the store changes at most at the blob that
  failed, which is an orphan if it landed.
\<close>

lemma dc_g3_failed_delete_ends:
  assumes "delete_write_shard_generation_failed key local shared local' shared'"
  shows "local' = None
         \<and> (\<exists>blob_name. \<forall>other. other \<noteq> blob_name \<longrightarrow> delete_store shared' other = delete_store shared other)"
proof -
  from assms obtain blob_name repository_store' content where
    "(Write_failed, repository_store') \<in> write_blob False blob_name content (delete_store shared)"
    "delete_store shared' = repository_store'" "local' = None"
    by (auto simp: delete_write_shard_generation_failed_def)
  then show ?thesis using write_blob_frame by metis
qed

text \<open>The answer @{const Publish_failed} ends the delete and changes nothing shared.\<close>

lemma delete_fault_step_publish_failed:
  assumes "delete_fault_step
               local
               shared
               (Some (Delete_published Publish_failed preserved))
               local'
               shared'"
  shows "local' = None
         \<and> shared' = shared
         \<and> (\<exists>run rewrite_map new_data. local = Some (Await_publication run rewrite_map new_data))"
  using assms unfolding delete_fault_step_def delete_step_def delete_list_root_blobs_def
    delete_read_old_data_def delete_list_index_containers_def delete_list_shard_def
    delete_read_shard_generation_def delete_write_shard_generation_def delete_start_def
    delete_send_write_index_gen_def delete_receive_publish_failed_def delete_receive_published_def
    delete_report_done_def delete_emit_removal_list_def delete_write_shard_generation_failed_def
  by auto

text \<open>The failed delete has no position afterwards.\<close>

lemma delete_write_failed_not_some:
  "delete_write_shard_generation_failed key local shared (Some position) shared' \<Longrightarrow> False"
  by (auto simp: delete_write_shard_generation_failed_def)

end
