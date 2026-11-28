theory Protection_Finalize
  imports Protection_Invariants
begin

section \<open>Protection under the rules of finalizeSnapshot\<close>

text \<open>
  The clauses of @{text protection_invariant} are preserved by the rules of the master's @{text finalizeSnapshot} up to the start of @{text writeIndexGen}.
\<close>

text \<open>
  The master's operation protects the blobs of the data it is writing, and only from the position
  that carries the data. A move of the root-blob protocol that keeps the data keeps what it
  protects.
\<close>

lemma finalize_protected_blobs_protocol:
  "finalize_protected_blobs (Write_index_gen snapshot position)
    = (\<Union>repository_data \<in> set_option (operation_repository_data position).
         referenced_blobs repository_data)"
  by (simp add: finalize_protected_blobs_def)

lemma finalize_protected_blobs_early:
  "protocol_position operation = None \<Longrightarrow> finalize_protected_blobs operation = {}"
  by (simp add: finalize_protected_blobs_def)

lemma start_finalize_snapshot_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "start_finalize_snapshot state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected where
    state': "state' = state\<lparr>in_flight := Some (Get_repository_data snapshot generations expected)\<rparr>"
    by (auto simp: start_finalize_snapshot_def)
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (simp add: state')
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (simp add: state')
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
    proof -
      from that state' have "operation = Get_repository_data snapshot generations expected"
        by simp
      then show ?thesis by (simp add: finalize_protected_blobs_def)
    qed
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (simp_all add: state')
qed

lemma get_repository_data_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "get_repository_data state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected existing metas repository_store' where
    read: "if expected = empty_repo_gen
           then existing = empty_repository_data \<and> repository_store' = blob_store state
           else (Blob_content (Repository_data_blob existing), repository_store')
                \<in> read_blob (Index_generation_blob expected) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store := repository_store',
      in_flight  := Some (Write_metadata_blobs
                              snapshot
                              generations
                              expected
                              existing
                              metas
                              (snapshot_metadata_blobs snapshot metas)),
      used_uuids := used_uuids state \<union> {uuid. \<exists>index. metas index = Some uuid}
    \<rparr>"
    unfolding get_repository_data_def by blast
  from read have store: "repository_store' = blob_store state"
    by (auto simp: read_blob_store split: if_splits)
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (simp add: state' store)
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (simp add: state')
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
    proof -
      from that state' have "operation = Write_metadata_blobs
                                             snapshot
                                             generations
                                             expected
                                             existing
                                             metas
                                             (snapshot_metadata_blobs snapshot metas)"
        by simp
      then show ?thesis by (simp add: finalize_protected_blobs_def)
    qed
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (auto simp: state')
qed

text \<open>
  The master's metadata writes are of its own snapshot's blobs, never a root blob, so the root of
  the safe generation stays.
\<close>

lemma write_metadata_blob_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "protection_invariant state"
    and "write_metadata_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(3) obtain snapshot generations expected existing metas outstanding blob_name response
    repository_store' where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            outstanding)"
    and member: "blob_name \<in> outstanding"
    and written: "(response, repository_store') \<in>
        write_blob False blob_name (metadata_blob_content blob_name) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      in_flight        := Some (Write_metadata_blobs
                                    snapshot
                                    generations
                                    expected
                                    existing
                                    metas
                                    (outstanding - {blob_name})),
      blob_overwritten := (blob_overwritten state \<or> blob_store state blob_name \<noteq> None)
    \<rparr>"
    unfolding write_metadata_blob_def by blast
  from generation_invariant_confined[OF assms(1) in_flight] member
  have
    "blob_name \<in> snapshot_metadata_blobs snapshot metas" by auto
  then have not_root: "blob_name \<noteq> Index_generation_blob (generation (repository_metadata state))"
    by (auto simp: snapshot_metadata_blobs_def)
  have store: "repository_store' = (blob_store state)(blob_name \<mapsto> metadata_blob_content blob_name)"
    using write_blob_overwrite[OF written] by simp
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using not_root by (simp add: state' store)
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (simp add: state')
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
    proof -
      from that state' have "operation = Write_metadata_blobs
                                             snapshot
                                             generations
                                             expected
                                             existing
                                             metas
                                             (outstanding - {blob_name})"
        by simp
      then show ?thesis by (simp add: finalize_protected_blobs_def)
    qed
  qed
  from assms(2) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (simp_all add: state')
qed

end
