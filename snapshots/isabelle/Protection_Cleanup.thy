theory Protection_Cleanup
  imports Protection_Finalize
begin

section \<open>Protection under the step that creates a cleanup and the step that runs one\<close>

text \<open>
  The clauses of @{text protection_invariant} are preserved by the last step of @{text writeIndexGen}, which fixes the
  cleanup's list, and by the deletion of one blob of a cleanup.
\<close>

lemma add_cleanup_member:
  "cleanup \<in> add_cleanup outstanding cleanups
    \<Longrightarrow> cleanup \<in> cleanups \<or> cleanup = Delete_old_metadata_blobs outstanding"
  by (auto simp: add_cleanup_def split: if_splits)

lemma add_cleanup_subset:
  "cleanup \<in> cleanups \<Longrightarrow> cleanup \<in> add_cleanup outstanding cleanups"
  by (auto simp: add_cleanup_def)

lemma referenced_blobs_not_root: "Index_generation_blob old \<notin> referenced_blobs repository_data"
  by (auto simp: referenced_blobs_def snapshot_references_def shard_generation_blobs_def)

lemma ran_empty: "(\<And>key. mapping key = None) \<Longrightarrow> ran mapping = {}"
  by (auto simp: ran_def)

text \<open>
  The last step of @{text writeIndexGen} moves the safe generation to the new root, fixes the
  cleanup's list, and ends the operation and the snapshot. The old cleanups' blobs are protected
  against the data written, which the new root holds, and are of generations below the new one.
  The new list holds the generations below the new one and the shard generations the new data no
  longer names, which were present in the data at the safe generation, so their UUIDs were chosen
  earlier.
\<close>

lemma set_safe_generation_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "protection_invariant state"
    and "set_safe_generation state state'"
  shows "protection_invariant state'"
proof -
  from assms(4) obtain snapshot repository_data expected new succeeded metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_safe_generation repository_data expected new))"
    and task: "(succeeded, metadata')
               = set_safe_generation_task expected new (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata      := metadata',
      in_flight                := None,
      snapshots_in_progress    := (if succeeded
                                   then complete_snapshot_task snapshot (snapshots_in_progress state)
                                   else snapshots_in_progress state),
      finalized                := (if succeeded then insert snapshot (finalized state)
                                   else finalized state),
      finalization_generations := (if succeeded
                                then (finalization_generations state)(snapshot \<mapsto> new)
                                else finalization_generations state),
      cleanup_in_flight        := (if succeeded
                                   then add_cleanup
                                          (cleanup_old_metadata_blobs
                                               expected
                                               new
                                               (existing_repository_data (blob_store state) expected)
                                               repository_data)
                                          (cleanup_in_flight state)
                                   else cleanup_in_flight state)
    \<rparr>"
    unfolding set_safe_generation_def by blast
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have generation: "generation (repository_metadata state) = expected"
    and pending: "pending_generation (repository_metadata state) = new"
    and above: "expected < new" by simp_all
  from task generation pending have succeeded: succeeded
    and metadata': "metadata' = \<lparr>generation = new, pending_generation = new\<rparr>"
    by (simp_all add: set_safe_generation_task_def)
  note only = set_safe_generation_only_snapshot[OF assms(2) in_flight]
  from assms(2) obtain
    intact0: "safe_generation_intact state"
    and operation0: "operation_integrity state"
    by (rule integrity_invariantE)
  from operation0 in_flight have
    root: "blob_store state (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
    by (auto simp: operation_integrity_def protocol_integrity_def)
  have store': "blob_store state' = blob_store state" using state' by simp
  have generation': "generation (repository_metadata state') = new"
    using state' metadata' by simp
  have records': "ran (shard_in_flight state') = {}"
    using state' only(2) by (intro ran_empty) simp
  have statuses': "ran (snapshots_in_progress state') = {}"
  proof (rule ran_empty)
    fix other
    show "snapshots_in_progress state' other = None"
    proof (cases "other = snapshot")
      case True
      then show ?thesis using state' succeeded by (simp add: complete_snapshot_task_def)
    next
      case False
      with only(1)[of other] have "snapshots_in_progress state other = None" by blast
      then show ?thesis using state' succeeded False by (simp add: complete_snapshot_task_def)
    qed
  qed
  have in_flight': "in_flight state' = None" using state' by simp
  have referenced_new: "referenced_blobs (existing_repository_data (blob_store state) new)
                        \<subseteq> referenced_blobs repository_data"
    using root by (auto simp: existing_repository_data_def repository_data_at_def
        empty_repository_data_def referenced_blobs_def shard_generation_blobs_def
        snapshot_references_def split: if_splits)
  have protected': "protected_blobs state'
                    \<subseteq> insert (Index_generation_blob new) (referenced_blobs repository_data)"
    using generation' store' records' statuses' in_flight' referenced_new
    by (auto simp: protected_blobs_def)
  from assms(3) have removable: "cleanup_blobs_removable state"
    and superseded: "cleanup_blobs_superseded state"
    by (simp_all add: protection_invariant_def)
  have written_unprotected: "blob_name \<in> referenced_blobs repository_data \<Longrightarrow> blob_name \<in> protected_blobs state"
    for blob_name
    using protected_blobs_finalize[OF in_flight] by (auto simp: finalize_protected_blobs_protocol)
  from intact0 generation have intact_expected: "intact (blob_store state) expected"
    by (simp add: safe_generation_intact_def)
  then obtain existing where
    existing: "repository_data_at (blob_store state) expected = Some existing"
    and existing_present: "reachable_blobs (blob_store state) existing \<subseteq> present_blobs (blob_store state)"
    by (auto simp: intact_def)
  from existing have existing_is: "existing_repository_data (blob_store state) expected = existing"
    by (simp add: existing_repository_data_def)
  have used: "stored_uuids (blob_store state) \<subseteq> used_uuids state"
    using generation_invariant_stored_uuids[OF assms(1)] .
  have "cleanup_blobs_removable state'"
    unfolding cleanup_blobs_removable_def
  proof (intro ballI)
    fix cleanup blob_name
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
    from cleanup state' succeeded have
      "cleanup \<in> add_cleanup
                   (cleanup_old_metadata_blobs
                        expected
                        new
                        (existing_repository_data (blob_store state) expected)
                        repository_data)
                   (cleanup_in_flight state)"
      by simp
    from add_cleanup_member[OF this] show
      "cleanup_blob blob_name \<and> blob_name \<notin> protected_blobs state'"
    proof
      assume old: "cleanup \<in> cleanup_in_flight state"
      from removable old member have kind: "cleanup_blob blob_name"
        and unprotected: "blob_name \<notin> protected_blobs state"
        by (auto simp: cleanup_blobs_removable_def)
      from superseded old member have below:
        "\<And>old_generation. blob_name = Index_generation_blob old_generation
           \<Longrightarrow> old_generation < expected"
        using generation by (auto simp: cleanup_blobs_superseded_def)
      have "blob_name \<notin> insert (Index_generation_blob new) (referenced_blobs repository_data)"
      proof
        assume "blob_name \<in> insert (Index_generation_blob new) (referenced_blobs repository_data)"
        then show False
        proof
          assume "blob_name = Index_generation_blob new"
          with below above show False by auto
        next
          assume "blob_name \<in> referenced_blobs repository_data"
          with written_unprotected unprotected show False by blast
        qed
      qed
      with kind protected' show ?thesis by blast
    next
      assume "cleanup = Delete_old_metadata_blobs
                           (cleanup_old_metadata_blobs
                                expected
                                new
                                (existing_repository_data (blob_store state) expected)
                                repository_data)"
      with member have listed: "blob_name \<in> cleanup_old_metadata_blobs
                                                expected
                                                new
                                                existing
                                                repository_data"
        using existing_is by simp
      then have kind: "cleanup_blob blob_name" by (rule cleanup_old_metadata_blobs_kind)
      have "blob_name \<notin> insert (Index_generation_blob new) (referenced_blobs repository_data)"
      proof (cases blob_name)
        case (Index_generation_blob old_generation)
        with listed above show ?thesis
          using cleanup_old_metadata_blobs_root_below referenced_blobs_not_root by fastforce
      next
        case (Shard_generation_blob index shard uuid)
        with listed cleanup_old_metadata_blobs_shard_generation(2)
        show ?thesis by auto
      qed (use kind in simp_all)
      with kind protected' show ?thesis by blast
    qed
  qed
  moreover have "cleanup_blobs_superseded state'"
    unfolding cleanup_blobs_superseded_def
  proof (intro ballI conjI allI impI)
    fix cleanup blob_name index shard uuid
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
      and name: "blob_name = Shard_generation_blob index shard uuid"
    from cleanup state' succeeded have
      "cleanup \<in> add_cleanup
                   (cleanup_old_metadata_blobs
                        expected
                        new
                        (existing_repository_data (blob_store state) expected)
                        repository_data)
                   (cleanup_in_flight state)"
      by simp
    from add_cleanup_member[OF this] show "uuid \<in> used_uuids state'"
    proof
      assume old: "cleanup \<in> cleanup_in_flight state"
      with superseded member name show ?thesis using state' by (auto simp: cleanup_blobs_superseded_def)
    next
      assume "cleanup = Delete_old_metadata_blobs
                           (cleanup_old_metadata_blobs
                                expected
                                new
                                (existing_repository_data (blob_store state) expected)
                                repository_data)"
      with member name have "Shard_generation_blob index shard uuid
                              \<in> cleanup_old_metadata_blobs expected new existing repository_data"
        using existing_is by simp
      from cleanup_old_metadata_blobs_shard_generation(1)[OF this]
      have "Shard_generation_blob index shard uuid \<in> referenced_blobs existing"
        by (auto simp: referenced_blobs_def shard_generation_blobs_def)
      then have "Shard_generation_blob index shard uuid \<in> present_blobs (blob_store state)"
        using existing_present by (auto simp: reachable_blobs_def blob_closure_def)
      then have "uuid \<in> stored_uuids (blob_store state)"
        by (auto simp: stored_uuids_def present_blobs_def)
      with used show ?thesis using state' by auto
    qed
  next
    fix cleanup blob_name old_generation
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
      and name: "blob_name = Index_generation_blob old_generation"
    from cleanup state' succeeded have
      "cleanup \<in> add_cleanup
                   (cleanup_old_metadata_blobs
                        expected
                        new
                        (existing_repository_data (blob_store state) expected)
                        repository_data)
                   (cleanup_in_flight state)"
      by simp
    from add_cleanup_member[OF this] show "old_generation < generation (repository_metadata state')"
    proof
      assume old: "cleanup \<in> cleanup_in_flight state"
      with superseded member name generation above
      show ?thesis
        using generation' by (fastforce simp: cleanup_blobs_superseded_def)
    next
      assume "cleanup = Delete_old_metadata_blobs
                           (cleanup_old_metadata_blobs
                                expected
                                new
                                (existing_repository_data (blob_store state) expected)
                                repository_data)"
      with member name have "Index_generation_blob old_generation
                              \<in> cleanup_old_metadata_blobs expected new existing repository_data"
        using existing_is by simp
      from cleanup_old_metadata_blobs_root_below[OF this]
      show ?thesis using generation' by simp
    qed
  qed
  ultimately show ?thesis by (simp add: protection_invariant_def)
qed

text \<open>
  One blob of a cleanup is deleted. The blob is of a kind no cleanup protects, and is not the
  root of the safe generation, so the data of the safe generation, which depends on that root
  only, is as before, and so is everything protected. The cleanup keeps its other blobs.
\<close>

lemma delete_old_metadata_blob_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "delete_old_metadata_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain outstanding blob_name response repository_store' where
    cleanup: "Delete_old_metadata_blobs outstanding \<in> cleanup_in_flight state"
    and member: "blob_name \<in> outstanding"
    and deleted: "(response, repository_store')
                  \<in> delete_blobs_ignoring_if_not_exists {blob_name} (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store        := repository_store',
      cleanup_in_flight := add_cleanup
                             (outstanding - {blob_name})
                             (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})
    \<rparr>"
    unfolding delete_old_metadata_blob_def by blast
  from assms(1) cleanup member have unprotected: "blob_name \<notin> protected_blobs state"
    by (auto simp: protection_invariant_def cleanup_blobs_removable_def)
  have store: "repository_store' = (blob_store state)(blob_name := None)"
    using delete_blobs_single[OF deleted] .
  have root: "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
              = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
    using unprotected protected_blobs_root[of state] store state' by auto
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (rule root)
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
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) have removable: "cleanup_blobs_removable state"
    and superseded: "cleanup_blobs_superseded state"
    by (simp_all add: protection_invariant_def)
  have "cleanup_blobs_removable state'"
    unfolding cleanup_blobs_removable_def
  proof (intro ballI)
    fix other blob
    assume other: "other \<in> cleanup_in_flight state'" and blob: "blob \<in> cleanup_outstanding other"
    from other state' have "other \<in> add_cleanup (outstanding - {blob_name})
                                         (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})"
      by simp
    from add_cleanup_member[OF this] blob show "cleanup_blob blob \<and> blob \<notin> protected_blobs state'"
    proof (elim disjE)
      assume "other \<in> cleanup_in_flight state - {Delete_old_metadata_blobs outstanding}"
      with removable blob show ?thesis using subset by (auto simp: cleanup_blobs_removable_def)
    next
      assume "other = Delete_old_metadata_blobs (outstanding - {blob_name})"
      with blob have "blob \<in> outstanding" by simp
      with removable cleanup show ?thesis using subset by (auto simp: cleanup_blobs_removable_def)
    qed
  qed
  moreover have "cleanup_blobs_superseded state'"
    unfolding cleanup_blobs_superseded_def
  proof (intro ballI conjI allI impI)
    fix other blob index shard uuid
    assume other: "other \<in> cleanup_in_flight state'" and blob: "blob \<in> cleanup_outstanding other"
      and name: "blob = Shard_generation_blob index shard uuid"
    from other state' have "other \<in> add_cleanup (outstanding - {blob_name})
                                         (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})"
      by simp
    from add_cleanup_member[OF this] show "uuid \<in> used_uuids state'"
    proof
      assume "other \<in> cleanup_in_flight state - {Delete_old_metadata_blobs outstanding}"
      with superseded blob name show ?thesis by (auto simp: cleanup_blobs_superseded_def state')
    next
      assume "other = Delete_old_metadata_blobs (outstanding - {blob_name})"
      with blob have "blob \<in> outstanding" by simp
      with superseded cleanup name show ?thesis by (auto simp: cleanup_blobs_superseded_def state')
    qed
  next
    fix other blob old_generation
    assume other: "other \<in> cleanup_in_flight state'" and blob: "blob \<in> cleanup_outstanding other"
      and name: "blob = Index_generation_blob old_generation"
    from other state' have "other \<in> add_cleanup (outstanding - {blob_name})
                                         (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})"
      by simp
    from add_cleanup_member[OF this] show "old_generation < generation (repository_metadata state')"
    proof
      assume "other \<in> cleanup_in_flight state - {Delete_old_metadata_blobs outstanding}"
      with superseded blob name show ?thesis by (auto simp: cleanup_blobs_superseded_def state')
    next
      assume "other = Delete_old_metadata_blobs (outstanding - {blob_name})"
      with blob have "blob \<in> outstanding" by simp
      with superseded cleanup name show ?thesis by (auto simp: cleanup_blobs_superseded_def state')
    qed
  qed
  ultimately show ?thesis by (simp add: protection_invariant_def)
qed

end
