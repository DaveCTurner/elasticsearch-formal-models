theory Protection_Write_Index_Gen
  imports Protection_Finalize
begin

section \<open>Protection under the rules of writeIndexGen\<close>

text \<open>
  The clauses of @{text protection_invariant} are preserved by the rules of the root-blob protocol other than the last.
\<close>

text \<open>
  The start of @{text writeIndexGen}: the data to write becomes the operation's. It is the existing
  data with the snapshot added, so its references are the existing data's, which are protected,
  the snapshot's own blobs, which are of kinds no cleanup lists, and the generations the shards
  reported, which the statuses protect.
\<close>

lemma start_write_index_gen_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "protection_invariant state"
    and "start_write_index_gen state state'"
  shows "protection_invariant state'"
proof -
  from assms(4) obtain snapshot generations expected existing metas where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            {})"
    and state': "state' = state\<lparr>
      in_flight := Some (Write_index_gen snapshot
                           (Set_pending_generation
                              (add_snapshot snapshot generations metas existing)
                              expected))
    \<rparr>"
    unfolding start_write_index_gen_def by blast
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  from assms(2) in_flight have operation:
    "in_progress_matches state snapshot generations"
    "repository_data_at (blob_store state) expected = Some existing"
    by (auto simp: integrity_invariant_def operation_integrity_def)
  then obtain statuses where
    statuses: "snapshots_in_progress state snapshot = Some statuses"
    and generations: "generations = success_generations statuses"
    by (auto simp: in_progress_matches_def)
  from operation(2) generation have existing_is:
    "existing_repository_data (blob_store state) (generation (repository_metadata state)) = existing"
    by (simp add: existing_repository_data_def)
  have shard_blobs: "snapshot_shard_blobs snapshot generations \<subseteq> protected_blobs state
                                                              \<union> {blob_name. \<not> cleanup_blob blob_name}"
  proof
    fix blob_name
    assume "blob_name \<in> snapshot_shard_blobs snapshot generations"
    then consider index shard where "blob_name = Shard_snapshot_blob index shard snapshot"
      | index shard uuid where "blob_name = Shard_generation_blob index shard uuid"
          "generations (index, shard) = Some (Shard_generation uuid)"
      by (auto simp: snapshot_shard_blobs_def)
    then show "blob_name \<in> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
    proof cases
      case 1
      then show ?thesis by simp
    next
      case 2
      with generations statuses have "blob_name \<in> status_generation_blobs statuses"
        by (auto simp: status_generation_blobs_def success_generations_def
            split: option.splits shard_snapshot_status.splits)
      moreover from statuses have "statuses \<in> ran (snapshots_in_progress state)"
        by (auto simp: ran_def)
      ultimately show ?thesis using protected_blobs_status by blast
    qed
  qed
  have subset: "protected_blobs state'
                \<subseteq> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (simp add: state')
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (simp add: state')
    show "shard_record_generation_blobs shard_record
          \<subseteq> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses
          \<subseteq> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation
          \<subseteq> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
      if "in_flight state' = Some operation" for operation
    proof -
      from that state' have operation_is: "operation = Write_index_gen snapshot
          (Set_pending_generation (add_snapshot snapshot generations metas existing) expected)"
        by simp
      have "finalize_protected_blobs operation
            \<subseteq> referenced_blobs (add_snapshot snapshot generations metas existing)"
        using operation_is by (simp add: finalize_protected_blobs_protocol)
      also have "\<dots> \<subseteq> referenced_blobs existing \<union> snapshot_metadata_blobs snapshot metas
                        \<union> snapshot_shard_blobs snapshot generations"
        by (rule referenced_blobs_add_snapshot)
      also have "\<dots> \<subseteq> protected_blobs state \<union> {blob_name. \<not> cleanup_blob blob_name}"
      proof -
        have "referenced_blobs existing \<subseteq> protected_blobs state"
          using protected_blobs_referenced[of state] existing_is by simp
        moreover have "snapshot_metadata_blobs snapshot metas \<subseteq> {blob_name. \<not> cleanup_blob blob_name}"
          by (auto simp: snapshot_metadata_blobs_def)
        ultimately show ?thesis using shard_blobs by blast
      qed
      finally show ?thesis .
    qed
  qed
  from assms(3) show ?thesis
  proof (rule protection_invariant_step)
    show "cleanup_in_flight state' = cleanup_in_flight state" by (simp add: state')
    show "used_uuids state \<subseteq> used_uuids state'" by (simp add: state')
    show "generation (repository_metadata state) \<le> generation (repository_metadata state')"
      by (simp add: state')
    show "\<not> cleanup_blob blob_name
          \<or> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                                \<and> uuid \<notin> used_uuids state)"
      if "blob_name \<in> protected_blobs state'" "blob_name \<notin> protected_blobs state" for blob_name
      using that subset by blast
  qed
qed

text \<open>
  A step of the root-blob protocol that changes the pending generation or writes a blob other than
  the safe generation's root blob, and moves the operation to a position whose data is the old
  one or none, keeps the cleanups protected.
\<close>

lemma protocol_move_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "in_flight state = Some (Write_index_gen snapshot position)"
    and "in_flight state' = None
         \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position')
                        \<and> set_option (operation_repository_data position')
                          \<subseteq> set_option (operation_repository_data position))"
    and "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
         = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
    and "generation (repository_metadata state') = generation (repository_metadata state)"
    and "shard_in_flight state' = shard_in_flight state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "cleanup_in_flight state' = cleanup_in_flight state"
    and "used_uuids state' = used_uuids state"
  shows "protection_invariant state'"
proof -
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (rule assms(4))
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (rule assms(5))
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF assms(6) that])
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF assms(7) that])
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
    proof -
      from assms(3) that obtain position' where
        operation_is: "operation = Write_index_gen snapshot position'"
        and data: "set_option (operation_repository_data position')
                   \<subseteq> set_option (operation_repository_data position)"
        by auto
      have "finalize_protected_blobs operation
            \<subseteq> finalize_protected_blobs (Write_index_gen snapshot position)"
        using data by (auto simp: operation_is finalize_protected_blobs_protocol)
      also have "\<dots> \<subseteq> protected_blobs state"
        by (rule protected_blobs_finalize[OF assms(2)])
      finally show ?thesis by simp
    qed
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (simp_all add: assms(5,8,9))
qed

lemma set_pending_generation_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "set_pending_generation state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_pending_generation repository_data expected))"
    and task: "(new, metadata') = set_pending_generation_task (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata := metadata',
      in_flight           := Some (Write_index_gen snapshot
                                     (Ensure_safe_generation_exists repository_data expected new))
    \<rparr>"
    unfolding set_pending_generation_def by blast
  from task have generation: "generation metadata' = generation (repository_metadata state)"
    by (simp add: set_pending_generation_task_def)
  show ?thesis
    by (rule protocol_move_preserves_protection_invariant[OF assms(1) in_flight])
      (use state' generation in simp_all)
qed

lemma ensure_safe_generation_exists_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "ensure_safe_generation_exists state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Ensure_safe_generation_exists
                                               repository_data
                                               expected
                                               new))"
    and step: "if expected = empty_repo_gen
          then state' = state\<lparr>
                 in_flight := Some (Write_index_gen snapshot
                                      (Write_index_blob repository_data expected new))
               \<rparr>
          else \<exists>exists repository_store'.
                 (exists, repository_store') \<in> blob_exists (Index_generation_blob expected) (blob_store state)
                 \<and> state' = state\<lparr>
                   blob_store := repository_store',
                   in_flight  := Some (Write_index_gen snapshot
                                         (if exists
                                          then Write_index_blob repository_data expected new
                                          else Mark_repo_corrupted expected))
                 \<rparr>"
    unfolding ensure_safe_generation_exists_def by blast
  show ?thesis
  proof (rule protocol_move_preserves_protection_invariant[OF assms(1) in_flight])
    from step show "in_flight state' = None
                    \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position')
                                   \<and> set_option (operation_repository_data position')
                                     \<subseteq> set_option (operation_repository_data
                                           (Ensure_safe_generation_exists
                                                repository_data
                                                expected
                                                new)))"
      by (auto split: if_splits)
    from step show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
         = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (auto dest: blob_exists_store split: if_splits)
    from step show "generation (repository_metadata state') = generation (repository_metadata state)"
      by (cases "expected = empty_repo_gen") auto
    from step show "shard_in_flight state' = shard_in_flight state"
      by (cases "expected = empty_repo_gen") auto
    from step show "snapshots_in_progress state' = snapshots_in_progress state"
      by (cases "expected = empty_repo_gen") auto
    from step show "cleanup_in_flight state' = cleanup_in_flight state"
      by (cases "expected = empty_repo_gen") auto
    from step show "used_uuids state' = used_uuids state"
      by (cases "expected = empty_repo_gen") auto
  qed
qed

lemma mark_repo_corrupted_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "mark_repo_corrupted state state'"
  shows "protection_invariant state'"
  using mark_repo_corrupted_impossible[OF assms] ..

text \<open>
  The write of the new root blob is at a generation above the safe one, so it leaves the safe
  generation's root alone. @{text "index.latest"} is not a blob any cleanup lists.
\<close>

lemma write_index_blob_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "protection_invariant state"
    and "write_index_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(3) obtain snapshot repository_data expected new response repository_store' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_blob repository_data expected new))"
    and written: "(response, repository_store') \<in> write_blob
                                                      True
                                                      (Index_generation_blob new)
                                                      (Repository_data_blob repository_data)
                                                      (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store               := repository_store',
      in_flight                := (case response of
                                     Write_succeeded \<Rightarrow>
                                       Some (Write_index_gen snapshot
                                               (Write_index_latest repository_data expected new))
                                   | Already_exists \<Rightarrow> None),
      index_blob_written_twice := (index_blob_written_twice state \<or> response = Already_exists),
      written_repository_data  := (case response of
                                    Write_succeeded \<Rightarrow>
                                      (written_repository_data state)(new \<mapsto> repository_data)
                                  | Already_exists \<Rightarrow> written_repository_data state)
    \<rparr>"
    unfolding write_index_blob_def by blast
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have generation: "generation (repository_metadata state) = expected"
    and above: "expected < new" by simp_all
  have store: "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
               = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
  proof -
    from written have "repository_store' = blob_store state
                       \<or> repository_store' = (blob_store state)
                            (Index_generation_blob new \<mapsto> Repository_data_blob repository_data)"
      by (auto simp: write_blob_def write_blob_effect_def split: if_splits)
    with above generation show ?thesis by (auto simp: state')
  qed
  show ?thesis
  proof (rule protocol_move_preserves_protection_invariant[OF assms(2) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position')
                         \<and> set_option (operation_repository_data position')
                           \<subseteq> set_option (operation_repository_data
                                 (Write_index_blob repository_data expected new)))"
      by (cases response) (simp_all add: state')
  qed (use store state' in simp_all)
qed

lemma write_index_latest_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "write_index_latest state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response repository_store' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_latest repository_data expected new))"
    and written: "(response, repository_store') \<in> write_blob
                                                      False
                                                      Index_latest_blob
                                                      (Index_latest_generation new)
                                                      (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store := repository_store',
      in_flight  := Some (Write_index_gen snapshot (Set_safe_generation repository_data expected new))
    \<rparr>"
    unfolding write_index_latest_def by blast
  have store: "repository_store' = (blob_store state)(Index_latest_blob \<mapsto> Index_latest_generation new)"
    using write_blob_overwrite[OF written] by simp
  show ?thesis
    by (rule protocol_move_preserves_protection_invariant[OF assms(1) in_flight])
      (use store state' in simp_all)
qed

end
