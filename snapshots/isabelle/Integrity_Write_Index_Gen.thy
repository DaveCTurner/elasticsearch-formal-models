theory Integrity_Write_Index_Gen
  imports Integrity_Finalize
begin

section \<open>Preservation of the integrity invariant by the root-blob protocol\<close>

subsection \<open>Preservation by the rules of @{text writeIndexGen}\<close>

text \<open>
  A step that only moves the master's record to a position of the root-blob protocol, with no
  change to the store, the cluster state of the snapshots or the safe generation, preserves every
  clause once the new position's clause holds.
\<close>

lemma protocol_move_integrity:
  assumes "integrity_invariant state"
    and "in_flight state' = Some (Write_index_gen snapshot position)"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "blob_store state' = blob_store state"
    and "finalized state' = finalized state"
    and "shard_in_flight state' = shard_in_flight state"
    and "generation (repository_metadata state') = generation (repository_metadata state)"
    and "blob_overwritten state' = blob_overwritten state"
    and "\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                    \<and> all_shards_succeeded statuses"
    and "protocol_integrity state position"
  shows "integrity_invariant state'"
proof -
  from assms(1) obtain
    intact0: "safe_generation_intact state"
    and corrupted0: "generation_not_corrupted state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  have operation': "operation_integrity state'"
    using assms(2,3,4,9,10)
    by (auto simp: operation_integrity_def protocol_integrity_def)
  have intact': "safe_generation_intact state'"
    using safe_generation_intact_cong[of state' state] intact0 assms(4,7) by simp
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 assms(7) by (simp add: generation_not_corrupted_def)
  have shard': "shard_snapshot_integrity state'"
    using shard_snapshot_integrity_cong[of state' state] shard0 assms(3,4,6) by simp
  have progress': "in_progress_integrity state'"
    using in_progress_integrity_cong[of state' state] progress0 assms(3,4,5) by simp
  have typed': "blobs_typed state'"
    using blobs_typed_cong[of state' state] typed0 assms(4) by simp
  have owned': "snapshot_blobs_owned state'"
    by (rule snapshot_blobs_owned_idle[OF owned0 assms(4,3,5,6)]) (simp add: assms(2))
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 assms(8) by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

lemma set_pending_generation_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "set_pending_generation state state'"
  shows "integrity_invariant state'"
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
    by (auto simp: set_pending_generation_def)
  from task have "generation metadata' = generation (repository_metadata state)"
    by (simp add: set_pending_generation_task_def)
  from assms(1) in_flight have old: "(\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                                                 \<and> all_shards_succeeded statuses)
                                     \<and> protocol_integrity state (Set_pending_generation repository_data expected)"
    by (auto simp: integrity_invariant_def operation_integrity_def)
  show ?thesis
    by (rule protocol_move_integrity[OF assms(1)])
      (use state' old task in \<open>auto simp: protocol_integrity_def set_pending_generation_task_def\<close>)
qed

text \<open>
  The existence check does not change the store. If the expected generation's blob is missing the
  operation moves to the detector with that fact recorded.
\<close>

lemma ensure_safe_generation_exists_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "ensure_safe_generation_exists state state'"
  shows "integrity_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Ensure_safe_generation_exists
                                               repository_data
                                               expected
                                               new))"
    by (auto simp: ensure_safe_generation_exists_def)
  from assms(1) in_flight have old: "(\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                                                 \<and> all_shards_succeeded statuses)
                                     \<and> protocol_integrity state (Ensure_safe_generation_exists
                                                                     repository_data
                                                                     expected
                                                                     new)"
    by (auto simp: integrity_invariant_def operation_integrity_def)
  from assms(2) in_flight obtain position' where
    in_flight': "in_flight state' = Some (Write_index_gen snapshot position')"
    and unchanged: "blob_store state' = blob_store state"
    "repository_metadata state' = repository_metadata state"
    "snapshots_in_progress state' = snapshots_in_progress state"
    "finalized state' = finalized state" "shard_in_flight state' = shard_in_flight state"
    "blob_overwritten state' = blob_overwritten state"
    and position': "position' = Write_index_blob repository_data expected new
                    \<or> (position' = Mark_repo_corrupted expected
                       \<and> expected \<noteq> empty_repo_gen
                       \<and> blob_store state (Index_generation_blob expected) = None)"
    by (auto simp: ensure_safe_generation_exists_def blob_exists_def split: if_splits)
  have "protocol_integrity state position'"
    using old position' by (auto simp: protocol_integrity_def)
  moreover have "protocol_integrity state' position' = protocol_integrity state position'"
    using unchanged(1) by (simp add: protocol_integrity_def)
  show ?thesis
    by (rule protocol_move_integrity[OF assms(1) in_flight'])
      (use unchanged old calculation in \<open>simp_all add: protocol_integrity_def\<close>)
qed

text \<open>
  The new @{type repository_data} references only present blobs: the old data's blobs are present
  because the safe generation is intact, the snapshot's metadata blobs have all been written, and
  every successful shard wrote complete shard blobs before it reported.
\<close>

lemma start_write_index_gen_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "start_write_index_gen state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot generations expected existing metas where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            {})"
    and state': "state' = state\<lparr>
      in_flight := Some (Write_index_gen snapshot
                           (Set_pending_generation (add_snapshot snapshot generations metas existing)
                              expected))
    \<rparr>"
    by (auto simp: start_write_index_gen_def)
  from assms(2) obtain
    intact0: "safe_generation_intact state"
    and operation0: "operation_integrity state"
    and progress0: "in_progress_integrity state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "in_progress_matches state snapshot generations
                                       \<and> repository_data_at (blob_store state) expected = Some existing
                                       \<and> snapshot_metadata_blobs snapshot metas \<subseteq> present_blobs (blob_store state)"
    by (simp add: operation_integrity_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  from old obtain statuses where
    entry: "snapshots_in_progress state snapshot = Some statuses"
    and succeeded: "all_shards_succeeded statuses"
    and generations: "generations = success_generations statuses"
    by (auto simp: in_progress_matches_def)
  have existing_present: "reachable_blobs (blob_store state) existing \<subseteq> present_blobs (blob_store state)"
    by (rule existing_data_reachable[OF intact0 generation]) (use old in blast)
  have shards: "\<And>index shard generation.
      generations (index, shard) = Some generation
      \<Longrightarrow> shard_snapshot_blob_ok (blob_store state) index shard snapshot
        \<and> (\<forall>uuid. generation = Shard_generation uuid
             \<longrightarrow> shard_generation_blob_ok (blob_store state) index shard uuid)"
  proof -
    fix index shard generation
    assume "generations (index, shard) = Some generation"
    with generations have "statuses (index, shard) = Some (Shard_success generation)"
      by (cases "statuses (index, shard)") (auto simp: success_generations_def split: shard_snapshot_status.splits)
    from progress0[unfolded in_progress_integrity_def, THEN conjunct2, THEN conjunct2, THEN conjunct2,
        rule_format, OF entry this]
    show "shard_snapshot_blob_ok (blob_store state) index shard snapshot
          \<and> (\<forall>uuid. generation = Shard_generation uuid
               \<longrightarrow> shard_generation_blob_ok (blob_store state) index shard uuid)" .
  qed
  have present: "reachable_blobs (blob_store state)
                   (add_snapshot snapshot generations metas existing)
                 \<subseteq> present_blobs (blob_store state)"
    by (rule reachable_blobs_add_snapshot[OF existing_present _ shards]) (use old in auto)
  have ex: "\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                       \<and> all_shards_succeeded statuses"
    using entry succeeded by blast
  have protocol: "protocol_integrity state (Set_pending_generation
                                              (add_snapshot snapshot generations metas existing)
                                              expected)"
    using present by (simp add: protocol_integrity_def)
  show ?thesis
    by (rule protocol_move_integrity[OF assms(2)])
      (use state' ex protocol in simp_all)
qed

text \<open>
  The corruption detector cannot fire: its position records the safe generation's blob missing,
  while the safe generation is intact.
\<close>

lemma mark_repo_corrupted_impossible:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "mark_repo_corrupted state state'"
  shows False
proof -
  from assms(3) obtain snapshot expected where
    in_flight: "in_flight state = Some (Write_index_gen snapshot (Mark_repo_corrupted expected))"
    by (auto simp: mark_repo_corrupted_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  from assms(2) in_flight have missing: "expected \<noteq> empty_repo_gen
                                         \<and> blob_store state (Index_generation_blob expected) = None"
    by (auto simp: integrity_invariant_def operation_integrity_def protocol_integrity_def)
  from assms(2) generation missing have "blob_store state (Index_generation_blob expected) \<noteq> None"
    by (metis integrity_invariantE intact_root_present safe_generation_intact_def)
  with missing show False by simp
qed

text \<open>
  The corruption detector cannot fire: its position records the safe generation's blob missing,
  while the safe generation is intact, and so has its root blob.
\<close>

lemma mark_repo_corrupted_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "mark_repo_corrupted state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot expected where
    in_flight: "in_flight state = Some (Write_index_gen snapshot (Mark_repo_corrupted expected))"
    by (auto simp: mark_repo_corrupted_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  from assms(2) in_flight have missing: "expected \<noteq> empty_repo_gen
                                         \<and> blob_store state (Index_generation_blob expected) = None"
    by (auto simp: integrity_invariant_def operation_integrity_def protocol_integrity_def)
  from assms(2) generation missing have "blob_store state (Index_generation_blob expected) \<noteq> None"
    by (metis integrity_invariantE intact_root_present safe_generation_intact_def)
  with missing have False by simp
  then show ?thesis ..
qed

text \<open>
  The write of the new root blob creates a blob that is absent, since the claimed generation is
  above every existing root blob. The blob holds the data whose blobs are all present.
\<close>

lemma write_index_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "write_index_blob state state'"
  shows "integrity_invariant state'"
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
                         Some (Write_index_gen snapshot (Write_index_latest
                                                             repository_data
                                                             expected
                                                             new))
                     | Already_exists \<Rightarrow> None),
      index_blob_written_twice := (index_blob_written_twice state
                                   \<or> response = Already_exists),
      written_repository_data  := (case response of
                                    Write_succeeded \<Rightarrow>
                                      (written_repository_data state)(new \<mapsto> repository_data)
                                  | Already_exists \<Rightarrow> written_repository_data state)
    \<rparr>"
    by (auto simp: write_index_blob_def)
  from generation_invariant_claim[OF assms(1) in_flight, of new]
  have "\<forall>blob_generation. blob_store state (Index_generation_blob blob_generation) \<noteq> None
          \<longrightarrow> blob_generation < new"
    by simp
  then have absent: "blob_store state (Index_generation_blob new) = None" by blast
  from write_blob_create_if_absent_missing[OF written absent]
  have response: "response = Write_succeeded"
    and store: "repository_store' = (blob_store state)(Index_generation_blob new \<mapsto>
      Repository_data_blob repository_data)"
    by simp_all
  from assms(2) obtain
    corrupted0: "generation_not_corrupted state"
    and operation0: "operation_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "(\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                                                   \<and> all_shards_succeeded statuses)
                                       \<and> protocol_integrity state (Write_index_blob
                                                                       repository_data
                                                                       expected
                                                                       new)"
    by (simp add: operation_integrity_def)
  have store': "blob_store state' = (blob_store state)(Index_generation_blob new \<mapsto>
      Repository_data_blob repository_data)"
    using state' store by simp
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store' absent store_extends_write by simp
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "finalized state' = finalized state" "shard_in_flight state' = shard_in_flight state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    "blob_overwritten state' = blob_overwritten state"
    using state' by simp_all
  have written_names: "\<And>name. blob_store state name = None \<Longrightarrow> blob_store state' name \<noteq> None
                         \<Longrightarrow> master_blob name"
    using store' by (auto split: if_splits)
  from master_write_integrity[OF assms(2) extends written_names unchanged(1,2,3,4)]
  have intact': "safe_generation_intact state'" and progress': "in_progress_integrity state'"
    and shard': "shard_snapshot_integrity state'" by simp_all
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 unchanged(4) by (simp add: generation_not_corrupted_def)
  have typed': "blobs_typed state'"
    using typed0 store' by (auto simp: blobs_typed_def content_fits_def split: if_splits)
  have operation': "operation_integrity state'"
  proof -
    from old have refs: "reachable_blobs (blob_store state) repository_data
                          \<subseteq> present_blobs (blob_store state)"
      by (simp add: protocol_integrity_def)
    from reachable_blobs_present_extends[OF extends refs]
    have refs': "reachable_blobs (blob_store state') repository_data
                  \<subseteq> present_blobs (blob_store state')" .
    have "protocol_integrity state' (Write_index_latest repository_data expected new)"
      using refs' store' by (simp add: protocol_integrity_def)
    then show ?thesis using state' response old unchanged(1)
      by (simp add: operation_integrity_def)
  qed
  have owned': "snapshot_blobs_owned state'"
  proof (rule snapshot_blobs_owned_step[OF owned0])
    fix blob_name snapshot'
    assume "blob_snapshot blob_name = Some snapshot'"
    then show "blob_store state' blob_name = blob_store state blob_name"
      using store' by (cases blob_name) auto
  next
    show "snapshots_in_progress state' = snapshots_in_progress state" using unchanged by simp
    show "finalized state' = finalized state" using unchanged by simp
    show "in_flight state' = None \<Longrightarrow> in_flight state = None" using state' response by simp
  next
    fix key operation
    assume "shard_in_flight state key = Some operation" "shard_snapshot_written operation"
    then show "\<exists>operation'. shard_in_flight state' key = Some operation'
                            \<and> shard_snapshot_target operation' = shard_snapshot_target operation
                            \<and> shard_snapshot_written operation'"
      using unchanged by simp
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 unchanged(5) by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

text \<open>
  The best-effort write of @{text "index.latest"} overwrites a blob that no snapshot references, so
  it keeps the store growing in the sense of @{const store_extends}.
\<close>

lemma write_index_latest_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "write_index_latest state state'"
  shows "integrity_invariant state'"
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
    by (auto simp: write_index_latest_def)
  from write_blob_overwrite[OF written]
  have store: "repository_store' = (blob_store state)(Index_latest_blob \<mapsto> Index_latest_generation new)"
    by simp
  from assms(1) obtain
    corrupted0: "generation_not_corrupted state"
    and operation0: "operation_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "(\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                                                   \<and> all_shards_succeeded statuses)
                                       \<and> protocol_integrity state (Write_index_latest
                                                                       repository_data
                                                                       expected
                                                                       new)"
    by (simp add: operation_integrity_def)
  have store': "blob_store state' = (blob_store state)(Index_latest_blob \<mapsto> Index_latest_generation new)"
    using state' store by simp
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store' store_extends_write_latest by simp
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "finalized state' = finalized state" "shard_in_flight state' = shard_in_flight state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    "blob_overwritten state' = blob_overwritten state"
    using state' by simp_all
  have written_names: "\<And>name. blob_store state name = None \<Longrightarrow> blob_store state' name \<noteq> None
                         \<Longrightarrow> master_blob name"
    using store' by (auto split: if_splits)
  from master_write_integrity[OF assms(1) extends written_names unchanged(1,2,3,4)]
  have intact': "safe_generation_intact state'" and progress': "in_progress_integrity state'"
    and shard': "shard_snapshot_integrity state'" by simp_all
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 unchanged(4) by (simp add: generation_not_corrupted_def)
  have typed': "blobs_typed state'"
    using typed0 store' by (auto simp: blobs_typed_def content_fits_def split: if_splits)
  have operation': "operation_integrity state'"
  proof -
    from old obtain refs: "reachable_blobs (blob_store state) repository_data
                            \<subseteq> present_blobs (blob_store state)"
      and root: "blob_store state (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
      by (auto simp: protocol_integrity_def)
    from reachable_blobs_present_extends[OF extends refs]
    have refs': "reachable_blobs (blob_store state') repository_data
                  \<subseteq> present_blobs (blob_store state')" .
    from root store' have root': "blob_store state' (Index_generation_blob new)
                                   = Some (Repository_data_blob repository_data)"
      by simp
    have "protocol_integrity state' (Set_safe_generation repository_data expected new)"
      using refs' root' by (simp add: protocol_integrity_def)
    then show ?thesis using state' old unchanged(1) by (simp add: operation_integrity_def)
  qed
  have owned': "snapshot_blobs_owned state'"
  proof (rule snapshot_blobs_owned_step[OF owned0])
    fix blob_name snapshot'
    assume "blob_snapshot blob_name = Some snapshot'"
    then show "blob_store state' blob_name = blob_store state blob_name"
      using store' by (cases blob_name) auto
  next
    show "snapshots_in_progress state' = snapshots_in_progress state" using unchanged by simp
    show "finalized state' = finalized state" using unchanged by simp
    show "in_flight state' = None \<Longrightarrow> in_flight state = None" using state' by simp
  next
    fix key operation
    assume "shard_in_flight state key = Some operation" "shard_snapshot_written operation"
    then show "\<exists>operation'. shard_in_flight state' key = Some operation'
                            \<and> shard_snapshot_target operation' = shard_snapshot_target operation
                            \<and> shard_snapshot_written operation'"
      using unchanged by simp
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 unchanged(5) by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

text \<open>
  When the last step of @{text writeIndexGen} runs, the finalizing snapshot is the only one in
  progress, and no shard snapshot is running: every shard of the snapshot has reported, and the
  report ends its record.
\<close>

lemma set_safe_generation_only_snapshot:
  assumes "integrity_invariant state"
    and "in_flight state = Some (Write_index_gen snapshot
                                   (Set_safe_generation repository_data expected new))"
  shows "\<And>other. snapshots_in_progress state other \<noteq> None \<Longrightarrow> other = snapshot"
    and "\<And>key. shard_in_flight state key = None"
proof -
  from assms(1) obtain
    shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and operation0: "operation_integrity state"
    by (rule integrity_invariantE)
  from operation0 assms(2) obtain statuses where
    entry: "snapshots_in_progress state snapshot = Some statuses"
    and succeeded_shards: "all_shards_succeeded statuses"
    by (auto simp: operation_integrity_def)
  from progress0 entry show one: "\<And>other. snapshots_in_progress state other \<noteq> None \<Longrightarrow> other = snapshot"
    by (auto simp: in_progress_integrity_def)
  fix key
  show "shard_in_flight state key = None"
  proof (cases "shard_in_flight state key")
    case (Some operation)
    obtain target_snapshot target_index target_shard where
      target: "shard_snapshot_target operation = (target_snapshot, target_index, target_shard)"
      by (cases "shard_snapshot_target operation") auto
    from shard_snapshot_integrity_pending_in_flight[OF shard0 Some target]
    obtain target_statuses previous where
      target_entry: "snapshots_in_progress state target_snapshot = Some target_statuses"
      and target_status: "target_statuses (target_index, target_shard) = Some (Shard_init previous)"
      by (auto simp: shard_pending_def)
    from one target_entry have "target_snapshot = snapshot" by simp
    with entry target_entry have "target_statuses = statuses" by simp
    with succeeded_shards target_status show ?thesis by (auto simp: all_shards_succeeded_def)
  qed simp
qed

text \<open>
  The final step makes the new generation the safe one, completes the snapshot and finalizes it.
  The new root blob holds data whose referenced blobs are present, so the new generation is
  intact. The snapshot was the only one in progress, so afterwards none is, and the snapshots whose
  blobs exist are all finalized.
\<close>

lemma set_safe_generation_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "set_safe_generation state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot repository_data expected new succeeded metadata' cleanups where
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
      cleanup_in_flight        := cleanups
    \<rparr>"
    by (auto simp: set_safe_generation_def)
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have generation: "generation (repository_metadata state) = expected"
    and pending: "pending_generation (repository_metadata state) = new" by simp_all
  from assms(1) have at_least: "empty_repo_gen \<le> pending_generation (repository_metadata state)"
    by (simp add: generation_invariant_def pending_at_least_empty_def)
  from task generation pending have succeeded: "succeeded"
    and metadata': "metadata' = \<lparr>generation = new, pending_generation = new\<rparr>"
    by (simp_all add: set_safe_generation_task_def)
  from assms(2) obtain
    intact0: "safe_generation_intact state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    and operation0: "operation_integrity state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "(\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                                                   \<and> all_shards_succeeded statuses)
                                       \<and> protocol_integrity state (Set_safe_generation
                                                                       repository_data
                                                                       expected
                                                                       new)"
    by (simp add: operation_integrity_def)
  then obtain statuses where
    entry: "snapshots_in_progress state snapshot = Some statuses"
    and succeeded_shards: "all_shards_succeeded statuses"
    and refs: "reachable_blobs (blob_store state) repository_data \<subseteq> present_blobs (blob_store state)"
    and root: "blob_store state (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
    by (auto simp: protocol_integrity_def)
  from progress0 entry have one: "\<And>other. snapshots_in_progress state other \<noteq> None \<Longrightarrow> other = snapshot"
    by (auto simp: in_progress_integrity_def)
  have none': "\<And>other. snapshots_in_progress state' other = None"
  proof -
    fix other
    show "snapshots_in_progress state' other = None"
    proof (cases "other = snapshot")
      case True
      with state' succeeded show ?thesis by (simp add: complete_snapshot_task_def)
    next
      case False
      with one have "snapshots_in_progress state other = None" by blast
      with state' succeeded False show ?thesis by (simp add: complete_snapshot_task_def)
    qed
  qed
  have no_shard: "\<And>key. shard_in_flight state key = None"
  proof -
    fix key
    show "shard_in_flight state key = None"
    proof (cases "shard_in_flight state key")
      case (Some operation)
      obtain target_snapshot target_index target_shard where
        target: "shard_snapshot_target operation = (target_snapshot, target_index, target_shard)"
        by (cases "shard_snapshot_target operation") auto
      from shard_snapshot_integrity_pending_in_flight[OF shard0 Some target]
      obtain target_statuses previous where
        target_entry: "snapshots_in_progress state target_snapshot = Some target_statuses"
        and target_status: "target_statuses (target_index, target_shard) = Some (Shard_init previous)"
        by (auto simp: shard_pending_def)
      from one target_entry have "target_snapshot = snapshot" by simp
      with entry target_entry have "target_statuses = statuses" by simp
      with succeeded_shards target_status show ?thesis by (auto simp: all_shards_succeeded_def)
    qed simp
  qed
  have unchanged: "blob_store state' = blob_store state" "shard_in_flight state' = shard_in_flight state"
    "blob_overwritten state' = blob_overwritten state"
    using state' by simp_all
  have generation': "generation (repository_metadata state') = new"
    using state' metadata' by simp
  have intact': "safe_generation_intact state'"
  proof (cases "new = empty_repo_gen")
    case True
    then show ?thesis using generation' unchanged by (simp add: safe_generation_intact_def intact_empty_repo_gen)
  next
    case False
    with root have "repository_data_at (blob_store state) new = Some repository_data"
      by (simp add: repository_data_at_def)
    with refs show ?thesis
      using generation' unchanged by (auto simp: safe_generation_intact_def intact_def)
  qed
  have corrupted': "generation_not_corrupted state'"
    using generation' at_least pending
    by (simp add: generation_not_corrupted_def corrupted_repo_gen_def empty_repo_gen_def)
  have operation': "operation_integrity state'"
    using state' by (simp add: operation_integrity_def)
  have shard': "shard_snapshot_integrity state'"
    using state' no_shard by (simp add: shard_snapshot_integrity_def)
  have progress': "in_progress_integrity state'"
    using none' by (simp add: in_progress_integrity_def)
  have typed': "blobs_typed state'"
    using blobs_typed_cong[of state' state] typed0 unchanged by simp
  have owned': "snapshot_blobs_owned state'"
  proof -
    from owned0 have
      part1: "\<forall>blob_name named. blob_store state blob_name \<noteq> None
          \<longrightarrow> blob_snapshot blob_name = Some named
          \<longrightarrow> named \<in> finalized state \<or> snapshots_in_progress state named \<noteq> None"
      and part2: "\<forall>index shard named.
          blob_store state (Shard_snapshot_blob index shard named) \<noteq> None
          \<longrightarrow> named \<in> finalized state
            \<or> (\<exists>statuses reported. snapshots_in_progress state named = Some statuses
                                   \<and> statuses (index, shard) = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state (index, shard) = Some operation
                           \<and> shard_snapshot_target operation = (named, index, shard)
                           \<and> shard_snapshot_written operation)"
      by (simp_all add: snapshot_blobs_owned_def)
    have fin: "finalized state' = insert snapshot (finalized state)"
      using state' succeeded by simp
    have part1': "\<forall>blob_name named. blob_store state' blob_name \<noteq> None
          \<longrightarrow> blob_snapshot blob_name = Some named
          \<longrightarrow> named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
    proof (intro allI impI)
      fix blob_name named
      assume "blob_store state' blob_name \<noteq> None" "blob_snapshot blob_name = Some named"
      with unchanged(1) have "blob_store state blob_name \<noteq> None" by simp
      from part1[rule_format, OF this \<open>blob_snapshot blob_name = Some named\<close>]
      show "named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
      proof
        assume "named \<in> finalized state"
        then show ?thesis using fin by simp
      next
        assume "snapshots_in_progress state named \<noteq> None"
        then have "named = snapshot" by (rule one)
        then show ?thesis using fin by simp
      qed
    qed
    have part2': "\<forall>index shard named.
          blob_store state' (Shard_snapshot_blob index shard named) \<noteq> None
          \<longrightarrow> named \<in> finalized state'
            \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                   \<and> statuses (index, shard) = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state' (index, shard) = Some operation
                           \<and> shard_snapshot_target operation = (named, index, shard)
                           \<and> shard_snapshot_written operation)"
    proof (intro allI impI)
      fix index shard named
      assume "blob_store state' (Shard_snapshot_blob index shard named) \<noteq> None"
      with unchanged(1) have "blob_store state (Shard_snapshot_blob index shard named) \<noteq> None"
        by simp
      from part2[rule_format, OF this] show
        "named \<in> finalized state'
         \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                \<and> statuses (index, shard) = Some (Shard_success reported))
         \<or> (\<exists>operation. shard_in_flight state' (index, shard) = Some operation
                        \<and> shard_snapshot_target operation = (named, index, shard)
                        \<and> shard_snapshot_written operation)"
        using one fin no_shard by (auto simp: unchanged(2))
    qed
    have part3': "in_flight state' = None
          \<longrightarrow> (\<forall>snapshot'. snapshots_in_progress state' snapshot' \<noteq> None
                \<longrightarrow> blob_store state' (Snapshot_info_blob snapshot') = None
                  \<and> blob_store state' (Global_metadata_blob snapshot') = None)"
      using none' by simp
    from part1' part2' part3' show ?thesis by (simp add: snapshot_blobs_owned_def)
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 unchanged(3) by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

end
