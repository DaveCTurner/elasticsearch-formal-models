theory Repository_Data_Consistency
  imports Restore_Step
begin

section \<open>Internal consistency of the repository data\<close>

text \<open>
  The parts of a @{type repository_data} agree with each other: the shards a snapshot records are
  the shards of the shard generations, and the index metadata blobs are the snapshots' own. The
  Java derives these relations from the data's construction (@{text RepositoryData.addSnapshot}),
  and this family shows that every root blob the model writes has them, which later families rely
  on: a shard that no snapshot records has no shard generation, so no snapshot can have listed
  files in its blob.
\<close>

subsection \<open>The definition\<close>

text \<open>
  A @{type repository_data} is consistent when:

  \<^item> every shard a snapshot records has an entry in the shard generations;
  \<^item> every shard in the shard generations is recorded by some snapshot (the shard generations
    cover exactly the shards of the snapshots, since no snapshot is deleted);
  \<^item> every index of a snapshot, that is every index of a shard it records, has an index metadata
    blob entry for the snapshot;
  \<^item> every index metadata blob entry is for a snapshot of the data and an index of one of its
    recorded shards;
  \<^item> distinct snapshots have distinct names. Snapshot ids are unique because the model keeps them
    in a set, and the Java also keeps snapshot names unique
    (@{text SnapshotNameAlreadyInUseException}).
\<close>

definition repository_data_consistent :: "repository_data \<Rightarrow> bool"
  where "repository_data_consistent repository_data =
    ((\<forall>snapshot \<in> snapshots repository_data. \<forall>index shard.
        (index, shard) \<in> snapshot_shards repository_data snapshot
        \<longrightarrow> shard_generations repository_data index shard \<noteq> None)
     \<and> (\<forall>index shard current.
          shard_generations repository_data index shard = Some current
          \<longrightarrow> (\<exists>snapshot \<in> snapshots repository_data.
                 (index, shard) \<in> snapshot_shards repository_data snapshot))
     \<and> (\<forall>snapshot \<in> snapshots repository_data. \<forall>index shard.
          (index, shard) \<in> snapshot_shards repository_data snapshot
          \<longrightarrow> index_meta_data_generations repository_data snapshot index \<noteq> None)
     \<and> (\<forall>snapshot index uuid.
          index_meta_data_generations repository_data snapshot index = Some uuid
          \<longrightarrow> snapshot \<in> snapshots repository_data
            \<and> (\<exists>shard. (index, shard) \<in> snapshot_shards repository_data snapshot))
     \<and> inj_on snapshot_name_of (snapshots repository_data))"

lemma empty_repository_data_consistent: "repository_data_consistent empty_repository_data"
  by (simp add: repository_data_consistent_def empty_repository_data_def)

subsection \<open>Adding a snapshot\<close>

text \<open>
  @{const add_snapshot} gives consistent data by construction, provided the snapshot is new and the
  index metadata blobs are those of the indices of the snapshot's successful shards, which is what
  the finalize chooses. The snapshot's name must be new as well, which the start of the snapshot
  checked.
\<close>

lemma add_snapshot_names_distinct:
  assumes "inj_on snapshot_name_of (snapshots repository_data)"
    and "snapshot_name_of snapshot \<notin> snapshot_name_of ` snapshots repository_data"
  shows "inj_on snapshot_name_of (snapshots (add_snapshot snapshot generations metas repository_data))"
proof -
  from assms(2) have "snapshot \<notin> snapshots repository_data" by blast
  with assms show ?thesis by (simp add: add_snapshot_def inj_on_insert)
qed

lemma add_snapshot_consistent:
  assumes "repository_data_consistent repository_data"
    and "snapshot \<notin> snapshots repository_data"
    and "snapshot_name_of snapshot \<notin> snapshot_name_of ` snapshots repository_data"
    and "\<forall>index. (metas index \<noteq> None) = (\<exists>shard. generations (index, shard) \<noteq> None)"
  shows "repository_data_consistent (add_snapshot snapshot generations metas repository_data)"
proof -
  from assms(1) have
    shards_have_generations:
      "\<And>other index shard. other \<in> snapshots repository_data
         \<Longrightarrow> (index, shard) \<in> snapshot_shards repository_data other
         \<Longrightarrow> shard_generations repository_data index shard \<noteq> None"
    and generations_are_recorded:
      "\<And>index shard current. shard_generations repository_data index shard = Some current
         \<Longrightarrow> \<exists>other \<in> snapshots repository_data.
               (index, shard) \<in> snapshot_shards repository_data other"
    and shards_have_metadata:
      "\<And>other index shard. other \<in> snapshots repository_data
         \<Longrightarrow> (index, shard) \<in> snapshot_shards repository_data other
         \<Longrightarrow> index_meta_data_generations repository_data other index \<noteq> None"
    and metadata_is_recorded:
      "\<And>other index uuid. index_meta_data_generations repository_data other index = Some uuid
         \<Longrightarrow> other \<in> snapshots repository_data
           \<and> (\<exists>shard. (index, shard) \<in> snapshot_shards repository_data other)"
    unfolding repository_data_consistent_def by blast+
  from assms(1) have names_distinct: "inj_on snapshot_name_of (snapshots repository_data)"
    unfolding repository_data_consistent_def by blast
  note metas_match = assms(4)
  show ?thesis
    unfolding repository_data_consistent_def
  proof (intro conjI allI impI ballI)
    fix other index shard
    assume "other \<in> snapshots (add_snapshot snapshot generations metas repository_data)"
      and "(index, shard) \<in> snapshot_shards
                              (add_snapshot snapshot generations metas repository_data) other"
    then show "shard_generations
                   (add_snapshot snapshot generations metas repository_data)
                   index
                   shard
               \<noteq> None"
      using shards_have_generations assms(2)
      by (cases "other = snapshot") (auto simp: add_snapshot_def split: option.splits)
  next
    fix index shard current
    assume "shard_generations (add_snapshot snapshot generations metas repository_data) index shard
            = Some current"
    show "\<exists>other \<in> snapshots (add_snapshot snapshot generations metas repository_data).
                 (index, shard) \<in> snapshot_shards
                                      (add_snapshot snapshot generations metas repository_data) other"
    proof (cases "generations (index, shard)")
      case None
      with \<open>shard_generations (add_snapshot snapshot generations metas repository_data) index shard
              = Some current\<close>
      have "shard_generations repository_data index shard = Some current"
        by (simp add: add_snapshot_def)
      from generations_are_recorded[OF this] obtain other where
        "other \<in> snapshots repository_data"
        "(index, shard) \<in> snapshot_shards repository_data other"
        by blast
      with assms(2) None show ?thesis
        by (intro bexI[of _ other]) (auto simp: add_snapshot_def)
    next
      case (Some reported)
      then show ?thesis
        by (intro bexI[of _ snapshot]) (auto simp: add_snapshot_def)
    qed
  next
    fix other index shard
    assume "other \<in> snapshots (add_snapshot snapshot generations metas repository_data)"
      and "(index, shard) \<in> snapshot_shards
                              (add_snapshot snapshot generations metas repository_data) other"
    then show "index_meta_data_generations
                   (add_snapshot snapshot generations metas repository_data)
                   other
                   index \<noteq> None"
      using shards_have_metadata metas_match assms(2)
      by (cases "other = snapshot") (auto simp: add_snapshot_def)
  next
    fix other index uuid
    assume "index_meta_data_generations
                (add_snapshot snapshot generations metas repository_data)
                other
                index
            =
             Some uuid"
    then show "other \<in> snapshots (add_snapshot snapshot generations metas repository_data)"
      using metadata_is_recorded metas_match
      by (cases "other = snapshot") (auto simp: add_snapshot_def)
  next
    fix other index uuid
    assume "index_meta_data_generations
                (add_snapshot snapshot generations metas repository_data)
                other
                index
            =
             Some uuid"
    then show "\<exists>shard. (index, shard) \<in> snapshot_shards
                                   (add_snapshot snapshot generations metas repository_data) other"
      using metadata_is_recorded metas_match[THEN spec, of index]
      by (cases "other = snapshot") (auto simp: add_snapshot_def)
  next
    show "inj_on snapshot_name_of (snapshots (add_snapshot
                                                  snapshot
                                                  generations
                                                  metas
                                                  repository_data))"
      by (rule add_snapshot_names_distinct[OF names_distinct assms(3)])
  qed
qed

subsection \<open>The clauses\<close>

text \<open>
  Every @{type repository_data} that a root blob has been written with is consistent, the pending
  generation included. This is the clause that covers the data of every written generation, not
  only the safe one: it uses the ghost history of the root blobs.
\<close>

definition written_data_consistent :: "system_state \<Rightarrow> bool"
  where "written_data_consistent state =
    (\<forall>root_generation repository_data.
       written_repository_data state root_generation = Some repository_data
       \<longrightarrow> repository_data_consistent repository_data)"

text \<open>
  What the finalize in flight carries. Until the root-blob protocol starts, the index metadata
  blobs it chose are those of the indices of the snapshot's shards, which is what makes the data
  it builds consistent. Once the protocol has started, the data it is writing is consistent.
\<close>

primrec finalize_data_consistent :: "finalize_snapshot \<Rightarrow> bool"
  where "finalize_data_consistent (Get_repository_data snapshot generations expected) = True"
  | "finalize_data_consistent (Write_metadata_blobs
                                   snapshot
                                   generations
                                   expected
                                   existing
                                   metas
                                   outstanding)
     =
      (\<forall>index. (metas index \<noteq> None) = (\<exists>shard. generations (index, shard) \<noteq> None))"
  | "finalize_data_consistent (Write_index_gen snapshot protocol) =
    (\<forall>repository_data. operation_repository_data protocol = Some repository_data
       \<longrightarrow> repository_data_consistent repository_data)"

definition operation_data_consistent :: "system_state \<Rightarrow> bool"
  where "operation_data_consistent state =
    (\<forall>operation. in_flight state = Some operation \<longrightarrow> finalize_data_consistent operation)"

definition data_consistency_invariant :: "system_state \<Rightarrow> bool"
  where "data_consistency_invariant state =
    (written_data_consistent state \<and> operation_data_consistent state)"

lemma data_consistency_invariant_initial:
  "initial_state state \<Longrightarrow> data_consistency_invariant state"
  by (simp add: initial_state_def data_consistency_invariant_def written_data_consistent_def
      operation_data_consistent_def)

subsection \<open>Preservation by the rules\<close>

text \<open>
  A step that leaves the history of the root blobs and the finalize in flight as they were preserves
  both clauses, because neither reads anything else.
\<close>

lemma data_consistency_frame:
  assumes "data_consistency_invariant state"
    and "written_repository_data state' = written_repository_data state"
    and "in_flight state' = in_flight state"
  shows "data_consistency_invariant state'"
  using assms
  by (simp add: data_consistency_invariant_def written_data_consistent_def
      operation_data_consistent_def)

lemma start_snapshot_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "start_snapshot state state'"
  shows "data_consistency_invariant state'"
  by (rule data_consistency_frame[OF assms(1)]) (use assms(2) in \<open>auto simp: start_snapshot_def\<close>)

lemma start_snapshot_shard_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "start_snapshot_shard state state'"
  shows "data_consistency_invariant state'"
  by (rule data_consistency_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: start_snapshot_shard_def\<close>)

lemma read_shard_generation_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "read_shard_generation state state'"
  shows "data_consistency_invariant state'"
  by (rule data_consistency_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: read_shard_generation_def\<close>)

lemma write_shard_generation_blob_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "write_shard_generation_blob state state'"
  shows "data_consistency_invariant state'"
  by (rule data_consistency_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_shard_generation_blob_def\<close>)

lemma write_data_blob_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "write_data_blob state state'"
  shows "data_consistency_invariant state'"
  by (rule data_consistency_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_data_blob_def\<close>)

lemma write_shard_snapshot_blob_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "write_shard_snapshot_blob state state'"
  shows "data_consistency_invariant state'"
  by (rule data_consistency_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_shard_snapshot_blob_def\<close>)

lemma report_shard_generation_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "report_shard_generation state state'"
  shows "data_consistency_invariant state'"
  by (rule data_consistency_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: report_shard_generation_def\<close>)

lemma start_finalize_snapshot_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "start_finalize_snapshot state state'"
  shows "data_consistency_invariant state'"
proof -
  from assms(2) obtain snapshot statuses where
    state': "state' = state\<lparr>
      in_flight := Some (Get_repository_data
                             snapshot
                             (success_generations statuses)
                             (generation (repository_metadata state)))
    \<rparr>"
    by (auto simp: start_finalize_snapshot_def)
  with assms(1) show ?thesis
    by (simp add: data_consistency_invariant_def written_data_consistent_def
        operation_data_consistent_def)
qed

text \<open>
  The index metadata blobs the finalize chooses are those of the indices of the shards that
  reported.
\<close>

lemma get_repository_data_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "get_repository_data state state'"
  shows "data_consistency_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected existing metas repository_store' where
    metas: "\<forall>index. (metas index \<noteq> None) = (\<exists>shard. generations (index, shard) \<noteq> None)"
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
    by (auto simp: get_repository_data_def)
  with assms(1) show ?thesis
    by (simp add: data_consistency_invariant_def written_data_consistent_def
        operation_data_consistent_def)
qed

lemma write_metadata_blob_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "write_metadata_blob state state'"
  shows "data_consistency_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected existing metas outstanding blob_name
      response repository_store' where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            outstanding)"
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
    by (auto simp: write_metadata_blob_def)
  with assms(1) show ?thesis
    by (simp add: data_consistency_invariant_def written_data_consistent_def
        operation_data_consistent_def)
qed

text \<open>
  The data at the expected generation, which is the data of the safe generation, is consistent: it
  is the empty data or the data a root blob was written with.
\<close>

lemma existing_data_consistent:
  assumes "written_data_consistent state"
    and "index_blobs_recorded state"
    and "repository_data_at (blob_store state) root_generation = Some existing"
  shows "repository_data_consistent existing"
proof (cases "root_generation = empty_repo_gen")
  case True
  with assms(3) show ?thesis
    by (simp add: repository_data_at_def empty_repository_data_consistent)
next
  case False
  with assms(3) obtain stored where
    "blob_store state (Index_generation_blob root_generation) = Some (Repository_data_blob stored)"
    "stored = existing"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  then have "written_repository_data state root_generation = Some existing"
    using assms(2) by (auto simp: index_blobs_recorded_def)
  with assms(1) show ?thesis by (auto simp: written_data_consistent_def)
qed

text \<open>
  The data the protocol starts with is the existing data with the finalizing snapshot added. The
  existing data is consistent, the snapshot is in progress and so not in it, and the metadata
  blobs are those of the snapshot's indices, so @{thm add_snapshot_consistent} applies.
\<close>

lemma start_write_index_gen_preserves_data_consistency:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "restore_invariant state"
    and "data_consistency_invariant state"
    and "start_write_index_gen state state'"
  shows "data_consistency_invariant state'"
proof -
  from assms(5) obtain snapshot generations expected existing metas where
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
    by (auto simp: start_write_index_gen_def)
  from assms(4) have written: "written_data_consistent state"
    and operation: "operation_data_consistent state"
    by (simp_all add: data_consistency_invariant_def)
  from operation in_flight have metas: "\<forall>index. (metas index \<noteq> None)
                                          = (\<exists>shard. generations (index, shard) \<noteq> None)"
    by (simp add: operation_data_consistent_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have safe: "generation (repository_metadata state) = expected" by simp
  from assms(2) in_flight have
    progress: "in_progress_matches state snapshot generations"
    and read: "repository_data_at (blob_store state) expected = Some existing"
    by (auto simp: integrity_invariant_def operation_integrity_def)
  from progress obtain statuses where "snapshots_in_progress state snapshot = Some statuses"
    by (auto simp: in_progress_matches_def)
  with assms(3) read safe have name: "snapshot_name_of snapshot \<notin> snapshot_name_of ` snapshots existing"
    by (auto simp: restore_invariant_def in_progress_not_in_repository_def)
  then have new: "snapshot \<notin> snapshots existing" by blast
  from assms(3) have "index_blobs_recorded state"
    by (simp add: restore_invariant_def finalization_history_def)
  from existing_data_consistent[OF written this read]
  have "repository_data_consistent existing" .
  from add_snapshot_consistent[OF this new name metas]
  have "repository_data_consistent (add_snapshot snapshot generations metas existing)" .
  with assms(4) state' show ?thesis
    by (simp add: data_consistency_invariant_def written_data_consistent_def
        operation_data_consistent_def)
qed

lemma set_pending_generation_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "set_pending_generation state state'"
  shows "data_consistency_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_pending_generation repository_data expected))"
    and state': "state' = state\<lparr>
      repository_metadata := metadata',
      in_flight           := Some (Write_index_gen snapshot
                                     (Ensure_safe_generation_exists repository_data expected new))
    \<rparr>"
    by (auto simp: set_pending_generation_def)
  with assms(1) show ?thesis
    by (simp add: data_consistency_invariant_def written_data_consistent_def
        operation_data_consistent_def)
qed

lemma ensure_safe_generation_exists_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "ensure_safe_generation_exists state state'"
  shows "data_consistency_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Ensure_safe_generation_exists
                                               repository_data
                                               expected
                                               new))"
    by (auto simp: ensure_safe_generation_exists_def)
  from assms(1) in_flight have consistent: "repository_data_consistent repository_data"
    by (simp add: data_consistency_invariant_def operation_data_consistent_def)
  from assms(2) in_flight consistent show ?thesis
    using assms(1)
    by (auto simp: ensure_safe_generation_exists_def data_consistency_invariant_def
        written_data_consistent_def operation_data_consistent_def split: if_splits)
qed

lemma mark_repo_corrupted_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "mark_repo_corrupted state state'"
  shows "data_consistency_invariant state'"
  using assms
  by (auto simp: mark_repo_corrupted_def data_consistency_invariant_def written_data_consistent_def
      operation_data_consistent_def)

text \<open>
  The write of the root blob is the one step that adds to the history. The data it records is the
  data of the finalize in flight, which is consistent.
\<close>

lemma write_index_blob_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "write_index_blob state state'"
  shows "data_consistency_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response repository_store' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_blob repository_data expected new))"
    and state': "state' = state\<lparr>
      blob_store               := repository_store',
      in_flight                := (case response of
                                     Write_succeeded \<Rightarrow>
                                       Some (Write_index_gen snapshot
                                               (Set_safe_generation repository_data expected new))
                                   | Already_exists \<Rightarrow> None),
      index_blob_written_twice := (index_blob_written_twice state \<or> response = Already_exists),
      written_repository_data  := (case response of
                                     Write_succeeded \<Rightarrow>
                                       (written_repository_data state)(new \<mapsto> repository_data)
                                   | Already_exists \<Rightarrow> written_repository_data state)
    \<rparr>"
    by (auto simp: write_index_blob_def)
  from assms(1) in_flight have consistent: "repository_data_consistent repository_data"
    by (simp add: data_consistency_invariant_def operation_data_consistent_def)
  show ?thesis
    using assms(1) consistent state'
    by (cases response)
      (auto simp: data_consistency_invariant_def written_data_consistent_def
        operation_data_consistent_def)
qed

lemma set_safe_generation_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "set_safe_generation state state'"
  shows "data_consistency_invariant state'"
  using assms
  by (auto simp: set_safe_generation_def data_consistency_invariant_def
      written_data_consistent_def operation_data_consistent_def)

lemma delete_old_metadata_blob_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "delete_old_metadata_blob state state'"
  shows "data_consistency_invariant state'"
  by (rule data_consistency_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: delete_old_metadata_blob_def\<close>)

lemma restore_step_preserves_data_consistency:
  assumes "data_consistency_invariant state"
    and "restore_step state state'"
  shows "data_consistency_invariant state'"
  by (rule data_consistency_frame[OF assms(1)])
    (simp_all add: restore_step_fields[OF assms(2)])

theorem system_step_preserves_data_consistency:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "restore_invariant state"
    and "data_consistency_invariant state"
    and "system_step state state'"
  shows "data_consistency_invariant state'"
  using assms(5) unfolding system_step_def
  by (blast intro:
      start_snapshot_preserves_data_consistency[OF assms(4)]
      start_snapshot_shard_preserves_data_consistency[OF assms(4)]
      read_shard_generation_preserves_data_consistency[OF assms(4)]
      write_shard_generation_blob_preserves_data_consistency[OF assms(4)]
      write_data_blob_preserves_data_consistency[OF assms(4)]
      write_shard_snapshot_blob_preserves_data_consistency[OF assms(4)]
      report_shard_generation_preserves_data_consistency[OF assms(4)]
      start_finalize_snapshot_preserves_data_consistency[OF assms(4)]
      get_repository_data_preserves_data_consistency[OF assms(4)]
      write_metadata_blob_preserves_data_consistency[OF assms(4)]
      start_write_index_gen_preserves_data_consistency[OF assms(1,2,3,4)]
      set_pending_generation_preserves_data_consistency[OF assms(4)]
      ensure_safe_generation_exists_preserves_data_consistency[OF assms(4)]
      mark_repo_corrupted_preserves_data_consistency[OF assms(4)]
      write_index_blob_preserves_data_consistency[OF assms(4)]
      set_safe_generation_preserves_data_consistency[OF assms(4)]
      delete_old_metadata_blob_preserves_data_consistency[OF assms(4)]
      restore_step_preserves_data_consistency[OF assms(4)])

subsection \<open>The data of the safe generation\<close>

text \<open>
  The data of the safe generation, in particular, is consistent, which the next families use.
\<close>

lemma safe_data_consistent:
  assumes "data_consistency_invariant state"
    and "restore_invariant state"
    and "repository_data_at (blob_store state) root_generation = Some repository_data"
  shows "repository_data_consistent repository_data"
proof -
  from assms(2) have recorded: "index_blobs_recorded state"
    by (simp add: restore_invariant_def finalization_history_def)
  from assms(1) have written: "written_data_consistent state"
    by (simp add: data_consistency_invariant_def)
  from existing_data_consistent[OF written recorded assms(3)]
  show ?thesis .
qed

end
