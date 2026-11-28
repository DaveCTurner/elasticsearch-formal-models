theory Blob_Store_Repository_Write_Index_Gen
  imports Blob_Store_Repository
begin

section \<open>Rules of @{text writeIndexGen}\<close>

text \<open>
  The rules of @{text BlobStoreRepository.writeIndexGen}. The in-flight record and the state they act on are in @{text Blob_Store_Repository}.
\<close>

text \<open>
  Each rule of the root-blob protocol is one step with the atomicity of one effect on a shared
  object. The repository's failure outcomes are in the rules: an operation that fails is removed
  from @{const in_flight}, and its snapshot stays in progress.
\<close>

text \<open>
  End of step 3 of @{text finalizeSnapshot} and start of @{text writeIndexGen}, including its
  local check @{text "genId == expectedGen"} (@{text "BlobStoreRepository.java:2109-2133"},
  @{text "3036-3048"}). The new @{type repository_data} is computed locally from the existing data
  with the snapshot added. The existing data was read at the expected generation, so the check
  holds by construction. Every blob the new data references is present because the finalize wrote
  its own blobs first and the shards wrote theirs before reporting. The model does not check it
  when it starts: the invariant of the finalize record establishes it.
\<close>

definition start_write_index_gen :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "start_write_index_gen state state' =
    (\<exists>snapshot generations expected existing metas.
       in_flight state = Some (Write_metadata_blobs snapshot generations expected existing metas {})
       \<and> state' = state\<lparr>
         in_flight := Some (Write_index_gen snapshot
                              (Set_pending_generation
                                 (add_snapshot snapshot generations metas existing)
                                 expected))
       \<rparr>)"

text \<open>
  Step 1 of @{text writeIndexGen} (@{text "BlobStoreRepository.java:3051-3135"}), a master-service
  task. The new pending generation is computed from the cluster state inside the task. The Java
  reads the repository object's cached copy (@{text "line 3093"}), see JAVA-6.
\<close>

definition set_pending_generation :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "set_pending_generation state state' =
    (\<exists>snapshot repository_data expected new metadata'.
       in_flight state = Some (Write_index_gen snapshot
                                 (Set_pending_generation repository_data expected))
       \<and> (new, metadata') = set_pending_generation_task (repository_metadata state)
       \<and> state' = state\<lparr>
         repository_metadata := metadata',
         in_flight           := Some (Write_index_gen snapshot
                                        (Ensure_safe_generation_exists repository_data expected new))
       \<rparr>)"

text \<open>
  @{text ensureSafeGenerationExists} (@{text "BlobStoreRepository.java:3335-3369"}), on a snapshot
  thread: a @{const blob_exists} effect on @{text "index-<expected_generation>"}, skipped when the
  expected generation is @{const empty_repo_gen}. If the blob is missing the operation goes on to
  @{text mark_repo_corrupted}.
\<close>

definition ensure_safe_generation_exists :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "ensure_safe_generation_exists state state' =
    (\<exists>snapshot repository_data expected new.
       in_flight state = Some (Write_index_gen snapshot
                                 (Ensure_safe_generation_exists repository_data expected new))
       \<and> (if expected = empty_repo_gen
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
                 \<rparr>))"

text \<open>
  @{text markRepoCorrupted} (@{text "BlobStoreRepository.java:2900-2950"}), a master-service task.
  The operation then fails whether or not the task took effect. This is the corruption detector:
  the safety theorems show that it never fires.
\<close>

definition mark_repo_corrupted :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "mark_repo_corrupted state state' =
    (\<exists>snapshot expected succeeded metadata'.
       in_flight state = Some (Write_index_gen snapshot (Mark_repo_corrupted expected))
       \<and> (succeeded, metadata') = mark_repo_corrupted_task expected (repository_metadata state)
       \<and> state' = state\<lparr>repository_metadata := metadata', in_flight := None\<rparr>)"

text \<open>
  The write of @{text "index-<new_generation>"} (@{text "BlobStoreRepository.java:3196-3202"}) is
  create-if-absent. If the blob is already there the write reports @{const Already_exists}, the
  operation fails, and the ghost flag records the attempt.
\<close>

definition write_index_blob :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "write_index_blob state state' =
    (\<exists>snapshot repository_data expected new response repository_store'.
       in_flight state = Some (Write_index_gen snapshot
                                 (Write_index_blob repository_data expected new))
       \<and> (response, repository_store') \<in> write_blob
                                             True
                                             (Index_generation_blob new)
                                             (Repository_data_blob repository_data)
                                             (blob_store state)
       \<and> state' = state\<lparr>
         blob_store               := repository_store',
         in_flight                := (case response of
                                        Write_succeeded \<Rightarrow>
                                          Some (Write_index_gen snapshot
                                                  (Write_index_latest repository_data expected new))
                                      | Already_exists \<Rightarrow> None),
         index_blob_written_twice := (index_blob_written_twice state
                                      \<or> response = Already_exists),
         written_repository_data  := (case response of
                                        Write_succeeded \<Rightarrow>
                                          (written_repository_data state)(new \<mapsto> repository_data)
                                      | Already_exists \<Rightarrow> written_repository_data state)
       \<rparr>)"

text \<open>
  @{text maybeWriteIndexLatest} (@{text "BlobStoreRepository.java:3301-3322"}): a best-effort
  overwrite of @{text "index.latest"}. The Java catches and ignores every failure, so the response
  does not matter. The Java writes it only if @{text SUPPORT_URL_REPO} is set (the default), and
  the model always writes it.
\<close>

definition write_index_latest :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "write_index_latest state state' =
    (\<exists>snapshot repository_data expected new response repository_store'.
       in_flight state = Some (Write_index_gen snapshot
                                 (Write_index_latest repository_data expected new))
       \<and> (response, repository_store') \<in> write_blob
                                             False
                                             Index_latest_blob
                                             (Index_latest_generation new)
                                             (blob_store state)
       \<and> state' = state\<lparr>
         blob_store := repository_store',
         in_flight  := Some (Write_index_gen snapshot (Set_safe_generation
                                                           repository_data
                                                           expected
                                                           new))
       \<rparr>)"

text \<open>
  Step 3 of @{text writeIndexGen} (@{text "BlobStoreRepository.java:3221-3263"}), a master-service
  task, atomic. It requires @{text "generation == expected_generation"} and
  @{text "pending_generation == new_generation"}. A master that lost its mastership (a zombie)
  finds that a newer writer has moved the cluster state, so one of the two equalities fails, the
  task changes nothing, and the operation fails even though its blob was written.

  The same Java task applies the caller's state filter, and re-bases the
  @{text repositoryStateId} of other operations on the repository
  (@{text "updateRepositoryGenerationsIfNecessary"}, @{text "lines 3246-3251"}). In the successful
  case the state filter of a finalize completes the snapshot in @{const snapshots_in_progress},
  and the snapshot is finalized because the reply to the caller follows the task's
  @{text clusterStateProcessed}. Re-basing the other operations is not modelled: there is at most
  one operation. Its place is here, in the successful case.

  The same step creates the cleanup record (@{text cleanupOldMetadata},
  @{text "BlobStoreRepository.java:2224-2288"}). The Java reports the finalize done and then, in
  local computation that nothing can interfere with, fixes the list of blobs to delete from the
  existing data and the new data, so the computation merges into this step (DESIGN.md section 3.1).
  The existing data is a local variable of the Java's @{text finalizeSnapshot}. The model reads the
  root blob at the expected generation, which holds the same value because root blobs are written
  once and the expected generation is the safe generation, which the cleanup never removes.
\<close>

definition existing_repository_data :: "repository_blob_store \<Rightarrow> generation \<Rightarrow> repository_data"
  where "existing_repository_data repository_store root_generation =
    (case repository_data_at repository_store root_generation of
       Some repository_data \<Rightarrow> repository_data
     | None \<Rightarrow> empty_repository_data)"

definition set_safe_generation :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "set_safe_generation state state' =
    (\<exists>snapshot repository_data expected new succeeded metadata'.
       in_flight state = Some (Write_index_gen snapshot
                                 (Set_safe_generation repository_data expected new))
       \<and> (succeeded, metadata') = set_safe_generation_task expected new (repository_metadata state)
       \<and> state' = state\<lparr>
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
       \<rparr>)"

end
