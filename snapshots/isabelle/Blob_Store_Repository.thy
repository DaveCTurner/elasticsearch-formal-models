theory Blob_Store_Repository
  imports Repository_Data Cluster_State
begin

section \<open>The root-blob protocol of @{text BlobStoreRepository}\<close>

subsection \<open>The in-flight operation\<close>

text \<open>
  A running @{text writeIndexGen} (@{text "BlobStoreRepository.java:3025-3265"}) is a record with
  a position. The constructors are the positions, named after the phases of the method, and carry
  the local variables live there: the @{type repository_data} being written, the
  @{text expected_generation} (the safe generation the writer believes current) and, once step 1
  has run, the claimed @{text new_generation}. The state a position carries is first order, so
  what an operation may still do is a function defined by recursion over the constructors.
\<close>

datatype write_index_gen =
    Set_pending_generation repository_data generation
    \<comment> \<open>before step 1, the local check @{text "genId == expectedGen"} done\<close>
  | Ensure_safe_generation_exists repository_data generation generation
    \<comment> \<open>step 1 done, about to run @{text ensureSafeGenerationExists}\<close>
  | Mark_repo_corrupted generation
    \<comment> \<open>the safe generation's blob was found missing, about to run @{text markRepoCorrupted}\<close>
  | Write_index_blob repository_data generation generation
    \<comment> \<open>about to write @{text "index-<new_generation>"}\<close>
  | Write_index_latest repository_data generation generation
    \<comment> \<open>root blob written, about to write @{text "index.latest"}\<close>
  | Set_safe_generation repository_data generation generation
    \<comment> \<open>both writes done, about to run step 3\<close>

text \<open>The generation the writer believes is the safe one.\<close>

primrec expected_generation :: "write_index_gen \<Rightarrow> generation"
  where "expected_generation (Set_pending_generation repository_data expected) = expected"
  | "expected_generation (Ensure_safe_generation_exists repository_data expected new) = expected"
  | "expected_generation (Mark_repo_corrupted expected) = expected"
  | "expected_generation (Write_index_blob repository_data expected new) = expected"
  | "expected_generation (Write_index_latest repository_data expected new) = expected"
  | "expected_generation (Set_safe_generation repository_data expected new) = expected"

text \<open>The generation the operation has claimed in step 1, once it has claimed one.\<close>

primrec claimed_generation :: "write_index_gen \<Rightarrow> generation option"
  where "claimed_generation (Set_pending_generation repository_data expected) = None"
  | "claimed_generation (Ensure_safe_generation_exists repository_data expected new) = Some new"
  | "claimed_generation (Mark_repo_corrupted expected) = None"
  | "claimed_generation (Write_index_blob repository_data expected new) = Some new"
  | "claimed_generation (Write_index_latest repository_data expected new) = Some new"
  | "claimed_generation (Set_safe_generation repository_data expected new) = Some new"

text \<open>The @{type repository_data} the operation is writing, while it still needs it.\<close>

primrec operation_repository_data :: "write_index_gen \<Rightarrow> repository_data option"
  where "operation_repository_data (Set_pending_generation repository_data expected) =
    Some repository_data"
  | "operation_repository_data (Ensure_safe_generation_exists repository_data expected new) =
    Some repository_data"
  | "operation_repository_data (Mark_repo_corrupted expected) = None"
  | "operation_repository_data (Write_index_blob repository_data expected new) =
    Some repository_data"
  | "operation_repository_data (Write_index_latest repository_data expected new) =
    Some repository_data"
  | "operation_repository_data (Set_safe_generation repository_data expected new) =
    Some repository_data"

text \<open>Positions at which the operation has claimed a generation but not yet written its root blob.\<close>

primrec index_blob_unwritten :: "write_index_gen \<Rightarrow> bool"
  where "index_blob_unwritten (Set_pending_generation repository_data expected) = False"
  | "index_blob_unwritten (Ensure_safe_generation_exists repository_data expected new) = True"
  | "index_blob_unwritten (Mark_repo_corrupted expected) = False"
  | "index_blob_unwritten (Write_index_blob repository_data expected new) = True"
  | "index_blob_unwritten (Write_index_latest repository_data expected new) = False"
  | "index_blob_unwritten (Set_safe_generation repository_data expected new) = False"

text \<open>Positions after the root blob has been written.\<close>

primrec index_blob_written :: "write_index_gen \<Rightarrow> bool"
  where "index_blob_written (Set_pending_generation repository_data expected) = False"
  | "index_blob_written (Ensure_safe_generation_exists repository_data expected new) = False"
  | "index_blob_written (Mark_repo_corrupted expected) = False"
  | "index_blob_written (Write_index_blob repository_data expected new) = False"
  | "index_blob_written (Write_index_latest repository_data expected new) = True"
  | "index_blob_written (Set_safe_generation repository_data expected new) = True"

subsection \<open>The repository state\<close>

text \<open>
  The shared objects the protocol touches and the master's operation. @{text in_flight} is the
  master's single optional operation. @{text finalized} is a ghost flag, set when step 3 commits.
  @{text index_blob_written_twice} is a ghost flag, set when a create-if-absent write of a root
  blob found the blob already present.
\<close>

record repository_state =
  blob_store :: repository_blob_store
  repository_metadata :: repository_metadata
  in_flight :: "write_index_gen option"
  finalized :: bool
  index_blob_written_twice :: bool

subsection \<open>Rules\<close>

text \<open>
  Each rule is one step with the atomicity of one effect on a shared object: a cluster-state task
  is one step, a blob-store call is one step, and local computation merges into the neighbouring
  effect. The repository's failure outcomes are in the rules: an operation that fails is removed
  from @{const in_flight}.
\<close>

text \<open>
  Start of @{text writeIndexGen}, including its local check @{text "genId == expectedGen"}
  (@{text "BlobStoreRepository.java:3036-3048"}). The master chooses a @{type repository_data}
  and takes the safe generation in cluster state as the one it builds on, so the check holds by
  construction. The Java reads the existing data through @{text getRepositoryData}, which fails
  on a corrupted repository, so starting requires a generation that is not a sentinel below
  @{const empty_repo_gen}. The caller's obligation that every blob the @{type repository_data}
  references is present is a precondition of starting: @{text finalizeSnapshot} writes those blobs
  before it calls @{text writeIndexGen}.
\<close>

definition start_write_index_gen ::
  "repository_data \<Rightarrow> repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "start_write_index_gen repository_data state state' =
    (in_flight state = None
     \<and> empty_repo_gen \<le> generation (repository_metadata state)
     \<and> reachable_blobs repository_data \<subseteq> present_blobs (blob_store state)
     \<and> state' = state\<lparr>in_flight := Some (Set_pending_generation repository_data
                                              (generation (repository_metadata state)))\<rparr>)"

text \<open>
  Step 1 of @{text writeIndexGen} (@{text "BlobStoreRepository.java:3051-3135"}), a master-service
  task. The new pending generation is computed from the cluster state inside the task. The Java
  reads the repository object's cached copy (@{text "line 3093"}), see JAVA-6.
\<close>

definition set_pending_generation :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "set_pending_generation state state' =
    (\<exists>repository_data expected new metadata'.
       in_flight state = Some (Set_pending_generation repository_data expected)
       \<and> (new, metadata') = set_pending_generation_task (repository_metadata state)
       \<and> state' = state\<lparr>
         repository_metadata := metadata',
         in_flight           := Some (Ensure_safe_generation_exists repository_data expected new)
       \<rparr>)"

text \<open>
  @{text ensureSafeGenerationExists} (@{text "BlobStoreRepository.java:3335-3369"}), on a snapshot
  thread: a @{const blob_exists} effect on @{text "index-<expected_generation>"}, skipped when the
  expected generation is @{const empty_repo_gen}. If the blob is missing the operation goes on to
  @{text mark_repo_corrupted}.
\<close>

definition ensure_safe_generation_exists :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "ensure_safe_generation_exists state state' =
    (\<exists>repository_data expected new.
       in_flight state = Some (Ensure_safe_generation_exists repository_data expected new)
       \<and> (if expected = empty_repo_gen
          then state' = state\<lparr>in_flight := Some (Write_index_blob repository_data expected new)\<rparr>
          else \<exists>exists blob_store'.
                 (exists, blob_store') \<in> blob_exists (Index_generation_blob expected) (blob_store state)
                 \<and> state' = state\<lparr>
                   blob_store := blob_store',
                   in_flight  := Some (if exists
                                       then Write_index_blob repository_data expected new
                                       else Mark_repo_corrupted expected)
                 \<rparr>))"

text \<open>
  @{text markRepoCorrupted} (@{text "BlobStoreRepository.java:2900-2950"}), a master-service task.
  The operation then fails whether or not the task took effect. This is the corruption detector:
  the safety theorems show that it never fires.
\<close>

definition mark_repo_corrupted :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "mark_repo_corrupted state state' =
    (\<exists>expected succeeded metadata'.
       in_flight state = Some (Mark_repo_corrupted expected)
       \<and> (succeeded, metadata') = mark_repo_corrupted_task expected (repository_metadata state)
       \<and> state' = state\<lparr>repository_metadata := metadata', in_flight := None\<rparr>)"

text \<open>
  The write of @{text "index-<new_generation>"} (@{text "BlobStoreRepository.java:3196-3202"}) is
  create-if-absent. If the blob is already there the write reports @{const Already_exists}, the
  operation fails, and the ghost flag records the attempt.
\<close>

definition write_index_blob :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "write_index_blob state state' =
    (\<exists>repository_data expected new response blob_store'.
       in_flight state = Some (Write_index_blob repository_data expected new)
       \<and> (response, blob_store') \<in> write_blob
                                       True
                                       (Index_generation_blob new)
                                       (Repository_data_blob repository_data)
                                       (blob_store state)
       \<and> state' = state\<lparr>
         blob_store               := blob_store',
         in_flight                := (case response of
                                        Write_succeeded \<Rightarrow>
                                          Some (Write_index_latest repository_data expected new)
                                      | Already_exists \<Rightarrow> None),
         index_blob_written_twice := (index_blob_written_twice state
                                      \<or> response = Already_exists)
       \<rparr>)"

text \<open>
  @{text maybeWriteIndexLatest} (@{text "BlobStoreRepository.java:3301-3322"}): a best-effort
  overwrite of @{text "index.latest"}. The Java catches and ignores every failure, so the response
  does not matter. The Java writes it only if @{text SUPPORT_URL_REPO} is set (the default), and
  the model always writes it.
\<close>

definition write_index_latest :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "write_index_latest state state' =
    (\<exists>repository_data expected new response blob_store'.
       in_flight state = Some (Write_index_latest repository_data expected new)
       \<and> (response, blob_store') \<in> write_blob
                                       False
                                       Index_latest_blob
                                       (Index_latest_generation new)
                                       (blob_store state)
       \<and> state' = state\<lparr>
         blob_store := blob_store',
         in_flight  := Some (Set_safe_generation repository_data expected new)
       \<rparr>)"

text \<open>
  Step 3 of @{text writeIndexGen} (@{text "BlobStoreRepository.java:3221-3263"}), a master-service
  task, atomic. It requires @{text "generation == expected_generation"} and
  @{text "pending_generation == new_generation"}. A master that lost its mastership (a zombie)
  finds that a newer writer has moved the cluster state, so one of the two equalities fails, the
  task changes nothing, and the operation fails even though its blob was written.

  The same Java task applies the caller's state filter and re-bases the
  @{text repositoryStateId} of other operations on the repository
  (@{text "updateRepositoryGenerationsIfNecessary"}, @{text "lines 3246-3251"}). Both belong in
  this step, in the successful case, and are not modelled yet. @{text finalized} is set in this
  step because the reply to the caller follows the task's @{text clusterStateProcessed}.
\<close>

definition set_safe_generation :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "set_safe_generation state state' =
    (\<exists>repository_data expected new succeeded metadata'.
       in_flight state = Some (Set_safe_generation repository_data expected new)
       \<and> (succeeded, metadata') = set_safe_generation_task expected new (repository_metadata state)
       \<and> state' = state\<lparr>
         repository_metadata := metadata',
         in_flight           := None,
         finalized           := (finalized state \<or> succeeded)
       \<rparr>)"

end
