theory Root_Protocol_Contract
  imports Snapshots_Base.Contract_Events Snapshots_Base.Boundary_Events Snapshots_Base.Cluster_State Snapshots_Base.Repository_Data_References
begin

section \<open>The root protocol as a component: state, rules, rely and guarantee\<close>

text \<open>
  The root protocol (RP, @{text "doc/contracts/root-protocol.md"}) is a component with its own state
  types and its own rules. It imports only data-level theories: the blob container, the repository
  data, the repository metadata and the boundary events. It models @{text writeIndexGen} (one
  write at a time, SIP-G5) and the master's reader @{text getRepositoryData}. Its callers (the
  finalizer, the delete) are not part of it.

  The local state (@{text root_local}) is the write in flight and the history ghosts. The shared
  state (@{text root_shared}) is the footprint of the rules: the blob store, of which the rules
  read and write the root blobs @{text "index-<generation>"} only, and the repository metadata
  register (@{text generation} and @{text pending_generation}), which only this component writes.

  The request comes in as the boundary event @{const Write_index_gen}, labelling the start rule, and
  the result goes out as @{const Published}, labelling the commit. The commit is the RP side of the
  event shared with the snapshots-in-progress machine, which applies the caller's state filter and
  re-bases the other operations in the same cluster-state task (SIP-G5). That side is not modelled
  here, and it is not part of the footprint.

  Abstractions. The failure outcomes are not modelled: a root write that fails has no step (a
  commit whose cluster-state task does not take effect, a root blob that already exists), so
  @{const Publish_failed} is never produced. The resolution of an indeterminate root generation
  (RP-G7, JAVA-6), the check @{text "latestKnownRepoGen >= newGen"} and the reset of the safe
  generation in the unknown case are not modelled either.
\<close>

subsection \<open>The state\<close>

text \<open>
  The positions of one @{text writeIndexGen} call, one per effect on a shared object, carrying the
  local variables live there: the data being written, the generation it was built on (the
  expected generation), and the claimed generation once step 1 has run
  (@{text "BlobStoreRepository.java:3025-3265"}).

  \<^item> @{text Claim_generation}: the local check done, about to claim the next generation (step 1);
  \<^item> @{text Ensure_root_exists}: step 1 done, about to run @{text ensureSafeGenerationExists};
  \<^item> @{text Mark_root_corrupted}: the expected root blob was found missing, about to run
    @{text markRepoCorrupted} (the corruption detector, which the guarantee shows never fires);
  \<^item> @{text Write_root_blob}: about to write @{text "index-<new generation>"};
  \<^item> @{text Commit_root}: the root blob is written, about to run step 3;
  \<^item> @{text Fail_publish}: a write of a root blob failed, about to answer
    @{const Publish_failed};
  \<^item> @{text Resolve_list}, @{text Resolve_read}, @{text Resolve_adopt}, @{text Resolve_copy}: the
    resolution of the root generation before a write when the pending generation is above the safe
    one (RP-G7). The greatest root found, @{text latest}, is read, made the safe generation, and
    copied forward to the pending generation, one generation at a time.
\<close>

datatype root_write =
    Claim_generation repository_data generation
  | Ensure_root_exists repository_data generation generation
  | Mark_root_corrupted generation
  | Write_root_blob repository_data generation generation
  | Commit_root repository_data generation generation
  | Fail_publish
  | Resolve_list
  | Resolve_read generation
  | Resolve_adopt generation generation repository_data
  | Resolve_copy generation repository_data

text \<open>The data the write carries, while it still needs it.\<close>

primrec root_write_data :: "root_write \<Rightarrow> repository_data option"
  where "root_write_data (Claim_generation repository_data expected) = Some repository_data"
  | "root_write_data (Ensure_root_exists repository_data expected new) = Some repository_data"
  | "root_write_data (Mark_root_corrupted expected) = None"
  | "root_write_data (Write_root_blob repository_data expected new) = Some repository_data"
  | "root_write_data (Commit_root repository_data expected new) = Some repository_data"
  | "root_write_data Fail_publish = None"
  | "root_write_data Resolve_list = None"
  | "root_write_data (Resolve_read latest) = None"
  | "root_write_data (Resolve_adopt latest candidate repository_data) = None"
  | "root_write_data (Resolve_copy latest repository_data) = None"

text \<open>
  The local state. @{text root_operation} is the write in flight, at most one. The other fields are
  ghosts of the proofs, written by RP only:

  \<^item> @{text root_written_data}: the data written at each generation, including one written but not
    yet committed (the history behind @{text no_lost_updates});
  \<^item> @{text root_claimed_generations}: every generation any write has claimed;
  \<^item> @{text root_index_blob_written_twice}: some write found its root blob already present;
  \<^item> @{text root_inflight}: the root blob writes that were reported failed and that the object store
    may still execute (a cloud client that gives up on a request does not stop the request it has
    sent), each as the generation and the data of the blob. A late landing applies one of them to
    the store as it is then (@{text root_late_landing}); a request may land more than once.
\<close>

record root_local =
  root_operation :: "root_write option"
  root_written_data :: "generation \<Rightarrow> repository_data option"
  root_claimed_generations :: "generation set"
  root_index_blob_written_twice :: bool
  root_inflight :: "(generation \<times> repository_data) set"

text \<open>
  The shared state: the blob store and the repository metadata register. The register is a
  shared object that RP alone writes (RP-R5).
\<close>

record root_shared =
  root_store :: repository_blob_store
  root_metadata :: repository_metadata

text \<open>The events at the interface: the request that comes in, the result that goes out.\<close>

datatype root_event =
    Root_requested root_write_request
  | Root_answered root_write_result
  | Root_resolved generation repository_data

subsection \<open>The rules\<close>

text \<open>
  Each rule is one step with the atomicity of one effect on a shared object: a blob-store call or
  a cluster-state task is one step, and local computation merges into the neighbouring effect.
\<close>

text \<open>
  Start of @{text writeIndexGen}, with its local check @{text "genId == expectedGen"}
  (@{text "BlobStoreRepository.java:3036-3048"}). The request is the event @{const Write_index_gen}.
  The model has no write in flight (SIP-G5: one at a time). The guard
  @{text "expected = generation"} says that the caller's expected generation is the current safe
  generation: the caller is re-based by the state filter of the previous commit, and a request
  with a stale expected generation ends in a failure that is not modelled. The second guard is the
  caller's obligation RP-R3 at the time of the request: every blob the data references is present.
\<close>

definition root_start_write_index_gen ::
  "repository_data \<Rightarrow> generation \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_start_write_index_gen repository_data expected local shared local' shared' =
    (root_operation local = None
     \<and> expected = generation (root_metadata shared)
     \<and> reachable_blobs (root_store shared) repository_data \<subseteq> present_blobs (root_store shared)
     \<and> local' = local\<lparr>root_operation := Some (Claim_generation repository_data expected)\<rparr>
     \<and> shared' = shared)"

text \<open>
  Step 1 of @{text writeIndexGen} (@{text "BlobStoreRepository.java:3051-3135"}), a master-service
  task on the register: claim @{text "pending + 1"}. The Java reads the repository object's cached
  copy of the pending generation (@{text "line 3093"}), JAVA-6: the model reads the register, so it
  is stronger than the Java here.
\<close>

definition root_set_pending_generation ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_set_pending_generation local shared local' shared' =
    (\<exists>repository_data expected new metadata'.
       root_operation local = Some (Claim_generation repository_data expected)
       \<and> pending_generation (root_metadata shared) = generation (root_metadata shared)
       \<and> (new, metadata') = set_pending_generation_task (root_metadata shared)
       \<and> local' = local\<lparr>
         root_operation           := Some (Ensure_root_exists repository_data expected new),
         root_claimed_generations := insert new (root_claimed_generations local)
       \<rparr>
       \<and> shared' = shared\<lparr>root_metadata := metadata'\<rparr>)"

text \<open>
  @{text ensureSafeGenerationExists} (@{text "BlobStoreRepository.java:3335-3369"}), on a snapshot
  thread: a @{const blob_exists} effect on @{text "index-<expected generation>"}, skipped when the
  expected generation is @{const empty_repo_gen}. A missing blob leads to @{text markRepoCorrupted}.
\<close>

definition root_ensure_safe_generation_exists ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_ensure_safe_generation_exists local shared local' shared' =
    (\<exists>repository_data expected new.
       root_operation local = Some (Ensure_root_exists repository_data expected new)
       \<and> (if expected = empty_repo_gen
          then local' = local\<lparr>root_operation := Some (Write_root_blob repository_data expected new)\<rparr>
               \<and> shared' = shared
          else \<exists>exists repository_store'.
                 (exists, repository_store') \<in> blob_exists (Index_generation_blob expected) (root_store shared)
                 \<and> local' = local\<lparr>
                   root_operation := Some (if exists
                                           then Write_root_blob repository_data expected new
                                           else Mark_root_corrupted expected)
                 \<rparr>
                 \<and> shared' = shared\<lparr>root_store := repository_store'\<rparr>))"

text \<open>
  @{text markRepoCorrupted} (@{text "BlobStoreRepository.java:2900-2950"}), a master-service task.
  The write then fails whether or not the task took effect. This is the corruption detector: the
  guarantee shows that no reachable state is at this position.
\<close>

definition root_mark_repo_corrupted ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_mark_repo_corrupted local shared local' shared' =
    (\<exists>expected succeeded metadata'.
       root_operation local = Some (Mark_root_corrupted expected)
       \<and> (succeeded, metadata') = mark_repo_corrupted_task expected (root_metadata shared)
       \<and> local' = local\<lparr>root_operation := None\<rparr>
       \<and> shared' = shared\<lparr>root_metadata := metadata'\<rparr>)"

text \<open>
  The write of @{text "index-<new generation>"} (@{text "BlobStoreRepository.java:3196-3202"}) is
  create-if-absent. If the blob is already there the write reports @{const Already_exists}, the
  write fails, and the ghost flag records the attempt. The data written is recorded at the new
  generation, so a root blob that is written and not committed counts as a written generation.
\<close>

definition root_write_index_blob ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_write_index_blob local shared local' shared' =
    (\<exists>repository_data expected new response repository_store'.
       root_operation local = Some (Write_root_blob repository_data expected new)
       \<and> (response, repository_store') \<in>
           write_blob_atomic
               True
               (Index_generation_blob new)
               (Repository_data_blob repository_data)
               (root_store shared)
       \<and> response \<noteq> Write_failed
       \<and> local' = local\<lparr>
         root_operation                := (case response of
                                             Write_succeeded \<Rightarrow> Some (Commit_root
                                                                         repository_data
                                                                         expected
                                                                         new)
                                           | _ \<Rightarrow> None),
         root_written_data             := (case response of
                                             Write_succeeded \<Rightarrow> (root_written_data local)(new \<mapsto> repository_data)
                                           | _ \<Rightarrow> root_written_data local),
         root_index_blob_written_twice := (root_index_blob_written_twice local
                                           \<or> response = Already_exists)
       \<rparr>
       \<and> shared' = shared\<lparr>root_store := repository_store'\<rparr>)"

text \<open>
  Step 3 of @{text writeIndexGen} (@{text "BlobStoreRepository.java:3221-3263"}), a master-service
  task, atomic: it requires @{text "generation == expected"} and @{text "pending == new"}, and sets
  both generations to the new one. The step is the result @{const Published}. A task that does not
  take effect has no step here (the failure is not modelled). The caller's state filter and the
  re-basing of other operations are done by the same Java task and belong to the other side of the
  event (SIP-G5).
\<close>

definition root_set_safe_generation ::
  "generation \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_set_safe_generation new local shared local' shared' =
    (\<exists>repository_data expected metadata'.
       root_operation local = Some (Commit_root repository_data expected new)
       \<and> (True, metadata') = set_safe_generation_task expected new (root_metadata shared)
       \<and> local' = local\<lparr>root_operation := None\<rparr>
       \<and> shared' = shared\<lparr>root_metadata := metadata'\<rparr>)"

text \<open>
  The master's reader, @{text getRepositoryData} in the consistent mode (@{text "BlobStoreRepository.java:2557-2597"},
  RP-G8 case (a)): it reads exactly the root blob of the safe generation, never lists. The empty
  generation has no blob and reads as the empty data. The read changes nothing, so it is a
  relation between the shared state and the data returned, not a step.
\<close>

definition root_get_repository_data :: "root_shared \<Rightarrow> repository_data \<Rightarrow> bool"
  where "root_get_repository_data shared repository_data =
    (if generation (root_metadata shared) = empty_repo_gen
     then repository_data = empty_repository_data
     else \<exists>repository_store'.
            (Blob_content (Repository_data_blob repository_data), repository_store') \<in>
              read_blob (Index_generation_blob (generation (root_metadata shared))) (root_store shared))"

subsection \<open>The labelled step and the initial states\<close>

definition root_protocol_step ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_event option \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_protocol_step local shared event local' shared' =
    ((event = None
      \<and> (root_set_pending_generation local shared local' shared'
         \<or> root_ensure_safe_generation_exists local shared local' shared'
         \<or> root_mark_repo_corrupted local shared local' shared'
         \<or> root_write_index_blob local shared local' shared'))
     \<or> (\<exists>repository_data expected.
          event = Some (Root_requested (Write_index_gen repository_data expected))
          \<and> root_start_write_index_gen repository_data expected local shared local' shared')
     \<or> (\<exists>new. event = Some (Root_answered (Published new))
              \<and> root_set_safe_generation new local shared local' shared'))"

text \<open>
  An operation in the resolution of a failure, or about to answer one: the write failed, and the
  master resolves an indeterminate failure (listing, reading, adopting a write that did land, copying)
  before it answers. The register does not hold the data the operation was started with then (it may
  hold the data of an adopted write).
\<close>

primrec root_failing_write :: "root_write \<Rightarrow> bool"
  where "root_failing_write (Claim_generation repository_data expected) = False"
  | "root_failing_write (Ensure_root_exists repository_data expected new) = False"
  | "root_failing_write (Mark_root_corrupted corrupted) = False"
  | "root_failing_write (Write_root_blob repository_data expected new) = False"
  | "root_failing_write (Commit_root repository_data expected new) = False"
  | "root_failing_write Fail_publish = True"
  | "root_failing_write Resolve_list = True"
  | "root_failing_write (Resolve_read latest) = True"
  | "root_failing_write (Resolve_adopt latest candidate repository_data) = True"
  | "root_failing_write (Resolve_copy latest repository_data) = True"

definition root_failing_operation :: "root_write option \<Rightarrow> bool"
  where "root_failing_operation operation =
    (case operation of None \<Rightarrow> False | Some write \<Rightarrow> root_failing_write write)"

lemma root_published_not_failing:
  assumes "root_protocol_step local shared (Some (Root_answered (Published new))) local' shared'"
  shows "\<not> root_failing_operation (root_operation local)"
  using assms
  by (auto simp: root_protocol_step_def root_set_safe_generation_def root_failing_operation_def)

definition root_initial :: "root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_initial local shared =
    (root_operation local = None
     \<and> root_written_data local = Map.empty
     \<and> root_claimed_generations local = {}
     \<and> \<not> root_index_blob_written_twice local
     \<and> root_inflight local = {}
     \<and> root_store shared = Map.empty
     \<and> root_metadata shared = initial_repository_metadata)"

subsection \<open>The rely\<close>

text \<open>
  The environment is every other component. What RP assumes of it is a relation on the shared
  state, indexed by the local state, in named conjuncts. Each cites its contract id and the
  component whose guarantee discharges it.
\<close>

text \<open>
  RP-R5 and RP-R1 (one writer): the environment does not change the register. Discharged by
  SIP-G5 (the one write at a time is this component's) and CS-G1.
\<close>

definition rely_root_register_unchanged :: "root_shared \<Rightarrow> root_shared \<Rightarrow> bool"
  where "rely_root_register_unchanged shared shared' = (root_metadata shared' = root_metadata shared)"

text \<open>RP-R5 (one writer): the environment writes no root blob @{text "index-<generation>"}. Discharged by SIP-G5, FN (writes metadata blobs only).\<close>

definition rely_root_roots_unwritten :: "root_shared \<Rightarrow> root_shared \<Rightarrow> bool"
  where "rely_root_roots_unwritten shared shared' =
    (\<forall>root_generation. root_store shared (Index_generation_blob root_generation) = None
       \<longrightarrow> root_store shared' (Index_generation_blob root_generation) = None)"

text \<open>
  RP-R2 (conditional create): no blob that is present changes its content. The environment may
  remove a blob and create an absent one, never replace one. Discharged by BC-G3 and the
  no-overwrite guarantees of SH, FN and the delete.
\<close>

definition rely_root_blobs_write_once :: "root_shared \<Rightarrow> root_shared \<Rightarrow> bool"
  where "rely_root_blobs_write_once shared shared' =
    (\<forall>blob_name. root_store shared blob_name \<noteq> None
       \<longrightarrow> root_store shared' blob_name = root_store shared blob_name
         \<or> root_store shared' blob_name = None)"

text \<open>
  RP-R4 (the expected root is present): the environment removes only roots below the safe
  generation. Discharged by DC-G2 (the finalize cleanup removes roots below the safe generation,
  after the commit). It also keeps the pending root, which is above the safe generation, until the
  commit.
\<close>

definition rely_root_roots_stay :: "root_shared \<Rightarrow> root_shared \<Rightarrow> bool"
  where "rely_root_roots_stay shared shared' =
    (\<forall>root_generation \<ge> generation (root_metadata shared).
       root_store shared (Index_generation_blob root_generation) \<noteq> None
       \<longrightarrow> root_store shared' (Index_generation_blob root_generation) \<noteq> None)"

text \<open>
  The blobs the safe generation depends on: the data its root blob holds, and every blob reachable
  from it.
\<close>

definition safe_generation_blobs :: "repository_blob_store \<Rightarrow> generation \<Rightarrow> blob_name set"
  where "safe_generation_blobs repository_store root_generation =
    (case repository_data_at repository_store root_generation of
       Some repository_data \<Rightarrow> reachable_blobs repository_store repository_data
     | None \<Rightarrow> {})"

text \<open>
  RP-R4 and RP-G5's dependency (the safe generation is intact): the environment does not remove a
  blob the safe generation's data reaches. Discharged by DC-G2 (a removal skips the blobs of the
  safe generation).
\<close>

definition rely_root_safe_data_stays :: "root_shared \<Rightarrow> root_shared \<Rightarrow> bool"
  where "rely_root_safe_data_stays shared shared' =
    (\<forall>blob_name \<in> safe_generation_blobs (root_store shared) (generation (root_metadata shared)).
       root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None)"

text \<open>
  RP-R3 (the caller's obligation, the rely and not something RP proves): the blobs the data of the
  write in flight references stay present from the request until the commit. Discharged by FN-G2
  (finalize), DC-G1 and DC-G2 (delete: nothing removes them meanwhile).
\<close>

definition rely_root_references_stay :: "root_local \<Rightarrow> root_shared \<Rightarrow> root_shared \<Rightarrow> bool"
  where "rely_root_references_stay local shared shared' =
    (\<forall>operation repository_data.
       root_operation local = Some operation \<longrightarrow> root_write_data operation = Some repository_data
       \<longrightarrow> (\<forall>blob_name \<in> reachable_blobs (root_store shared) repository_data.
              root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None))"

text \<open>
  Every root blob above the safe generation and not above the pending one is intact: it holds data
  whose references are present (RP-G7: the resolution may make it the safe generation).
\<close>

definition unresolved_intact :: "repository_blob_store \<Rightarrow> repository_metadata \<Rightarrow> bool"
  where "unresolved_intact repository_store metadata =
    (\<forall>root_generation. generation metadata < root_generation
       \<longrightarrow> root_generation \<le> pending_generation metadata
       \<longrightarrow> repository_store (Index_generation_blob root_generation) \<noteq> None
       \<longrightarrow> intact repository_store root_generation)"

text \<open>The blobs the data of the unresolved root blobs references (the footprint they need).\<close>

definition unresolved_blobs :: "repository_blob_store \<Rightarrow> repository_metadata \<Rightarrow> blob_name set"
  where "unresolved_blobs repository_store metadata =
    (\<Union>root_generation \<in> {root_generation. generation metadata < root_generation
                         \<and> root_generation \<le> pending_generation metadata}.
       safe_generation_blobs repository_store root_generation)"

text \<open>
  The blobs the data of an unresolved root blob references stay present (the resolution may make
  one of those roots the safe generation). Discharged by the footprint of the root protocol.
\<close>

definition rely_root_unresolved_stay :: "root_shared \<Rightarrow> root_shared \<Rightarrow> bool"
  where "rely_root_unresolved_stay shared shared' =
    (\<forall>blob_name \<in> unresolved_blobs (root_store shared) (root_metadata shared).
       root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None)"

text \<open>
  The blobs the data of a root write in flight reaches, while that write could still land as an
  unresolved root (its generation is above the safe generation and not above the pending one): a late
  landing makes it a root blob the resolution can make the safe generation, so what it references must
  stay present until it lands or the safe generation passes it.
\<close>

definition inflight_blobs ::
  "root_local \<Rightarrow> repository_blob_store \<Rightarrow> repository_metadata \<Rightarrow> blob_name set"
  where "inflight_blobs local repository_store metadata =
    (\<Union>(root_generation, repository_data) \<in> {(root_generation, repository_data).
         (root_generation, repository_data) \<in> root_inflight local
                                            \<and> generation metadata < root_generation
                                            \<and> root_generation \<le> pending_generation metadata}.
       reachable_blobs repository_store repository_data)"

lemma inflight_blobs_cong:
  "root_inflight local' = root_inflight local \<Longrightarrow> inflight_blobs local' = inflight_blobs local"
  by (simp add: inflight_blobs_def fun_eq_iff)

lemma inflight_blobs_cong_store:
  assumes "root_inflight local' = root_inflight local"
    and "\<And>repository_data. reachable_blobs repository_store' repository_data
           = reachable_blobs repository_store repository_data"
    and "generation metadata' = generation metadata"
    and "pending_generation metadata' = pending_generation metadata"
  shows "inflight_blobs local' repository_store' metadata'
         = inflight_blobs local repository_store metadata"
  using assms by (simp add: inflight_blobs_def)

lemma inflight_blobs_operation [simp]:
  "inflight_blobs (local\<lparr>root_operation := operation\<rparr>) = inflight_blobs local"
  by (simp add: inflight_blobs_def fun_eq_iff)

lemma inflight_blobs_written_data [simp]:
  "inflight_blobs (local\<lparr>root_written_data := written\<rparr>) = inflight_blobs local"
  by (simp add: inflight_blobs_def fun_eq_iff)

lemma inflight_blobs_claimed [simp]:
  "inflight_blobs (local\<lparr>root_claimed_generations := claimed\<rparr>) = inflight_blobs local"
  by (simp add: inflight_blobs_def fun_eq_iff)

lemma inflight_blobs_twice [simp]:
  "inflight_blobs (local\<lparr>root_index_blob_written_twice := twice\<rparr>) = inflight_blobs local"
  by (simp add: inflight_blobs_def fun_eq_iff)

text \<open>No write in flight is for a generation above the pending generation.\<close>

definition inflight_roots_below :: "root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "inflight_roots_below local shared =
    (\<forall>root_generation repository_data.
       (root_generation, repository_data) \<in> root_inflight local
       \<longrightarrow> root_generation \<le> pending_generation (root_metadata shared))"

text \<open>
  The data of a write in flight that could land as an unresolved root has its references present.
\<close>

definition inflight_references_present :: "root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "inflight_references_present local shared =
    (\<forall>root_generation repository_data.
       (root_generation, repository_data) \<in> root_inflight local
       \<longrightarrow> generation (root_metadata shared) < root_generation
       \<longrightarrow> references_present (root_store shared) repository_data)"

lemma inflight_blobs_pending:
  assumes "generation metadata' = generation metadata"
    and "pending_generation metadata \<le> pending_generation metadata'"
    and "\<And>root_generation repository_data. (root_generation, repository_data) \<in> root_inflight local
           \<Longrightarrow> root_generation \<le> pending_generation metadata"
  shows "inflight_blobs local repository_store metadata'
         = inflight_blobs local repository_store metadata"
proof -
  have "{(root_generation, repository_data).
         (root_generation, repository_data) \<in> root_inflight local
         \<and> generation metadata' < root_generation
         \<and> root_generation \<le> pending_generation metadata'}
        = {(root_generation, repository_data).
         (root_generation, repository_data) \<in> root_inflight local
           \<and> generation metadata < root_generation
           \<and> root_generation \<le> pending_generation metadata}"
    using assms by auto (meson order_trans)+
  then show ?thesis by (simp add: inflight_blobs_def)
qed

definition rely_root_inflight_stay ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_shared \<Rightarrow> bool"
  where "rely_root_inflight_stay local shared shared' =
    (\<forall>blob_name \<in> inflight_blobs local (root_store shared) (root_metadata shared).
       root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None)"

definition root_rely :: "root_local \<Rightarrow> root_shared \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_rely local shared shared' =
    (rely_root_register_unchanged shared shared'
     \<and> rely_root_roots_unwritten shared shared'
     \<and> rely_root_blobs_write_once shared shared'
     \<and> rely_root_roots_stay shared shared'
     \<and> rely_root_safe_data_stays shared shared'
     \<and> rely_root_references_stay local shared shared'
     \<and> rely_root_unresolved_stay shared shared'
     \<and> rely_root_inflight_stay local shared shared')"

interpretation root_protocol:
  labelled_rely_guarantee root_initial root_protocol_step root_rely .

subsection \<open>The guarantee\<close>

text \<open>Every root blob that exists is below the bound.\<close>

definition roots_below :: "repository_blob_store \<Rightarrow> generation \<Rightarrow> bool"
  where "roots_below repository_store bound =
    (\<forall>root_generation. repository_store (Index_generation_blob root_generation) \<noteq> None
       \<longrightarrow> root_generation < bound)"

text \<open>
  What holds of a write at each position (RP-G1 to RP-G5). The write builds on the safe generation
  from the request to the commit. After the claim, the claimed generation is the pending one, above
  the expected one and above every root blob, so the write of the root blob creates it. After the
  write the root blob holds the data. The data's references are present throughout. The position of
  the corruption detector is unreachable.
\<close>

primrec root_write_ok :: "repository_blob_store \<Rightarrow> repository_metadata \<Rightarrow> root_write \<Rightarrow> bool"
  where "root_write_ok repository_store metadata (Claim_generation repository_data expected) =
    (expected = generation metadata \<and> references_present repository_store repository_data)"
  | "root_write_ok repository_store metadata (Ensure_root_exists repository_data expected new) =
    (expected = generation metadata
     \<and> new = pending_generation metadata
     \<and> expected < new
     \<and> roots_below repository_store new
     \<and> references_present repository_store repository_data)"
  | "root_write_ok repository_store metadata (Mark_root_corrupted expected) = False"
  | "root_write_ok repository_store metadata (Write_root_blob repository_data expected new) =
    (expected = generation metadata
     \<and> new = pending_generation metadata
     \<and> expected < new
     \<and> roots_below repository_store new
     \<and> references_present repository_store repository_data)"
  | "root_write_ok repository_store metadata Fail_publish = True"
  | "root_write_ok repository_store metadata Resolve_list = True"
  | "root_write_ok repository_store metadata (Resolve_read latest) = True"
  | "root_write_ok repository_store metadata (Resolve_adopt latest candidate repository_data) = True"
  | "root_write_ok repository_store metadata (Resolve_copy latest repository_data) = True"
  | "root_write_ok repository_store metadata (Commit_root repository_data expected new) =
    (expected = generation metadata
     \<and> new = pending_generation metadata
     \<and> expected < new
     \<and> repository_store (Index_generation_blob new) = Some (Repository_data_blob repository_data)
     \<and> references_present repository_store repository_data)"

text \<open>
  The safe generation is at least the empty one, so it is never the corrupted sentinel, and the
  pending generation is never below it (RP-G5).
\<close>

definition generations_ordered :: "repository_metadata \<Rightarrow> bool"
  where "generations_ordered metadata =
    (empty_repo_gen \<le> generation metadata \<and> generation metadata \<le> pending_generation metadata)"

text \<open>No root blob exists above the pending generation, and no claim is above it (RP-G1, RP-G2).\<close>

definition roots_not_above_pending :: "root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "roots_not_above_pending local shared =
    ((\<forall>root_generation. root_store shared (Index_generation_blob root_generation) \<noteq> None
        \<longrightarrow> root_generation \<le> pending_generation (root_metadata shared))
     \<and> (\<forall>root_generation \<in> root_claimed_generations local.
          root_generation \<le> pending_generation (root_metadata shared)))"

text \<open>
  Every root blob that exists holds data that a write recorded at its generation: nobody else
  writes a root blob, and a write records what it writes (RP-G6, RP-G8).
\<close>

definition roots_are_written_data :: "root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "roots_are_written_data local shared =
    (\<forall>root_generation content.
       root_store shared (Index_generation_blob root_generation) = Some content
       \<longrightarrow> (\<exists>repository_data. content = Repository_data_blob repository_data
                            \<and> root_written_data local root_generation = Some repository_data))"

text \<open>The safe generation is intact: its root blob is present and everything it references is (RP-G5).\<close>

definition root_safe_generation_intact :: "root_shared \<Rightarrow> bool"
  where "root_safe_generation_intact shared =
    intact (root_store shared) (generation (root_metadata shared))"

definition root_guarantee :: "root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_guarantee local shared =
    (generations_ordered (root_metadata shared)
     \<and> roots_not_above_pending local shared
     \<and> roots_are_written_data local shared
     \<and> root_safe_generation_intact shared
     \<and> \<not> root_index_blob_written_twice local
     \<and> (\<forall>operation. root_operation local = Some operation
          \<longrightarrow> root_write_ok (root_store shared) (root_metadata shared) operation))"

lemma root_guarantee_operation:
  "root_guarantee local shared \<Longrightarrow> root_operation local = Some operation
    \<Longrightarrow> root_write_ok (root_store shared) (root_metadata shared) operation"
  by (auto simp: root_guarantee_def)

end
