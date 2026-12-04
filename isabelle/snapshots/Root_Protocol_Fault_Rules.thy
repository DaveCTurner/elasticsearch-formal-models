theory Root_Protocol_Fault_Rules
  imports Root_Protocol_Guarantees Root_Protocol_Footprint Repository_Data_Footprints
begin

section \<open>The root protocol under an ambiguous write and the resolution of the root generation\<close>

text \<open>
  A write of @{text "index-<new generation>"} can fail and still take effect
  (@{const Write_failed}, RP-G4): the root blob is then in the store above the safe generation,
  the safe generation is unchanged, and the pending generation is the generation of the blob. The
  write answers @{const Publish_failed}. The next write finds the pending generation above the safe
  one, and resolves the root generation first (RP-G7, the fix proposed in upstream issue 165731):
  it lists the root blobs, takes the greatest, @{text latest}, checks that it lies between the safe
  and the pending generation, reads it and makes it the safe generation, and then copies it
  forward to the pending generation with create-if-absent writes, making each copy the safe
  generation, until the safe generation is the pending one. The write that waited for the
  resolution has built its data on a generation that is not the safe one any more, so it fails
  (@{const Publish_failed}) and its caller builds again on the resolved data.

  Abstractions. A failure of the listing, of the read or of a task during the resolution is not
  modelled. A copy that finds its root blob present restarts the resolution, and one that fails
  abandons it. The failed write and its answer are the failure step and the labelled answer
  that leaves the position. The resolution task does not check that the safe generation is still
  the one it started from: one master writes (a zombie master is out of scope here).

  The guarantee is @{const root_guarantee} with three more clauses, which the rules of the
  happy path keep and the rules below keep too. The footprint a failed write leaves is the data of
  the root blobs above the safe generation (@{text unresolved_blobs}): the resolution can make
  one of them the safe data, so what it references must stay present.
\<close>

subsection \<open>The extra clauses of the guarantee\<close>

text \<open>
  A root generation not below the safe generation that a write recorded has its root blob with the
  data recorded (the ghost is the record of what landed).
\<close>

definition written_roots_present :: "root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "written_roots_present local shared =
    (\<forall>root_generation repository_data.
       generation (root_metadata shared) \<le> root_generation
       \<longrightarrow> root_written_data local root_generation = Some repository_data
       \<longrightarrow> root_store shared (Index_generation_blob root_generation)
           = Some (Repository_data_blob repository_data))"

text \<open>
  What holds at the positions of the resolution (RP-G7). After the listing, @{text latest} is the
  greatest root generation, between the safe and the pending generation, and has data. While it
  is adopted and copied, the generations from @{text latest} to the candidate hold the data read
  at @{text latest}, and no root blob is above the candidate. The positions of the happy path
  need no clause here.
\<close>

primrec root_resolution_ok :: "repository_blob_store \<Rightarrow> repository_metadata \<Rightarrow> root_write \<Rightarrow> bool"
  where "root_resolution_ok repository_store metadata (Claim_generation repository_data expected) = True"
  | "root_resolution_ok repository_store metadata (Ensure_root_exists repository_data expected new) = True"
  | "root_resolution_ok repository_store metadata (Mark_root_corrupted expected) = True"
  | "root_resolution_ok repository_store metadata (Write_root_blob repository_data expected new) = True"
  | "root_resolution_ok repository_store metadata (Commit_root repository_data expected new) = True"
  | "root_resolution_ok repository_store metadata Fail_publish = True"
  | "root_resolution_ok repository_store metadata Resolve_list = True"
  | "root_resolution_ok repository_store metadata (Resolve_read latest) =
    (generation metadata \<le> latest
     \<and> latest \<le> pending_generation metadata
     \<and> repository_data_at repository_store latest \<noteq> None)"
  | "root_resolution_ok repository_store metadata (Resolve_adopt latest candidate repository_data) =
    (latest \<le> candidate
     \<and> generation metadata \<le> candidate
     \<and> candidate \<le> pending_generation metadata
     \<and> (\<forall>root_generation. latest \<le> root_generation \<longrightarrow> generation metadata \<le> root_generation
           \<longrightarrow> root_generation \<le> candidate
           \<longrightarrow> repository_data_at repository_store root_generation = Some repository_data))"
  | "root_resolution_ok repository_store metadata (Resolve_copy latest repository_data) =
    (latest \<le> generation metadata
     \<and> generation metadata < pending_generation metadata
     \<and> (\<forall>root_generation. latest \<le> root_generation \<longrightarrow> generation metadata \<le> root_generation
           \<longrightarrow> root_generation \<le> generation metadata
           \<longrightarrow> repository_data_at repository_store root_generation = Some repository_data))"

text \<open>
  The write in progress before its blob is written (its generation claimed, the root blob not yet
  written or committed).
\<close>

definition root_write_in_progress :: "root_write \<Rightarrow> bool"
  where "root_write_in_progress operation =
    (case operation of
       Ensure_root_exists repository_data expected new \<Rightarrow> True
     | Write_root_blob repository_data expected new \<Rightarrow> True
     | Commit_root repository_data expected new \<Rightarrow> True
     | _ \<Rightarrow> False)"

text \<open>
  The writes in flight, which may land late. Each is for a generation above the empty one and not above
  the pending one, and the pending generation is at most one above the safe one (a claim needs the
  two equal). While a write is in progress, every write in flight is for a generation not above the
  safe one, so that the root blob of the write in progress is above every root blob (the late landing
  cannot create it). A write in flight for a generation above the safe one has its references present
  (the resolution may make its root the safe generation once it landed).
\<close>

declare root_write_in_progress_def [simp]

definition root_inflight_ok :: "root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_inflight_ok local shared =
    (inflight_roots_below local shared
     \<and> inflight_references_present local shared
     \<and> pending_generation (root_metadata shared) \<le> generation (root_metadata shared) + 1
     \<and> (\<forall>root_generation repository_data.
           (root_generation, repository_data) \<in> root_inflight local
           \<longrightarrow> empty_repo_gen < root_generation)
     \<and> (\<forall>operation. root_operation local = Some operation
          \<longrightarrow> root_write_in_progress operation
          \<longrightarrow> (\<forall>root_generation repository_data.
                 (root_generation, repository_data) \<in> root_inflight local
                 \<longrightarrow> root_generation \<le> generation (root_metadata shared))))"

definition root_fault_clauses :: "root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_fault_clauses local shared =
    (unresolved_intact (root_store shared) (root_metadata shared)
     \<and> written_roots_present local shared
     \<and> (\<forall>operation. root_operation local = Some operation
          \<longrightarrow> root_resolution_ok (root_store shared) (root_metadata shared) operation)
     \<and> root_inflight_ok local shared)"

definition root_fault_guarantee :: "root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_fault_guarantee local shared =
    (root_guarantee local shared
     \<and> unresolved_intact (root_store shared) (root_metadata shared)
     \<and> written_roots_present local shared
     \<and> (\<forall>operation. root_operation local = Some operation
          \<longrightarrow> root_resolution_ok (root_store shared) (root_metadata shared) operation)
     \<and> root_inflight_ok local shared)"

lemma root_inflight_okI: "root_fault_guarantee local shared \<Longrightarrow> root_inflight_ok local shared"
  by (simp add: root_fault_guarantee_def)

lemma root_fault_guarantee_iff:
  "root_fault_guarantee local shared
   = (root_guarantee local shared \<and> root_fault_clauses local shared)"
  by (simp add: root_fault_guarantee_def root_fault_clauses_def)

subsection \<open>The rules\<close>

text \<open>
  The write of the root blob, when the store fails (RP-G4; @{text "BlobStoreRepository.writeIndexGen"}, the @{text writeAtomic} of the new @{text "index-<generation>"} blob). The blob may or may not have been
  written: the ghost records the data when it landed. The write moves to the position that
  answers @{const Publish_failed}.
\<close>

definition root_write_index_blob_failed ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_write_index_blob_failed local shared local' shared' =
    (\<exists>repository_data expected new repository_store'.
       root_operation local = Some (Write_root_blob repository_data expected new)
       \<and> (Write_failed, repository_store') \<in>
           write_blob_atomic
               True
               (Index_generation_blob new)
               (Repository_data_blob repository_data)
               (root_store shared)
       \<and> local' = local\<lparr>
         root_operation    := Some Fail_publish,
         root_written_data := (if repository_store' (Index_generation_blob new) \<noteq> None
                               then (root_written_data local)(new \<mapsto> repository_data)
                               else root_written_data local),
         root_inflight     := insert (new, repository_data) (root_inflight local)
       \<rparr>
       \<and> shared' = shared\<lparr>root_store := repository_store'\<rparr>)"

text \<open>The answer @{const Publish_failed} to the caller, and the end of the write (the failure of the listener of @{text "BlobStoreRepository.writeIndexGen"}).\<close>

definition root_answer_publish_failed ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_answer_publish_failed local shared local' shared' =
    (root_operation local = Some Fail_publish
     \<and> local' = local\<lparr>root_operation := None\<rparr>
     \<and> shared' = shared)"

text \<open>
  The start of the resolution (RP-G7; the resolution that precedes a write in @{text "BlobStoreRepository.writeIndexGen"}, upstream issue 165731): the write finds the pending generation above the safe one
  and does not claim. The data of the request is dropped: the write fails after the resolution.
\<close>

definition root_start_resolution ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_start_resolution local shared local' shared' =
    (\<exists>repository_data expected.
       root_operation local = Some (Claim_generation repository_data expected)
       \<and> generation (root_metadata shared) < pending_generation (root_metadata shared)
       \<and> local' = local\<lparr>root_operation := Some Resolve_list\<rparr>
       \<and> shared' = shared)"

text \<open>
  The listing of the root blobs (@{const list_blobs_by_prefix}, which may miss blobs) and the choice
  of the greatest generation found, which must lie between the safe and the pending generation. A
  listing with no root blob (the empty repository) gives the safe generation. A listing that misses
  the highest root gives a lower generation: the resolution then copies the data forward with
  create-if-absent writes, a copy that meets an existing root restarts the resolution, and
  nothing in the clauses of the positions needs the root found to be the greatest.
\<close>

definition root_resolve_list ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_resolve_list local shared local' shared' =
    (\<exists>listed latest repository_store'.
       root_operation local = Some Resolve_list
       \<and> (listed, repository_store') \<in>
           list_blobs_by_prefix
               (\<lambda>blob_name prefix. \<exists>root_generation. blob_name = Index_generation_blob root_generation)
               ()
               (root_store shared)
       \<and> ((Index_generation_blob latest \<in> listed
           \<and> (\<forall>root_generation. Index_generation_blob root_generation \<in> listed \<longrightarrow> root_generation \<le> latest))
          \<or> ((\<forall>root_generation. Index_generation_blob root_generation \<notin> listed)
             \<and> latest = generation (root_metadata shared)))
       \<and> generation (root_metadata shared) \<le> latest
       \<and> latest \<le> pending_generation (root_metadata shared)
       \<and> local' = local\<lparr>root_operation := Some (Resolve_read latest)\<rparr>
       \<and> shared' = shared\<lparr>root_store := repository_store'\<rparr>)"

text \<open>The read of the root blob of the greatest generation found (@{text "BlobStoreRepository.getRepositoryData"} on that generation; the empty generation has none).\<close>

definition root_resolve_read ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_resolve_read local shared local' shared' =
    (\<exists>latest repository_data repository_store'.
       root_operation local = Some (Resolve_read latest)
       \<and> (if latest = empty_repo_gen
          then repository_data = empty_repository_data \<and> repository_store' = root_store shared
          else (Blob_content (Repository_data_blob repository_data), repository_store') \<in>
                 read_blob (Index_generation_blob latest) (root_store shared))
       \<and> local' = local\<lparr>root_operation := Some (Resolve_adopt latest latest repository_data)\<rparr>
       \<and> shared' = shared\<lparr>root_store := repository_store'\<rparr>)"

text \<open>
  The cluster-state task that makes the candidate the safe generation (@{text "BlobStoreRepository.writeIndexGen"}'s task that sets the safe generation), the label @{const Root_resolved}.
  When the candidate is the pending generation the resolution is over and the write that waited fails.
\<close>

definition root_resolve_adopt ::
  "generation \<Rightarrow> repository_data \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_resolve_adopt candidate repository_data local shared local' shared' =
    (\<exists>latest metadata'.
       root_operation local = Some (Resolve_adopt latest candidate repository_data)
       \<and> (True, metadata') = resolve_generation_task candidate (root_metadata shared)
       \<and> local' = local\<lparr>root_operation := (if candidate = pending_generation (root_metadata shared)
                                           then Some Fail_publish
                                           else Some (Resolve_copy latest repository_data))\<rparr>
       \<and> shared' = shared\<lparr>root_metadata := metadata'\<rparr>)"

text \<open>
  The copy of the safe data to the next generation (the first step of @{text "BlobStoreRepository.writeIndexGen"} after the resolution), a create-if-absent write. It succeeds, it
  fails (the resolution is abandoned, the blob may have landed), or the blob is already there (the
  resolution restarts).
\<close>

definition root_resolve_copy ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_resolve_copy local shared local' shared' =
    (\<exists>latest repository_data response repository_store'.
       root_operation local = Some (Resolve_copy latest repository_data)
       \<and> (response, repository_store') \<in>
           write_blob_atomic
               True
               (Index_generation_blob (generation (root_metadata shared) + 1))
               (Repository_data_blob repository_data)
               (root_store shared)
       \<and> local' = local\<lparr>
         root_operation    := (case response of
                                 Write_succeeded \<Rightarrow> Some (Resolve_adopt
                                                             latest
                                                             (generation (root_metadata shared) + 1)
                                                             repository_data)
                               | Already_exists \<Rightarrow> Some Resolve_list
                               | Write_failed \<Rightarrow> Some Fail_publish),
         root_written_data := (if root_store shared (Index_generation_blob (generation (root_metadata shared) + 1)) = None
                                  \<and> repository_store' (Index_generation_blob (generation (root_metadata shared) + 1))
                                    \<noteq> None
                               then (root_written_data local)(generation (root_metadata shared) + 1
                                                                \<mapsto> repository_data)
                               else root_written_data local),
         root_inflight     := (if response = Write_failed
                               then insert (generation (root_metadata shared) + 1, repository_data)
                                      (root_inflight local)
                               else root_inflight local)
       \<rparr>
       \<and> shared' = shared\<lparr>root_store := repository_store'\<rparr>)"

text \<open>
  The late landing of a write that was reported failed (a request of @{text "BlobStoreRepository.writeIndexGen"}'s @{text writeAtomic} that the blob store executes after it reported the failure): the store executes a request of the set in
  flight when it chooses, on the store as it is then. A create-if-absent request finds its blob
  present or absent as of the landing (@{const land_blob}). The ghost records the data when the
  blob is created.
\<close>

definition root_late_landing ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_late_landing local shared local' shared' =
    (\<exists>root_generation repository_data.
       (root_generation, repository_data) \<in> root_inflight local
       \<and> local' = local\<lparr>
         root_written_data := (if root_store shared (Index_generation_blob root_generation) = None
                               then (root_written_data local)(root_generation \<mapsto> repository_data)
                               else root_written_data local)
       \<rparr>
       \<and> shared' = shared\<lparr>
         root_store := land_blob
                           True
                           (Index_generation_blob root_generation)
                           (Repository_data_blob repository_data)
                           (root_store shared)
       \<rparr>)"

definition root_fault_step ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_event option \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_fault_step local shared event local' shared' =
    (root_protocol_step local shared event local' shared'
     \<or> (event = None
        \<and> (root_write_index_blob_failed local shared local' shared'
           \<or> root_start_resolution local shared local' shared'
           \<or> root_resolve_list local shared local' shared'
           \<or> root_resolve_read local shared local' shared'
           \<or> root_resolve_copy local shared local' shared'
           \<or> root_late_landing local shared local' shared'))
     \<or> (event = Some (Root_answered Publish_failed)
        \<and> root_answer_publish_failed local shared local' shared')
     \<or> (\<exists>candidate repository_data.
          event = Some (Root_resolved candidate repository_data)
          \<and> root_resolve_adopt candidate repository_data local shared local' shared'))"

text \<open>
  The steps of the fault rules that touch the root protocol alone: the failed write, the start of the
  resolution, the listing, the read, and the copy.
\<close>

definition root_fault_alone_step ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_fault_alone_step local shared local' shared' =
    (root_write_index_blob_failed local shared local' shared'
     \<or> root_start_resolution local shared local' shared'
     \<or> root_resolve_list local shared local' shared'
     \<or> root_resolve_read local shared local' shared'
     \<or> root_resolve_copy local shared local' shared'
     \<or> root_late_landing local shared local' shared')"

text \<open>
  The adoption of the resolved generation, as a step of the root alone. It is a joint event of the
  cluster-state task that makes the candidate the safe generation, so it is not a step of the
  system by itself.
\<close>

definition root_adopt_step ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_adopt_step local shared local' shared' =
    (\<exists>candidate repository_data. root_resolve_adopt
                                     candidate
                                     repository_data
                                     local
                                     shared
                                     local'
                                     shared')"

lemma root_adopt_step_unfold:
  assumes "root_adopt_step local shared local' shared'"
  shows "\<exists>candidate repository_data latest metadata'.
           (True, metadata') = resolve_generation_task candidate (root_metadata shared)
           \<and> shared' = shared\<lparr>root_metadata := metadata'\<rparr>
           \<and> local' = local\<lparr>root_operation := (if candidate = pending_generation (root_metadata shared)
                                              then Some Fail_publish
                                              else Some (Resolve_copy latest repository_data))\<rparr>"
proof -
  from assms obtain candidate repository_data where
    step: "root_resolve_adopt candidate repository_data local shared local' shared'"
    unfolding root_adopt_step_def by blast
  from step[unfolded root_resolve_adopt_def] show ?thesis by blast
qed

lemma root_fault_step_adopt:
  assumes "root_fault_step
               local
               shared
               (Some (Root_resolved candidate repository_data))
               local'
               shared'"
  shows "root_adopt_step local shared local' shared'"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_adopt_step_def
  by auto

lemma root_fault_step_resolved:
  assumes "root_fault_step
               local
               shared
               (Some (Root_resolved candidate repository_data))
               local'
               shared'"
  shows "root_resolve_adopt candidate repository_data local shared local' shared'"
  using assms
  unfolding root_fault_step_def root_protocol_step_def
  by auto

lemma root_adopt_step_store:
  assumes "root_adopt_step local shared local' shared'"
  shows "root_store shared' = root_store shared"
  using root_adopt_step_unfold[OF assms] by auto

lemma root_adopt_step_metadata:
  assumes "root_adopt_step local shared local' shared'"
  shows "generation (root_metadata shared) \<le> generation (root_metadata shared')
         \<and> pending_generation (root_metadata shared') = pending_generation (root_metadata shared)"
proof -
  from root_adopt_step_unfold[OF assms] obtain candidate metadata' where
    eq: "(True, metadata') = resolve_generation_task candidate (root_metadata shared)"
    and sh: "shared' = shared\<lparr>root_metadata := metadata'\<rparr>" by blast
  from eq have "generation (root_metadata shared) \<le> candidate"
    and "metadata' = (root_metadata shared)\<lparr>generation := candidate\<rparr>"
    unfolding resolve_generation_task_def by (auto split: if_splits)
  with sh show ?thesis by simp
qed

lemma root_adopt_step_no_data:
  assumes "root_adopt_step local shared local' shared'" and "root_operation local' = Some operation"
  shows "root_write_data operation = None"
proof -
  from root_adopt_step_unfold[OF assms(1)] obtain candidate latest repository_data where
    lp: "local' = local\<lparr>root_operation := (if candidate = pending_generation (root_metadata shared)
                                              then Some Fail_publish
                                              else Some (Resolve_copy latest repository_data))\<rparr>"
    by blast
  with assms(2) have "operation = Fail_publish \<or> operation = Resolve_copy latest repository_data"
    by (auto split: if_splits)
  then show ?thesis by auto
qed

text \<open>
  What the adoption does: the candidate, between the safe and the pending generation, becomes the
  safe generation, and its root blob holds the data that the step carries (RP-G7).
\<close>

lemma root_resolve_adopt_data:
  assumes "root_fault_guarantee local shared"
    and "root_resolve_adopt candidate repository_data local shared local' shared'"
  shows "generation (root_metadata shared) \<le> candidate
         \<and> candidate \<le> pending_generation (root_metadata shared)
         \<and> generation (root_metadata shared') = candidate
         \<and> pending_generation (root_metadata shared') = pending_generation (root_metadata shared)
         \<and> repository_data_at (root_store shared) candidate = Some repository_data
         \<and> root_store shared' = root_store shared"
proof -
  from assms(2)[unfolded root_resolve_adopt_def] obtain latest metadata' where
    op: "root_operation local = Some (Resolve_adopt latest candidate repository_data)"
    and eq: "(True, metadata') = resolve_generation_task candidate (root_metadata shared)"
    and sh: "shared' = shared\<lparr>root_metadata := metadata'\<rparr>" by blast
  from assms(1) op have ok: "root_resolution_ok
                                 (root_store shared)
                                 (root_metadata shared)
                                 (Resolve_adopt latest candidate repository_data)"
    by (simp add: root_fault_guarantee_def)
  from ok have bounds: "latest \<le> candidate" "generation (root_metadata shared) \<le> candidate"
    "candidate \<le> pending_generation (root_metadata shared)"
    and span: "\<forall>root_generation. latest \<le> root_generation \<longrightarrow> generation (root_metadata shared) \<le> root_generation
                \<longrightarrow> root_generation \<le> candidate
                \<longrightarrow> repository_data_at (root_store shared) root_generation = Some repository_data"
    by simp_all
  from span bounds have data: "repository_data_at (root_store shared) candidate = Some repository_data" by blast
  from eq have "metadata' = (root_metadata shared)\<lparr>generation := candidate\<rparr>"
    unfolding resolve_generation_task_def by (auto split: if_splits)
  with sh bounds(2,3) data show ?thesis by simp
qed

subsection \<open>Rules that change only the position\<close>

text \<open>
  A step that leaves the store, the register and the ghosts alone and moves the write to a position
  whose clause holds keeps the guarantee. The positions the happy path has are not changed to here.
\<close>

text \<open>
  The clause about the writes in flight is kept by a step that leaves the register alone, that only
  adds blobs that cannot make a reference missing, and that keeps the set in flight or adds one write
  that satisfies the clause.
\<close>

lemma root_inflight_ok_preserved:
  assumes ok: "root_inflight_ok local shared"
    and register: "root_metadata shared' = root_metadata shared"
    and store: "\<And>repository_data. references_present (root_store shared) repository_data
                  \<Longrightarrow> references_present (root_store shared') repository_data"
    and inflight': "root_inflight local' = root_inflight local
                    \<or> (\<exists>root_generation repository_data.
                         root_inflight local' = insert (root_generation, repository_data) (root_inflight local)
                         \<and> root_generation \<le> pending_generation (root_metadata shared)
                         \<and> empty_repo_gen < root_generation
                         \<and> (generation (root_metadata shared) < root_generation
                             \<longrightarrow> references_present (root_store shared) repository_data))"
    and settled: "\<And>operation root_generation repository_data. root_operation local' = Some operation
                    \<Longrightarrow> root_write_in_progress operation
                    \<Longrightarrow> (root_generation, repository_data) \<in> root_inflight local'
                    \<Longrightarrow> root_generation \<le> generation (root_metadata shared)"
  shows "root_inflight_ok local' shared'"
proof -
  from ok have below: "inflight_roots_below local shared"
    and present: "inflight_references_present local shared"
    and close: "pending_generation (root_metadata shared) \<le> generation (root_metadata shared) + 1"
    and nonempty: "\<And>root_generation repository_data. (root_generation, repository_data) \<in> root_inflight local
                     \<Longrightarrow> empty_repo_gen < root_generation"
    by (auto simp: root_inflight_ok_def)
  from inflight' show ?thesis
  proof
    assume same: "root_inflight local' = root_inflight local"
    show ?thesis
      unfolding root_inflight_ok_def
    proof (intro conjI allI impI)
      show "inflight_roots_below local' shared'"
        using below same register by (simp add: inflight_roots_below_def)
      show "inflight_references_present local' shared'"
      proof -
        have "\<And>root_generation repository_data. (root_generation, repository_data) \<in> root_inflight local
                \<Longrightarrow> generation (root_metadata shared) < root_generation
                \<Longrightarrow> references_present (root_store shared') repository_data"
          using present store by (auto simp: inflight_references_present_def)
        then show ?thesis using same register by (auto simp: inflight_references_present_def)
      qed
      show "pending_generation (root_metadata shared') \<le> generation (root_metadata shared') + 1"
        using close register by simp
      fix root_generation repository_data
      assume "(root_generation, repository_data) \<in> root_inflight local'"
      with same nonempty show "empty_repo_gen < root_generation" by simp
    next
      fix operation root_generation repository_data
      assume "root_operation local' = Some operation" "root_write_in_progress operation"
        "(root_generation, repository_data) \<in> root_inflight local'"
      from settled[OF this] register show "root_generation \<le> generation (root_metadata shared')" by simp
    qed
  next
    assume "\<exists>root_generation repository_data.
              root_inflight local' = insert (root_generation, repository_data) (root_inflight local)
              \<and> root_generation \<le> pending_generation (root_metadata shared)
              \<and> empty_repo_gen < root_generation
              \<and> (generation (root_metadata shared) < root_generation
                  \<longrightarrow> references_present (root_store shared) repository_data)"
    then obtain new_generation new_data where
      insert': "root_inflight local' = insert (new_generation, new_data) (root_inflight local)"
      and new_below: "new_generation \<le> pending_generation (root_metadata shared)"
      and new_nonempty: "empty_repo_gen < new_generation"
      and new_present: "generation (root_metadata shared) < new_generation
                        \<longrightarrow> references_present (root_store shared) new_data"
      by blast
    show ?thesis
      unfolding root_inflight_ok_def
    proof (intro conjI allI impI)
      show "inflight_roots_below local' shared'"
        using below insert' new_below register by (auto simp: inflight_roots_below_def)
      show "inflight_references_present local' shared'"
        using present store new_present insert' register
        by (auto simp: inflight_references_present_def)
      show "pending_generation (root_metadata shared') \<le> generation (root_metadata shared') + 1"
        using close register by simp
      fix root_generation repository_data
      assume "(root_generation, repository_data) \<in> root_inflight local'"
      with insert' nonempty new_nonempty show "empty_repo_gen < root_generation" by auto
    next
      fix operation root_generation repository_data
      assume "root_operation local' = Some operation" "root_write_in_progress operation"
        "(root_generation, repository_data) \<in> root_inflight local'"
      from settled[OF this] register show "root_generation \<le> generation (root_metadata shared')" by simp
    qed
  qed
qed

lemma fault_guarantee_position:
  assumes "root_fault_guarantee local shared"
    and "root_store shared' = root_store shared" "root_metadata shared' = root_metadata shared"
    and "root_written_data local' = root_written_data local"
    and "root_claimed_generations local' = root_claimed_generations local"
    and "root_index_blob_written_twice local' = root_index_blob_written_twice local"
    and "\<And>operation. root_operation local' = Some operation
           \<Longrightarrow> root_write_ok (root_store shared) (root_metadata shared) operation
             \<and> root_resolution_ok (root_store shared) (root_metadata shared) operation"
    and "root_inflight local' = root_inflight local
         \<or> (\<exists>root_generation repository_data.
              root_inflight local' = insert (root_generation, repository_data) (root_inflight local)
              \<and> root_generation \<le> pending_generation (root_metadata shared)
              \<and> empty_repo_gen < root_generation
              \<and> (generation (root_metadata shared) < root_generation
                  \<longrightarrow> references_present (root_store shared) repository_data))"
    and "\<And>operation root_generation repository_data. root_operation local' = Some operation
           \<Longrightarrow> root_write_in_progress operation
           \<Longrightarrow> (root_generation, repository_data) \<in> root_inflight local'
           \<Longrightarrow> root_generation \<le> generation (root_metadata shared)"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    and inflight_ok: "root_inflight_ok local shared"
    by (simp_all add: root_fault_guarantee_def)
  have inflight_ok': "root_inflight_ok local' shared'"
    by (rule root_inflight_ok_preserved[OF inflight_ok assms(3) _ assms(8) assms(9)])
      (simp add: assms(2))
  have "root_guarantee local' shared'"
    by (rule guarantee_with_operation[OF base assms(2,3,4,5,6)]) (use assms(7) in blast)
  moreover have "written_roots_present local' shared'"
    using written assms(2,3,4) by (simp add: written_roots_present_def)
  ultimately show ?thesis
    using unresolved assms(2,3,7) inflight_ok' by (auto simp: root_fault_guarantee_def)
qed

lemma root_start_resolution_guarantee:
  assumes "root_fault_guarantee local shared" and "root_start_resolution local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
  using assms(2)
  by (intro fault_guarantee_position[OF assms(1)]) (auto simp: root_start_resolution_def)

lemma root_answer_publish_failed_guarantee:
  assumes "root_fault_guarantee local shared" and "root_answer_publish_failed
                                                       local
                                                       shared
                                                       local'
                                                       shared'"
  shows "root_fault_guarantee local' shared'"
  using assms(2)
  by (intro fault_guarantee_position[OF assms(1)]) (auto simp: root_answer_publish_failed_def)

lemma root_resolve_list_guarantee:
  assumes "root_fault_guarantee local shared" and "root_resolve_list local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain listed latest repository_store' where
    operation: "root_operation local = Some Resolve_list"
    and listing: "(listed, repository_store') \<in>
        list_blobs_by_prefix
            (\<lambda>blob_name prefix. \<exists>root_generation. blob_name = Index_generation_blob root_generation)
            ()
            (root_store shared)"
    and choice: "(Index_generation_blob latest \<in> listed
                  \<and> (\<forall>root_generation. Index_generation_blob root_generation \<in> listed \<longrightarrow> root_generation \<le> latest))
                 \<or> ((\<forall>root_generation. Index_generation_blob root_generation \<notin> listed)
                    \<and> latest = generation (root_metadata shared))"
    and lower: "generation (root_metadata shared) \<le> latest"
    and upper: "latest \<le> pending_generation (root_metadata shared)"
    and local': "local' = local\<lparr>root_operation := Some (Resolve_read latest)\<rparr>"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_resolve_list_def)
  from listing have store: "repository_store' = root_store shared"
    and listed: "listed \<subseteq> {blob_name. root_store shared blob_name \<noteq> None
                           \<and> (\<exists>root_generation. blob_name = Index_generation_blob root_generation)}"
    by (auto simp: list_blobs_by_prefix_def)
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    by (simp_all add: root_fault_guarantee_def)
  from base have written: "roots_are_written_data local shared"
    and intact: "root_safe_generation_intact shared"
    by (simp_all add: root_guarantee_def)
  have data: "repository_data_at (root_store shared) latest \<noteq> None"
  proof (rule disjE[OF choice])
    assume "Index_generation_blob latest \<in> listed
            \<and> (\<forall>root_generation. Index_generation_blob root_generation \<in> listed \<longrightarrow> root_generation \<le> latest)"
    then obtain content where "root_store shared (Index_generation_blob latest) = Some content"
      using listed by auto
    with written obtain repository_data where
      "content = Repository_data_blob repository_data"
      by (auto simp: roots_are_written_data_def)
    with \<open>root_store shared (Index_generation_blob latest) = Some content\<close>
    show ?thesis
      by (simp add: repository_data_at_def)
  next
    assume "(\<forall>root_generation. Index_generation_blob root_generation \<notin> listed)
            \<and> latest = generation (root_metadata shared)"
    with intact show ?thesis by (auto simp: root_safe_generation_intact_def intact_def)
  qed
  show ?thesis
    unfolding shared' local' store
    using assms(1) lower upper data operation
    by (intro fault_guarantee_position[OF assms(1)]) (auto simp: shared' local' store)
qed

lemma root_resolve_read_guarantee:
  assumes "root_fault_guarantee local shared" and "root_resolve_read local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain latest repository_data repository_store' where
    operation: "root_operation local = Some (Resolve_read latest)"
    and read: "if latest = empty_repo_gen
          then repository_data = empty_repository_data \<and> repository_store' = root_store shared
          else (Blob_content (Repository_data_blob repository_data), repository_store') \<in>
                 read_blob (Index_generation_blob latest) (root_store shared)"
    and local': "local' = local\<lparr>root_operation := Some (Resolve_adopt latest latest repository_data)\<rparr>"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_resolve_read_def)
  from read have store: "repository_store' = root_store shared"
    by (auto simp: read_blob_def split: if_splits)
  from read have data: "repository_data_at (root_store shared) latest = Some repository_data"
    by (auto simp: read_blob_def repository_data_at_def split: if_splits option.splits blob_content.splits
        read_response.splits)
  from assms(1) operation have ok: "generation (root_metadata shared) \<le> latest"
    "latest \<le> pending_generation (root_metadata shared)"
    by (auto simp: root_fault_guarantee_def)
  show ?thesis
    using assms(1) ok data
    by (intro fault_guarantee_position[OF assms(1)]) (auto simp: shared' local' store)
qed

lemma root_resolve_adopt_guarantee:
  assumes "root_fault_guarantee local shared"
    and "root_resolve_adopt candidate repository_data local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain latest metadata' where
    operation: "root_operation local = Some (Resolve_adopt latest candidate repository_data)"
    and task: "(True, metadata') = resolve_generation_task candidate (root_metadata shared)"
    and local': "local' = local\<lparr>root_operation := (if candidate = pending_generation (root_metadata shared)
                                           then Some Fail_publish
                                           else Some (Resolve_copy latest repository_data))\<rparr>"
    and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
    by (auto simp: root_resolve_adopt_def)
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    and ok: "root_resolution_ok
                 (root_store shared)
                 (root_metadata shared)
                 (Resolve_adopt latest candidate repository_data)"
    using operation by (auto simp: root_fault_guarantee_def)
  from ok have bounds: "latest \<le> candidate" "generation (root_metadata shared) \<le> candidate"
    "candidate \<le> pending_generation (root_metadata shared)"
    and data: "\<And>root_generation. latest \<le> root_generation
                \<Longrightarrow> generation (root_metadata shared) \<le> root_generation
                \<Longrightarrow> root_generation \<le> candidate
                \<Longrightarrow> repository_data_at (root_store shared) root_generation = Some repository_data"
    by auto
  from task bounds have metadata': "metadata' = (root_metadata shared)\<lparr>generation := candidate\<rparr>"
    by (auto simp: resolve_generation_task_def split: if_splits)
  from base have ordered: "generations_ordered (root_metadata shared)"
    and above: "roots_not_above_pending local shared"
    and written_data: "roots_are_written_data local shared"
    and intact: "root_safe_generation_intact shared"
    and twice: "\<not> root_index_blob_written_twice local"
    by (simp_all add: root_guarantee_def)
  have candidate_intact: "intact (root_store shared) candidate"
  proof (cases "candidate = generation (root_metadata shared)")
    case True
    with intact show ?thesis by (simp add: root_safe_generation_intact_def)
  next
    case False
    with bounds(2) have lt: "generation (root_metadata shared) < candidate" by simp
    from ordered lt have not_empty: "candidate \<noteq> empty_repo_gen"
      by (simp add: generations_ordered_def)
    from data[of candidate] bounds(1,2) have "repository_data_at (root_store shared) candidate = Some repository_data"
      by simp
    then have "root_store shared (Index_generation_blob candidate) \<noteq> None"
      using not_empty by (auto simp: repository_data_at_def split: if_splits option.splits)
    with unresolved lt bounds(3) show ?thesis by (simp add: unresolved_intact_def)
  qed
  have guarantee: "root_guarantee local' shared'"
    unfolding root_guarantee_def
  proof (intro conjI allI impI)
    show "generations_ordered (root_metadata shared')"
      using ordered bounds shared' metadata' by (simp add: generations_ordered_def)
    show "roots_not_above_pending local' shared'"
      using above shared' metadata' local' by (auto simp: roots_not_above_pending_def split: if_splits)
    show "roots_are_written_data local' shared'"
      using written_data shared' local' by (simp add: roots_are_written_data_def)
    show "root_safe_generation_intact shared'"
      using candidate_intact shared' metadata' by (simp add: root_safe_generation_intact_def)
    show "\<not> root_index_blob_written_twice local'" using twice local' by simp
    fix operation'
    assume "root_operation local' = Some operation'"
    with local' show "root_write_ok (root_store shared') (root_metadata shared') operation'"
      by (auto split: if_splits)
  qed
  have "unresolved_intact (root_store shared') (root_metadata shared')"
    using unresolved shared' metadata' bounds by (simp add: unresolved_intact_def)
  moreover have "written_roots_present local' shared'"
    using written shared' metadata' local' bounds by (simp add: written_roots_present_def)
  moreover have "\<forall>operation'. root_operation local' = Some operation'
      \<longrightarrow> root_resolution_ok (root_store shared') (root_metadata shared') operation'"
    using local' shared' metadata' bounds data by (auto split: if_splits)
  moreover have "root_inflight_ok local' shared'"
  proof -
    from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
    from infl have close: "pending_generation (root_metadata shared) \<le> generation (root_metadata shared) + 1"
      by (simp add: root_inflight_ok_def)
    show ?thesis
      using infl bounds close local' shared' metadata'
      by (auto simp: root_inflight_ok_def inflight_roots_below_def inflight_references_present_def
          split: if_splits)
  qed
  ultimately show ?thesis using guarantee by (simp add: root_fault_guarantee_def)
qed

subsection \<open>Rules that write a root blob\<close>

lemma unresolved_intact_root_write:
  assumes "unresolved_intact repository_store metadata"
    and "repository_store (Index_generation_blob new) = None"
    and "references_present repository_store repository_data"
    and "new \<noteq> empty_repo_gen"
  shows "unresolved_intact
           (repository_store(Index_generation_blob new \<mapsto> Repository_data_blob repository_data))
           metadata"
  unfolding unresolved_intact_def
proof (intro allI impI)
  fix root_generation
  assume lower: "generation metadata < root_generation"
    and upper: "root_generation \<le> pending_generation metadata"
    and present: "(repository_store(Index_generation_blob new \<mapsto> Repository_data_blob repository_data))
                    (Index_generation_blob root_generation) \<noteq> None"
  show "intact (repository_store(Index_generation_blob new \<mapsto> Repository_data_blob repository_data))
               root_generation"
  proof (cases "root_generation = new")
    case True
    have "reachable_blobs (repository_store(Index_generation_blob new \<mapsto> Repository_data_blob repository_data))
            repository_data = reachable_blobs repository_store repository_data"
      by (rule reachable_blobs_root_write)
    with assms(3,4) True show ?thesis
      by (auto simp: intact_def references_present_def present_blobs_def repository_data_at_def)
  next
    case False
    with present have "repository_store (Index_generation_blob root_generation) \<noteq> None" by simp
    with assms(1) lower upper have "intact repository_store root_generation"
      by (simp add: unresolved_intact_def)
    from intact_root_write[OF this False] show ?thesis by simp
  qed
qed

text \<open>
  A write at the position that writes the root blob, when the blob lands (it was written, or the
  store failed after writing it), leaves the guarantee, whatever position the write moves to,
  provided the clause of that position holds.
\<close>

lemma fault_guarantee_landed:
  assumes "root_fault_guarantee local shared"
    and "root_operation local = Some (Write_root_blob repository_data expected new)"
    and "root_store shared' = (root_store shared)(Index_generation_blob new \<mapsto> Repository_data_blob repository_data)"
    and "root_metadata shared' = root_metadata shared"
    and "root_written_data local' = (root_written_data local)(new \<mapsto> repository_data)"
    and "root_claimed_generations local' = root_claimed_generations local"
    and "root_index_blob_written_twice local' = root_index_blob_written_twice local"
    and "\<And>operation. root_operation local' = Some operation
           \<Longrightarrow> root_write_ok (root_store shared') (root_metadata shared') operation
             \<and> root_resolution_ok (root_store shared') (root_metadata shared') operation"
    and "root_inflight local' = root_inflight local
         \<or> root_inflight local' = insert (new, repository_data) (root_inflight local)"
    and "\<And>operation. root_operation local' = Some operation \<Longrightarrow> root_write_in_progress operation
           \<Longrightarrow> root_inflight local' = root_inflight local"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    by (simp_all add: root_fault_guarantee_def)
  from root_guarantee_operation[OF base assms(2), unfolded root_write_ok.simps]
  have ok: "expected = generation (root_metadata shared)" "new = pending_generation (root_metadata shared)"
    "expected < new" "roots_below (root_store shared) new"
    "references_present (root_store shared) repository_data"
    by blast+
  from ok(4) have absent: "root_store shared (Index_generation_blob new) = None"
    by (auto simp: roots_below_def)
  from base have ordered: "generations_ordered (root_metadata shared)"
    and above: "roots_not_above_pending local shared"
    and written_data: "roots_are_written_data local shared"
    and intact: "root_safe_generation_intact shared"
    and twice: "\<not> root_index_blob_written_twice local"
    by (simp_all add: root_guarantee_def)
  have guarantee: "root_guarantee local' shared'"
    unfolding root_guarantee_def
  proof (intro conjI allI impI)
    show "generations_ordered (root_metadata shared')" using ordered assms(4) by simp
    show "roots_not_above_pending local' shared'"
      using above assms(3,4,6) ok(2) by (auto simp: roots_not_above_pending_def split: if_splits)
    show "roots_are_written_data local' shared'"
      using written_data assms(3,5) by (auto simp: roots_are_written_data_def split: if_splits)
    show "root_safe_generation_intact shared'"
      using intact_root_write[of "root_store shared" "generation (root_metadata shared)" new
          "Repository_data_blob repository_data"] intact ok assms(3,4)
      by (simp add: root_safe_generation_intact_def)
    show "\<not> root_index_blob_written_twice local'" using twice assms(7) by simp
    fix operation'
    assume "root_operation local' = Some operation'"
    from assms(8)[OF this] show "root_write_ok
                                     (root_store shared')
                                     (root_metadata shared')
                                     operation'"
      by simp
  qed
  from ordered ok(1,3) have not_empty: "new \<noteq> empty_repo_gen"
    by (simp add: generations_ordered_def)
  have "unresolved_intact (root_store shared') (root_metadata shared')"
    using unresolved_intact_root_write[OF unresolved absent ok(5) not_empty] assms(3,4) by simp
  moreover have "written_roots_present local' shared'"
    using written assms(3,4,5) absent
    by (auto simp: written_roots_present_def split: if_splits)
  moreover have "root_inflight_ok local' shared'"
  proof -
    from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
    have settled_old: "\<And>root_generation repository_data'. (root_generation, repository_data') \<in> root_inflight local
        \<Longrightarrow> root_generation \<le> generation (root_metadata shared)"
      using infl assms(2) by (auto simp: root_inflight_ok_def)
    show ?thesis
    proof (rule root_inflight_ok_preserved[OF infl assms(4)])
      fix repository_data'
      assume "references_present (root_store shared) repository_data'"
      with references_present_root_write[OF this, of "Repository_data_blob repository_data" new]
      show "references_present (root_store shared') repository_data'" using assms(3) by simp
    next
      from assms(9) show "root_inflight local' = root_inflight local
                          \<or> (\<exists>root_generation repository_data'.
                               root_inflight local' = insert (root_generation, repository_data') (root_inflight local)
                               \<and> root_generation \<le> pending_generation (root_metadata shared)
                               \<and> empty_repo_gen < root_generation
                               \<and> (generation (root_metadata shared) < root_generation
                                   \<longrightarrow> references_present (root_store shared) repository_data'))"
      proof (elim disjE)
        assume "root_inflight local' = root_inflight local"
        then show ?thesis by simp
      next
        assume ins: "root_inflight local' = insert (new, repository_data) (root_inflight local)"
        from ordered ok(1,3) have "empty_repo_gen < new" by (simp add: generations_ordered_def)
        with ins ok(2,5) show ?thesis by auto
      qed
    next
      fix operation root_generation repository_data'
      assume "root_operation local' = Some operation" "root_write_in_progress operation"
        "(root_generation, repository_data') \<in> root_inflight local'"
      from assms(10)[OF this(1,2)] this(3) settled_old
      show "root_generation \<le> generation (root_metadata shared)"
        by simp
    qed
  qed
  ultimately show ?thesis
    using guarantee assms(8) by (auto simp: root_fault_guarantee_def)
qed

lemma root_write_index_blob_failed_guarantee:
  assumes "root_fault_guarantee local shared" and "root_write_index_blob_failed
                                                       local
                                                       shared
                                                       local'
                                                       shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected new repository_store' where
    operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
    and failed: "(Write_failed, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and local': "local' = local\<lparr>
      root_operation    := Some Fail_publish,
      root_written_data := (if repository_store' (Index_generation_blob new) \<noteq> None
                            then (root_written_data local)(new \<mapsto> repository_data)
                            else root_written_data local),
      root_inflight     := insert (new, repository_data) (root_inflight local)
    \<rparr>"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_write_index_blob_failed_def)
  from assms(1) have base: "root_guarantee local shared" by (simp add: root_fault_guarantee_def)
  from root_guarantee_operation[OF base operation, unfolded root_write_ok.simps]
  have "roots_below (root_store shared) new" by blast
  then have absent: "root_store shared (Index_generation_blob new) = None"
    by (auto simp: roots_below_def)
  from root_guarantee_operation[OF base operation, unfolded root_write_ok.simps]
  have ok: "expected = generation (root_metadata shared)" "new = pending_generation (root_metadata shared)"
    "expected < new" "references_present (root_store shared) repository_data"
    by blast+
  from base have "empty_repo_gen \<le> generation (root_metadata shared)"
    by (simp add: root_guarantee_def generations_ordered_def)
  with ok(1,3) have new_nonempty: "empty_repo_gen < new" by simp
  have inflight_ins: "root_inflight local' = insert (new, repository_data) (root_inflight local)"
    by (simp add: local')
  have inflight_new: "root_inflight local' = root_inflight local
                      \<or> (\<exists>root_generation repository_data'.
                           root_inflight local' = insert (root_generation, repository_data') (root_inflight local)
                           \<and> root_generation \<le> pending_generation (root_metadata shared)
                           \<and> empty_repo_gen < root_generation
                           \<and> (generation (root_metadata shared) < root_generation
                               \<longrightarrow> references_present (root_store shared) repository_data'))"
    using inflight_ins ok new_nonempty by auto
  have settled: "\<And>operation. root_operation local' = Some operation \<Longrightarrow> root_write_in_progress operation
      \<Longrightarrow> False"
    by (simp add: local')
  from write_blob_atomic_failed[OF failed] absent
  have cases: "repository_store' = root_store shared
               \<or> repository_store' = (root_store shared)(Index_generation_blob new \<mapsto> Repository_data_blob repository_data)"
    by (auto simp: write_blob_effect_def)
  from cases show ?thesis
  proof
    assume same: "repository_store' = root_store shared"
    show ?thesis
      using absent same inflight_new settled
      by (intro fault_guarantee_position[OF assms(1)]) (auto simp: local' shared')
  next
    assume landed: "repository_store' = (root_store shared)(Index_generation_blob new
                                                            \<mapsto> Repository_data_blob repository_data)"
    show ?thesis
      using landed inflight_ins settled
      by (intro fault_guarantee_landed[OF assms(1) operation]) (auto simp: local' shared')
  qed
qed

end
