theory Root_Protocol_Faults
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
  The write of the root blob, when the store fails (RP-G4). The blob may or may not have been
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

text \<open>The answer @{const Publish_failed} to the caller, and the end of the write.\<close>

definition root_answer_publish_failed ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_answer_publish_failed local shared local' shared' =
    (root_operation local = Some Fail_publish
     \<and> local' = local\<lparr>root_operation := None\<rparr>
     \<and> shared' = shared)"

text \<open>
  The start of the resolution (RP-G7): the write finds the pending generation above the safe one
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
  The listing of the root blobs (@{const list_blobs_by_prefix}, consistent in the recovery path,
  A8) and the choice of the greatest generation found, which must lie between the safe and the
  pending generation. A listing with no root blob (the empty repository) gives the safe
  generation.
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

text \<open>The read of the root blob of the greatest generation (the empty generation has none).\<close>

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
  The cluster-state task that makes the candidate the safe generation, the label @{const Root_resolved}.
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
  The copy of the safe data to the next generation, a create-if-absent write. It succeeds, it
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
  The late landing of a write that was reported failed: the store executes a request of the set in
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
    and listed: "listed = {blob_name. root_store shared blob_name \<noteq> None
                           \<and> (\<exists>root_generation. blob_name = Index_generation_blob root_generation)}"
    by (auto simp: list_blobs_by_prefix_def)
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    by (simp_all add: root_fault_guarantee_def)
  from base have written: "roots_are_written_data local shared"
    and intact: "root_safe_generation_intact shared"
    by (simp_all add: root_guarantee_def)
  have above: "\<forall>root_generation. latest < root_generation
                 \<longrightarrow> root_store shared (Index_generation_blob root_generation) = None"
    using choice listed by auto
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
    using assms(1) lower upper above data operation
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

subsection \<open>The copy of the resolution\<close>

lemma root_resolve_copy_guarantee:
  assumes "root_fault_guarantee local shared" and "root_resolve_copy local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain latest repository_data response repository_store' where
    operation: "root_operation local = Some (Resolve_copy latest repository_data)"
    and wrote: "(response, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob (generation (root_metadata shared) + 1))
            (Repository_data_blob repository_data)
            (root_store shared)"
    and local': "local' = local\<lparr>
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
    \<rparr>"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_resolve_copy_def)
  let ?next = "generation (root_metadata shared) + 1"
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    and ok: "root_resolution_ok
                 (root_store shared)
                 (root_metadata shared)
                 (Resolve_copy latest repository_data)"
    using operation by (auto simp: root_fault_guarantee_def)
  from ok have bounds: "latest \<le> generation (root_metadata shared)"
    "generation (root_metadata shared) < pending_generation (root_metadata shared)"
    and data: "repository_data_at (root_store shared) (generation (root_metadata shared)) = Some repository_data"
    by auto
  from base have ordered: "generations_ordered (root_metadata shared)"
    and above: "roots_not_above_pending local shared"
    and written_data: "roots_are_written_data local shared"
    and intact: "root_safe_generation_intact shared"
    and twice: "\<not> root_index_blob_written_twice local"
    by (simp_all add: root_guarantee_def)
  from intact data have present: "references_present (root_store shared) repository_data"
    by (auto simp: root_safe_generation_intact_def intact_def references_present_def)
  from ordered have not_empty: "?next \<noteq> empty_repo_gen" by (simp add: generations_ordered_def)
  from wrote have outcomes:
    "(response = Write_succeeded
      \<and> root_store shared (Index_generation_blob ?next) = None
      \<and> repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data))
     \<or> (response = Write_failed \<and> repository_store' = root_store shared)
     \<or> (response = Write_failed
        \<and> root_store shared (Index_generation_blob ?next) = None
        \<and> repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data))
     \<or> (response = Already_exists \<and> repository_store' = root_store shared)"
    by (auto simp: write_blob_atomic_def write_blob_effect_def write_blob_response_def split: if_splits)
  from root_inflight_okI[OF assms(1)] have close: "pending_generation (root_metadata shared) \<le> generation (root_metadata shared) + 1"
    by (simp add: root_inflight_ok_def)
  have inflight_copy: "root_inflight local' = root_inflight local
                       \<or> (\<exists>root_generation repository_data'.
                            root_inflight local' = insert (root_generation, repository_data') (root_inflight local)
                            \<and> root_generation \<le> pending_generation (root_metadata shared)
                            \<and> empty_repo_gen < root_generation
                            \<and> (generation (root_metadata shared) < root_generation
                                \<longrightarrow> references_present (root_store shared) repository_data'))"
  proof (cases "response = Write_failed")
    case True
    then have ins: "root_inflight local' = insert (?next, repository_data) (root_inflight local)"
      using local' by simp
    from bounds(2) have "?next \<le> pending_generation (root_metadata shared)" by simp
    moreover from ordered have "empty_repo_gen < ?next" by (simp add: generations_ordered_def)
    ultimately show ?thesis using ins present by blast
  next
    case False
    then show ?thesis using local' by simp
  qed
  have landed: "root_store shared (Index_generation_blob ?next) = None
      \<Longrightarrow> repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data)
      \<Longrightarrow> response \<noteq> Already_exists
      \<Longrightarrow> root_fault_guarantee local' shared'"
  proof -
    assume absent: "root_store shared (Index_generation_blob ?next) = None"
      and landed: "repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data)"
      and response: "response \<noteq> Already_exists"
    have local'': "root_written_data local' = (root_written_data local)(?next \<mapsto> repository_data)"
      using local' landed response absent by simp
    have position: "root_operation local' = Some (Resolve_adopt latest ?next repository_data)
                    \<or> root_operation local' = Some Fail_publish"
      using local' outcomes response by (auto split: write_response.splits)
    have guarantee: "root_guarantee local' shared'"
      unfolding root_guarantee_def
    proof (intro conjI allI impI)
      show "generations_ordered (root_metadata shared')" using ordered shared' by simp
      show "roots_not_above_pending local' shared'"
        using above shared' landed local' bounds(2)
        by (auto simp: roots_not_above_pending_def split: if_splits)
      show "roots_are_written_data local' shared'"
        using written_data shared' landed local'' by (auto simp: roots_are_written_data_def split: if_splits)
      show "root_safe_generation_intact shared'"
        using intact_root_write[of "root_store shared" "generation (root_metadata shared)" ?next
            "Repository_data_blob repository_data"] intact shared' landed
        by (simp add: root_safe_generation_intact_def)
      show "\<not> root_index_blob_written_twice local'" using twice local' by simp
      fix operation'
      assume "root_operation local' = Some operation'"
      with position show "root_write_ok (root_store shared') (root_metadata shared') operation'" by auto
    qed
    have "unresolved_intact (root_store shared') (root_metadata shared')"
      using unresolved_intact_root_write[OF unresolved absent present not_empty] landed shared' by simp
    moreover have "written_roots_present local' shared'"
      using written landed shared' local'' absent
      by (auto simp: written_roots_present_def split: if_splits)
    moreover have "\<forall>operation'. root_operation local' = Some operation'
        \<longrightarrow> root_resolution_ok (root_store shared') (root_metadata shared') operation'"
    proof (intro allI impI)
      fix operation'
      assume "root_operation local' = Some operation'"
      with position consider (adopt) "operation' = Resolve_adopt latest ?next repository_data"
        | (fail) "operation' = Fail_publish" by auto
      then show "root_resolution_ok (root_store shared') (root_metadata shared') operation'"
      proof cases
        case adopt
        have "\<And>root_generation. latest \<le> root_generation
                \<Longrightarrow> generation (root_metadata shared') \<le> root_generation
                \<Longrightarrow> root_generation \<le> ?next
                \<Longrightarrow> repository_data_at (root_store shared') root_generation = Some repository_data"
        proof -
          fix root_generation
          assume lower: "latest \<le> root_generation" and upper: "root_generation \<le> ?next"
            and safe_lower: "generation (root_metadata shared') \<le> root_generation"
          show "repository_data_at (root_store shared') root_generation = Some repository_data"
          proof (cases "root_generation = ?next")
            case True
            with landed shared' not_empty show ?thesis by (simp add: repository_data_at_def)
          next
            case False
            with upper have "root_generation \<le> generation (root_metadata shared)" by simp
            from ok lower safe_lower shared' this have old: "repository_data_at (root_store shared) root_generation = Some repository_data"
              by simp
            from False landed shared' have "root_generation \<noteq> empty_repo_gen \<longrightarrow>
                root_store shared' (Index_generation_blob root_generation)
                  = root_store shared (Index_generation_blob root_generation)" by simp
            from repository_data_at_same_root[where repository_store'="root_store shared'"
                and repository_store="root_store shared" and root_generation=root_generation, OF this]
              old shared' show ?thesis by simp
          qed
        qed
        then show ?thesis
          using adopt bounds shared' by simp
      qed simp
    qed
    moreover have "root_inflight_ok local' shared'"
    proof -
      from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
      have none_in_progress: "\<And>operation. root_operation local' = Some operation
          \<Longrightarrow> root_write_in_progress operation \<Longrightarrow> False"
        using position by auto
      show ?thesis
      proof (rule root_inflight_ok_preserved[OF infl])
        show "root_metadata shared' = root_metadata shared" using shared' by simp
      next
        fix repository_data'
        assume "references_present (root_store shared) repository_data'"
        from references_present_root_write[OF this, of "Repository_data_blob repository_data" ?next]
        show "references_present (root_store shared') repository_data'" using landed shared' by simp
      next
        show "root_inflight local' = root_inflight local
              \<or> (\<exists>root_generation repository_data'.
                   root_inflight local' = insert (root_generation, repository_data') (root_inflight local)
                   \<and> root_generation \<le> pending_generation (root_metadata shared)
                   \<and> empty_repo_gen < root_generation
                   \<and> (generation (root_metadata shared) < root_generation
                       \<longrightarrow> references_present (root_store shared) repository_data'))"
          by (rule inflight_copy)
      next
        fix operation root_generation repository_data'
        assume "root_operation local' = Some operation" "root_write_in_progress operation"
        from none_in_progress[OF this] show "root_generation \<le> generation (root_metadata shared)" by simp
      qed
    qed
    ultimately show ?thesis using guarantee by (simp add: root_fault_guarantee_def)
  qed
  from outcomes show ?thesis
  proof (elim disjE conjE)
    assume "response = Write_succeeded" "root_store shared (Index_generation_blob ?next) = None"
      "repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data)"
    then show ?thesis by (intro landed) simp_all
  next
    assume "response = Write_failed" and same: "repository_store' = root_store shared"
    then show ?thesis
      using same bounds inflight_copy
      by (intro fault_guarantee_position[OF assms(1)]) (auto simp: local' shared')
  next
    assume "response = Write_failed" "root_store shared (Index_generation_blob ?next) = None"
      "repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data)"
    then show ?thesis by (intro landed) simp_all
  next
    assume "response = Already_exists" and same: "repository_store' = root_store shared"
    then show ?thesis
      using same bounds inflight_copy
      by (intro fault_guarantee_position[OF assms(1)]) (auto simp: local' shared')
  qed
qed

subsection \<open>The rules of the happy path\<close>

text \<open>
  The extra clauses survive the rules that take the write from the request to the commit. Only
  the claim and the commit change the range of generations above the safe one, and the write of
  the root blob changes the store at the root blob of the pending generation.
\<close>

lemma root_start_write_index_gen_fault_guarantee:
  assumes "root_fault_guarantee local shared"
    and "root_start_write_index_gen repository_data expected local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
  using assms(2)
  by (intro fault_guarantee_position[OF assms(1)])
    (auto simp: root_start_write_index_gen_def references_present_def
      dest: root_guarantee_operation[OF conjunct1[OF assms(1)[unfolded root_fault_guarantee_def]]])

lemma root_ensure_safe_generation_exists_fault_guarantee:
  assumes "root_fault_guarantee local shared"
    and "root_ensure_safe_generation_exists local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected new where
    operation: "root_operation local = Some (Ensure_root_exists repository_data expected new)"
    by (auto simp: root_ensure_safe_generation_exists_def)
  from assms(1) have base: "root_guarantee local shared" by (simp add: root_fault_guarantee_def)
  have "root_guarantee local' shared'"
    by (rule root_ensure_safe_generation_exists_guarantee[OF base assms(2)])
  moreover from assms(2) operation have same:
    "root_store shared' = root_store shared" "root_metadata shared' = root_metadata shared"
    "root_written_data local' = root_written_data local"
    "root_inflight local' = root_inflight local"
    "root_operation local' = Some (Write_root_blob repository_data expected new)
     \<or> root_operation local' = Some (Mark_root_corrupted expected)"
    by (auto simp: root_ensure_safe_generation_exists_def blob_exists_def split: if_splits)
  moreover have "root_inflight_ok local' shared'"
  proof -
    from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
    show ?thesis
    proof (rule root_inflight_ok_preserved[OF infl])
      show "root_metadata shared' = root_metadata shared" using same(2) .
    next
      fix repository_data'
      assume "references_present (root_store shared) repository_data'"
      then show "references_present (root_store shared') repository_data'" using same(1) by simp
    next
      show "root_inflight local' = root_inflight local
            \<or> (\<exists>root_generation repository_data'.
                 root_inflight local' = insert (root_generation, repository_data') (root_inflight local)
                 \<and> root_generation \<le> pending_generation (root_metadata shared)
                 \<and> empty_repo_gen < root_generation
                 \<and> (generation (root_metadata shared) < root_generation
                     \<longrightarrow> references_present (root_store shared) repository_data'))"
        using same(4) by simp
    next
      fix operation' root_generation repository_data'
      assume "root_operation local' = Some operation'" "root_write_in_progress operation'"
        "(root_generation, repository_data') \<in> root_inflight local'"
      from infl operation have old: "\<And>g D. (g, D) \<in> root_inflight local
          \<Longrightarrow> g \<le> generation (root_metadata shared)"
        by (auto simp: root_inflight_ok_def)
      from \<open>(root_generation, repository_data') \<in> root_inflight local'\<close> same(4)
      have member: "(root_generation, repository_data') \<in> root_inflight local"
        by (metis \<open>(root_generation, repository_data') \<in> root_inflight local'\<close> same(4))
      have bound: "root_generation \<le> generation (root_metadata shared)" by (rule old[OF member])
      show "root_generation \<le> generation (root_metadata shared)" by (rule bound)
    qed
  qed
  ultimately show ?thesis
    using assms(1) base
    by (auto simp: root_fault_guarantee_def written_roots_present_def)
qed

lemma root_set_pending_generation_fault_guarantee:
  assumes "root_fault_guarantee local shared"
    and "root_set_pending_generation local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected new metadata' where
    operation: "root_operation local = Some (Claim_generation repository_data expected)"
    and equal: "pending_generation (root_metadata shared) = generation (root_metadata shared)"
    and task: "(new, metadata') = set_pending_generation_task (root_metadata shared)"
    and local': "local' = local\<lparr>
      root_operation           := Some (Ensure_root_exists repository_data expected new),
      root_claimed_generations := insert new (root_claimed_generations local)
    \<rparr>"
    and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
    by (auto simp: root_set_pending_generation_def)
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    by (simp_all add: root_fault_guarantee_def)
  from root_set_pending_generation_guarantee[OF base assms(2)]
  have base': "root_guarantee local' shared'" .
  from task have metadata': "metadata' = (root_metadata shared)\<lparr>pending_generation := new\<rparr>"
    and new: "new = pending_generation (root_metadata shared) + 1"
    by (simp_all add: set_pending_generation_task_def)
  from base have above: "roots_not_above_pending local shared" by (simp add: root_guarantee_def)
  have absent: "root_store shared (Index_generation_blob new) = None"
    using above new by (auto simp: roots_not_above_pending_def)
  have "unresolved_intact (root_store shared') (root_metadata shared')"
    unfolding unresolved_intact_def
  proof (intro allI impI)
    fix root_generation
    assume lower: "generation (root_metadata shared') < root_generation"
      and upper: "root_generation \<le> pending_generation (root_metadata shared')"
      and present: "root_store shared' (Index_generation_blob root_generation) \<noteq> None"
    from lower upper shared' metadata' new equal have "root_generation = new" by auto
    with present shared' absent show "intact (root_store shared') root_generation" by simp
  qed
  moreover have "written_roots_present local' shared'"
    using written shared' metadata' local' by (simp add: written_roots_present_def)
  moreover have "\<forall>operation'. root_operation local' = Some operation'
      \<longrightarrow> root_resolution_ok (root_store shared') (root_metadata shared') operation'"
    using local' by auto
  moreover have "root_inflight_ok local' shared'"
  proof -
    from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
    then have below: "inflight_roots_below local shared"
      and present: "inflight_references_present local shared"
      and nonempty: "\<And>root_generation repository_data. (root_generation, repository_data) \<in> root_inflight local
                       \<Longrightarrow> empty_repo_gen < root_generation"
      by (auto simp: root_inflight_ok_def)
    have inflight_same: "root_inflight local' = root_inflight local" using local' by simp
    show ?thesis
      unfolding root_inflight_ok_def
    proof (intro conjI allI impI)
      show "inflight_roots_below local' shared'"
        using below inflight_same shared' metadata' new by (auto simp: inflight_roots_below_def)
      show "inflight_references_present local' shared'"
        using present inflight_same shared' metadata' by (auto simp: inflight_references_present_def)
      show "pending_generation (root_metadata shared') \<le> generation (root_metadata shared') + 1"
        using shared' metadata' new equal by simp
      fix root_generation repository_data
      assume "(root_generation, repository_data) \<in> root_inflight local'"
      with inflight_same nonempty show "empty_repo_gen < root_generation" by simp
    next
      fix operation' root_generation repository_data
      assume "(root_generation, repository_data) \<in> root_inflight local'"
      with inflight_same below equal have "root_generation \<le> generation (root_metadata shared)"
        by (auto simp: inflight_roots_below_def)
      then show "root_generation \<le> generation (root_metadata shared')" using shared' metadata' by simp
    qed
  qed
  ultimately show ?thesis using base' by (simp add: root_fault_guarantee_def)
qed

lemma root_mark_repo_corrupted_fault_guarantee:
  assumes "root_fault_guarantee local shared" and "root_mark_repo_corrupted
                                                       local
                                                       shared
                                                       local'
                                                       shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain expected where "root_operation local = Some (Mark_root_corrupted expected)"
    by (auto simp: root_mark_repo_corrupted_def)
  from root_guarantee_operation[of local shared] assms(1) this
  show ?thesis
    by (simp add: root_fault_guarantee_def)
qed

lemma root_write_index_blob_fault_guarantee:
  assumes "root_fault_guarantee local shared" and "root_write_index_blob local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected new response repository_store' where
    operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
    and blob_write: "(response, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and not_failed: "response \<noteq> Write_failed"
    and local': "local' = local\<lparr>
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
    \<rparr>"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_write_index_blob_def)
  from assms(1) have base: "root_guarantee local shared" by (simp add: root_fault_guarantee_def)
  from root_guarantee_operation[OF base operation, unfolded root_write_ok.simps]
  have "roots_below (root_store shared) new" by blast
  then have absent: "root_store shared (Index_generation_blob new) = None"
    by (auto simp: roots_below_def)
  from write_blob_atomic_create_if_absent_absent[OF blob_write absent not_failed]
  have response: "response = Write_succeeded"
    and store': "repository_store' = (root_store shared)(Index_generation_blob new
                                                           \<mapsto> Repository_data_blob repository_data)"
    by simp_all
  from base have twice: "\<not> root_index_blob_written_twice local" by (simp add: root_guarantee_def)
  have local'': "root_operation local' = Some (Commit_root repository_data expected new)"
    "root_written_data local' = (root_written_data local)(new \<mapsto> repository_data)"
    "root_claimed_generations local' = root_claimed_generations local"
    "root_index_blob_written_twice local' = root_index_blob_written_twice local"
    "root_inflight local' = root_inflight local"
    using local' response twice by simp_all
  from root_write_index_blob_guarantee[OF base assms(2)]
  have base': "root_guarantee local' shared'" .
  show ?thesis
    using store' shared' local''
    by (intro fault_guarantee_landed[OF assms(1) operation])
      (auto dest: root_guarantee_operation[OF base'])
qed

lemma root_set_safe_generation_fault_guarantee:
  assumes "root_fault_guarantee local shared"
    and "root_set_safe_generation new local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected metadata' where
    operation: "root_operation local = Some (Commit_root repository_data expected new)"
    and task: "(True, metadata') = set_safe_generation_task expected new (root_metadata shared)"
    and local': "local' = local\<lparr>root_operation := None\<rparr>"
    and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
    by (auto simp: root_set_safe_generation_def)
  from assms(1) have base: "root_guarantee local shared"
    and written: "written_roots_present local shared"
    by (simp_all add: root_fault_guarantee_def)
  from root_guarantee_operation[OF base operation, unfolded root_write_ok.simps]
  have ok: "new = pending_generation (root_metadata shared)" by blast
  from task ok have metadata': "metadata' = \<lparr>generation = new, pending_generation = new\<rparr>"
    by (auto simp: set_safe_generation_task_def split: if_splits)
  from root_set_safe_generation_guarantee[OF base assms(2)]
  have base': "root_guarantee local' shared'" .
  from base have above: "roots_not_above_pending local shared" by (simp add: root_guarantee_def)
  have "written_roots_present local' shared'"
  proof (unfold written_roots_present_def, intro allI impI)
    fix root_generation repository_data'
    assume lower: "generation (root_metadata shared') \<le> root_generation"
      and recorded: "root_written_data local' root_generation = Some repository_data'"
    from lower shared' metadata' have "new \<le> root_generation" by simp
    from written lower shared' metadata' recorded local' ok
    show "root_store shared' (Index_generation_blob root_generation)
          = Some (Repository_data_blob repository_data')"
    proof -
      from assms(1) base have "generation (root_metadata shared) \<le> new"
        using root_guarantee_operation[OF base operation] by (simp add: root_write_ok.simps)
      with \<open>new \<le> root_generation\<close> have "generation (root_metadata shared) \<le> root_generation" by simp
      with written recorded local' shared' show ?thesis
        by (auto simp: written_roots_present_def)
    qed
  qed
  moreover have "unresolved_intact (root_store shared') (root_metadata shared')"
    using shared' metadata' by (simp add: unresolved_intact_def)
  moreover have "root_inflight_ok local' shared'"
  proof -
    from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
    then have below: "inflight_roots_below local shared"
      and present: "inflight_references_present local shared"
      and nonempty: "\<And>root_generation repository_data. (root_generation, repository_data) \<in> root_inflight local
                       \<Longrightarrow> empty_repo_gen < root_generation"
      by (auto simp: root_inflight_ok_def)
    have inflight_same: "root_inflight local' = root_inflight local" using local' by simp
    show ?thesis
      unfolding root_inflight_ok_def
    proof (intro conjI allI impI)
      show "inflight_roots_below local' shared'"
        using below inflight_same shared' metadata' ok by (auto simp: inflight_roots_below_def)
      show "inflight_references_present local' shared'"
      proof -
        from root_guarantee_operation[OF base operation]
        have "generation (root_metadata shared) \<le> new"
          by (simp add: root_write_ok.simps)
        then show ?thesis
          using present inflight_same shared' metadata' by (auto simp: inflight_references_present_def)
      qed
      show "pending_generation (root_metadata shared') \<le> generation (root_metadata shared') + 1"
        using shared' metadata' by simp
      fix root_generation repository_data
      assume "(root_generation, repository_data) \<in> root_inflight local'"
      with inflight_same nonempty show "empty_repo_gen < root_generation" by simp
    next
      fix operation' root_generation repository_data
      assume "root_operation local' = Some operation'"
      with local' show "root_generation \<le> generation (root_metadata shared')" by simp
    qed
  qed
  ultimately show ?thesis
    using base' local' by (simp add: root_fault_guarantee_def)
qed

subsection \<open>The local-step obligation\<close>

lemma root_fault_guarantee_initial:
  assumes "root_initial local shared"
  shows "root_fault_guarantee local shared"
proof -
  from assms have "root_guarantee local shared"
    using root_guarantee_initial unfolding root_protocol.guarantee_initial_def by blast
  with assms show ?thesis
    by (auto simp: root_fault_guarantee_def unresolved_intact_def written_roots_present_def root_initial_def
        initial_repository_metadata_def root_inflight_ok_def inflight_roots_below_def
        inflight_references_present_def)
qed

subsection \<open>The late landing of a write that was reported failed\<close>

text \<open>
  A landing creates a root blob that is absent. A root blob that is present is never replaced
  (create-if-absent), so what the positions of the resolution read at present roots stays, and the
  write in progress, which is for a generation above every write in flight, finds no root blob there.
\<close>

lemma data_at_landing:
  assumes "repository_store (Index_generation_blob landed) = None" and "empty_repo_gen < landed"
    and "repository_data_at repository_store root_generation \<noteq> None"
  shows "repository_data_at (repository_store(Index_generation_blob landed \<mapsto> content)) root_generation
         = repository_data_at repository_store root_generation"
proof (cases "root_generation = landed")
  case True
  with assms have False by (simp add: repository_data_at_def)
  then show ?thesis ..
next
  case False
  then show ?thesis by (simp add: repository_data_at_def)
qed

lemma root_write_ok_landing:
  assumes "root_write_ok repository_store metadata operation"
    and "repository_store (Index_generation_blob landed) = None"
    and "root_write_in_progress operation \<Longrightarrow> landed \<le> generation metadata"
    and "content \<noteq> Partial_blob_content"
  shows "root_write_ok (repository_store(Index_generation_blob landed \<mapsto> content)) metadata operation"
  using assms
  by (cases operation)
    (auto simp: roots_below_def references_present_root_write)

lemma root_resolution_ok_landing:
  assumes "root_resolution_ok repository_store metadata operation"
    and "repository_store (Index_generation_blob landed) = None" and "empty_repo_gen < landed"
  shows "root_resolution_ok
             (repository_store(Index_generation_blob landed \<mapsto> content))
             metadata
             operation"
proof (cases operation)
  case (Resolve_read latest)
  with assms show ?thesis
    by (auto simp: root_resolution_ok.simps data_at_landing[where repository_store=repository_store and landed=landed, OF assms(2) assms(3)])
next
  case (Resolve_adopt latest candidate repository_data)
  with assms show ?thesis
    by (auto simp: root_resolution_ok.simps data_at_landing[where repository_store=repository_store and landed=landed, OF assms(2) assms(3)])
next
  case (Resolve_copy latest repository_data)
  with assms show ?thesis
    by (auto simp: root_resolution_ok.simps data_at_landing[where repository_store=repository_store and landed=landed, OF assms(2) assms(3)])
qed (use assms in \<open>simp_all add: root_resolution_ok.simps\<close>)

lemma root_late_landing_guarantee:
  assumes "root_fault_guarantee local shared" and "root_late_landing local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain landed repository_data where
    member: "(landed, repository_data) \<in> root_inflight local"
    and local': "local' = local\<lparr>
         root_written_data := (if root_store shared (Index_generation_blob landed) = None
                               then (root_written_data local)(landed \<mapsto> repository_data)
                               else root_written_data local)\<rparr>"
    and shared': "shared' = shared\<lparr>
         root_store := land_blob
                           True
                           (Index_generation_blob landed)
                           (Repository_data_blob repository_data)
                           (root_store shared)\<rparr>"
    by (auto simp: root_late_landing_def)
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    and resolution: "\<And>operation. root_operation local = Some operation
        \<Longrightarrow> root_resolution_ok (root_store shared) (root_metadata shared) operation"
    and infl: "root_inflight_ok local shared"
    by (auto simp: root_fault_guarantee_def)
  from infl have below: "landed \<le> pending_generation (root_metadata shared)"
    and nonempty: "empty_repo_gen < landed"
    and settled: "\<And>operation. root_operation local = Some operation \<Longrightarrow> root_write_in_progress operation
        \<Longrightarrow> landed \<le> generation (root_metadata shared)"
    and present_refs: "generation (root_metadata shared) < landed
        \<Longrightarrow> references_present (root_store shared) repository_data"
    using member by (auto simp: root_inflight_ok_def inflight_roots_below_def inflight_references_present_def)
  show ?thesis
  proof (cases "root_store shared (Index_generation_blob landed) = None")
    case False
    then have store: "root_store shared' = root_store shared"
      using shared' by (auto simp: land_blob_def write_blob_effect_def)
    have ops: "\<And>operation. root_operation local' = Some operation
        \<Longrightarrow> root_write_ok (root_store shared) (root_metadata shared) operation
          \<and> root_resolution_ok (root_store shared) (root_metadata shared) operation"
      using assms(1) local' by (auto simp: root_fault_guarantee_def root_guarantee_def)
    have settled': "\<And>operation root_generation repository_data'. root_operation local' = Some operation
        \<Longrightarrow> root_write_in_progress operation
        \<Longrightarrow> (root_generation, repository_data') \<in> root_inflight local'
        \<Longrightarrow> root_generation \<le> generation (root_metadata shared)"
      using infl local' by (auto simp: root_inflight_ok_def)
    show ?thesis
      by (rule fault_guarantee_position[OF assms(1) store _ _ _ _ ops _ settled'])
        (use False in \<open>auto simp: local' shared'\<close>)
  next
    case absent: True
    have store': "root_store shared' = (root_store shared)(Index_generation_blob landed
                                          \<mapsto> Repository_data_blob repository_data)"
      using shared' absent by (auto simp: land_blob_def write_blob_effect_def)
    from base have ordered: "generations_ordered (root_metadata shared)"
      and above: "roots_not_above_pending local shared"
      and written_data: "roots_are_written_data local shared"
      and intact: "root_safe_generation_intact shared"
      and twice: "\<not> root_index_blob_written_twice local"
      by (simp_all add: root_guarantee_def)
    have not_safe: "landed \<noteq> generation (root_metadata shared)"
    proof
      assume eq: "landed = generation (root_metadata shared)"
      from intact have "intact (root_store shared) (generation (root_metadata shared))"
        by (simp add: root_safe_generation_intact_def)
      from intact_root_present[OF this] eq nonempty absent
      show False by simp
    qed
    have guarantee: "root_guarantee local' shared'"
      unfolding root_guarantee_def
    proof (intro conjI allI impI)
      show "generations_ordered (root_metadata shared')" using ordered shared' by simp
      show "roots_not_above_pending local' shared'"
        using above below store' shared' local' by (auto simp: roots_not_above_pending_def split: if_splits)
      show "roots_are_written_data local' shared'"
        using written_data store' local' absent by (auto simp: roots_are_written_data_def split: if_splits)
      show "root_safe_generation_intact shared'"
        using intact_root_write[of "root_store shared" "generation (root_metadata shared)" landed
            "Repository_data_blob repository_data"] intact not_safe store' shared'
        by (simp add: root_safe_generation_intact_def)
      show "\<not> root_index_blob_written_twice local'" using twice local' by simp
      fix operation'
      assume operation': "root_operation local' = Some operation'"
      with local' have operation: "root_operation local = Some operation'" by simp
      from root_guarantee_operation[OF base operation]
      have "root_write_ok (root_store shared) (root_metadata shared) operation'" .
      from root_write_ok_landing[OF this absent settled[OF operation] _] store' shared'
      show "root_write_ok (root_store shared') (root_metadata shared') operation'" by simp
    qed
    have "unresolved_intact (root_store shared') (root_metadata shared')"
    proof (cases "generation (root_metadata shared) < landed")
      case True
      from unresolved_intact_root_write[OF unresolved absent present_refs[OF True] nonempty[THEN less_imp_neq, THEN not_sym]]
      show ?thesis using store' shared' by simp
    next
      case False
      show ?thesis
        unfolding unresolved_intact_def
      proof (intro allI impI)
        fix root_generation
        assume lower: "generation (root_metadata shared') < root_generation"
          and upper: "root_generation \<le> pending_generation (root_metadata shared')"
          and "root_store shared' (Index_generation_blob root_generation) \<noteq> None"
        with shared' False have other: "root_generation \<noteq> landed" by simp
        with store' shared' \<open>root_store shared' (Index_generation_blob root_generation) \<noteq> None\<close>
        have "root_store shared (Index_generation_blob root_generation) \<noteq> None" by simp
        with unresolved lower upper shared' have "intact (root_store shared) root_generation"
          by (simp add: unresolved_intact_def)
        from intact_root_write[OF this other, of "Repository_data_blob repository_data"] store'
        show "intact (root_store shared') root_generation" by simp
      qed
    qed
    moreover have "written_roots_present local' shared'"
      using written store' shared' local' absent
      by (auto simp: written_roots_present_def split: if_splits)
    moreover have "\<forall>operation'. root_operation local' = Some operation'
        \<longrightarrow> root_resolution_ok (root_store shared') (root_metadata shared') operation'"
    proof (intro allI impI)
      fix operation'
      assume "root_operation local' = Some operation'"
      with local' have operation: "root_operation local = Some operation'" by simp
      from root_resolution_ok_landing[where repository_store="root_store shared" and landed=landed,
          OF resolution[OF operation] absent nonempty, of "Repository_data_blob repository_data"]
      show "root_resolution_ok (root_store shared') (root_metadata shared') operation'"
        using store' shared' by simp
    qed
    moreover have "root_inflight_ok local' shared'"
    proof (rule root_inflight_ok_preserved[OF infl])
      show "root_metadata shared' = root_metadata shared" using shared' by simp
    next
      fix repository_data'
      assume "references_present (root_store shared) repository_data'"
      from references_present_root_write[OF this, of "Repository_data_blob repository_data" landed]
      show "references_present (root_store shared') repository_data'" using store' by simp
    next
      show "root_inflight local' = root_inflight local
            \<or> (\<exists>root_generation repository_data'.
                 root_inflight local' = insert (root_generation, repository_data') (root_inflight local)
                 \<and> root_generation \<le> pending_generation (root_metadata shared)
                 \<and> empty_repo_gen < root_generation
                 \<and> (generation (root_metadata shared) < root_generation
                     \<longrightarrow> references_present (root_store shared) repository_data'))"
        using local' by simp
    next
      fix operation root_generation repository_data'
      assume "root_operation local' = Some operation" "root_write_in_progress operation"
        "(root_generation, repository_data') \<in> root_inflight local'"
      then show "root_generation \<le> generation (root_metadata shared)"
        using infl local' by (auto simp: root_inflight_ok_def)
    qed
    ultimately show ?thesis using guarantee by (simp add: root_fault_guarantee_def)
  qed
qed

theorem root_fault_step_guarantee:
  assumes "root_fault_guarantee local shared" and "root_fault_step local shared event local' shared'"
  shows "root_fault_guarantee local' shared'"
  using assms(2) unfolding root_fault_step_def
proof (elim disjE conjE exE)
  assume "root_protocol_step local shared event local' shared'"
  then show ?thesis
    unfolding root_protocol_step_def
    by (elim disjE conjE exE)
      (auto intro: root_set_pending_generation_fault_guarantee[OF assms(1)]
        root_ensure_safe_generation_exists_fault_guarantee[OF assms(1)]
        root_mark_repo_corrupted_fault_guarantee[OF assms(1)]
        root_write_index_blob_fault_guarantee[OF assms(1)]
        root_start_write_index_gen_fault_guarantee[OF assms(1)]
        root_set_safe_generation_fault_guarantee[OF assms(1)])
qed (auto intro: root_write_index_blob_failed_guarantee[OF assms(1)]
        root_start_resolution_guarantee[OF assms(1)]
        root_resolve_list_guarantee[OF assms(1)]
        root_resolve_read_guarantee[OF assms(1)]
        root_resolve_copy_guarantee[OF assms(1)]
        root_late_landing_guarantee[OF assms(1)]
        root_answer_publish_failed_guarantee[OF assms(1)]
        root_resolve_adopt_guarantee[OF assms(1)])

lemma root_fault_alone_step_guarantee:
  assumes "root_fault_guarantee local shared" and "root_fault_alone_step local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
  using assms root_fault_step_guarantee unfolding root_fault_step_def root_fault_alone_step_def by blast

text \<open>The answer @{const Publish_failed} ends the write: the operation goes, nothing else moves.\<close>

lemma root_fault_step_answer_failed:
  assumes "root_fault_step local shared (Some (Root_answered Publish_failed)) local' shared'"
  shows "local' = local\<lparr>root_operation := None\<rparr>
         \<and> shared' = shared
         \<and> root_operation local = Some Fail_publish"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_answer_publish_failed_def
  by auto

lemma root_fault_step_guarantee_protocol:
  assumes "root_fault_guarantee local shared" and "root_protocol_step
                                                       local
                                                       shared
                                                       event
                                                       local'
                                                       shared'"
  shows "root_fault_guarantee local' shared'"
  using assms root_fault_step_guarantee unfolding root_fault_step_def by blast

subsection \<open>RP-G4 and RP-G7\<close>

text \<open>
  RP-G4 (a failed write): the write that fails leaves the register alone, so the safe generation is
  unchanged and the pending generation stays at the generation of the root blob, which is in the
  store with the data of the write or as before (absent, when the write is of a new generation). The write answers failure and the caller learns
  nothing about the blob.
\<close>

lemma rp_g4_failed_write_leaves_orphan:
  assumes "root_operation local = Some (Write_root_blob repository_data expected new)"
    and "root_write_index_blob_failed local shared local' shared'"
  shows "root_metadata shared' = root_metadata shared
         \<and> root_operation local' = Some Fail_publish
         \<and> (root_store shared' (Index_generation_blob new) = root_store shared (Index_generation_blob new)
            \<or> root_store shared' (Index_generation_blob new) = Some (Repository_data_blob repository_data))
         \<and> (\<forall>blob_name. blob_name \<noteq> Index_generation_blob new
               \<longrightarrow> root_store shared' blob_name = root_store shared blob_name)"
proof -
  from assms(2) obtain repository_store' where
    "root_operation local = Some (Write_root_blob repository_data expected new)"
    and failed: "(Write_failed, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and "root_operation local' = Some Fail_publish" "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    using assms(1) by (auto simp: root_write_index_blob_failed_def)
  moreover from write_blob_atomic_failed[OF failed]
  have "repository_store' = root_store shared
        \<or> repository_store' = (root_store shared)(Index_generation_blob new \<mapsto> Repository_data_blob repository_data)"
    by (auto simp: write_blob_effect_def split: if_splits)
  ultimately show ?thesis using failed write_blob_atomic_frame by auto
qed

text \<open>
  RP-G7 (the greatest root is found): after the listing, the only root blob that can be above
  @{text latest} is the one of the pending generation, which is one above the safe generation: a
  write reported failed may land after the listing (the late landing). The copy of the safe data to
  the next generation is a create-if-absent write, which finds that root blob present and restarts
  the resolution.
\<close>

lemma rp_g7_latest_is_greatest:
  assumes "root_fault_guarantee local shared"
    and "root_operation local = Some (Resolve_read latest)"
  shows "generation (root_metadata shared) \<le> latest
         \<and> latest \<le> pending_generation (root_metadata shared)
         \<and> (\<forall>root_generation. latest < root_generation
               \<longrightarrow> root_store shared (Index_generation_blob root_generation) \<noteq> None
               \<longrightarrow> root_generation = pending_generation (root_metadata shared))"
proof -
  from assms have ok: "generation (root_metadata shared) \<le> latest"
    "latest \<le> pending_generation (root_metadata shared)"
    and above: "roots_not_above_pending local shared"
    and close: "pending_generation (root_metadata shared) \<le> generation (root_metadata shared) + 1"
    by (auto simp: root_fault_guarantee_def root_guarantee_def root_inflight_ok_def)
  have "\<And>root_generation. latest < root_generation
          \<Longrightarrow> root_store shared (Index_generation_blob root_generation) \<noteq> None
          \<Longrightarrow> root_generation = pending_generation (root_metadata shared)"
  proof -
    fix root_generation
    assume "latest < root_generation" "root_store shared (Index_generation_blob root_generation) \<noteq> None"
    with above close ok show "root_generation = pending_generation (root_metadata shared)"
      by (auto simp: roots_not_above_pending_def)
  qed
  with ok show ?thesis by auto
qed

text \<open>
  RP-G7 (the resolution): when the last candidate, the pending generation, is made the safe
  generation, the pending generation equals the safe generation, the data at the safe generation is
  the data read at the greatest root found, @{text d}, every generation from that root up holds the
  same data (the copies), and the write that waited fails. Nothing written below the greatest root
  is lost, and a write that follows builds on this data.
\<close>

theorem rp_g7_resolution:
  assumes "root_fault_guarantee local shared"
    and "root_operation local = Some (Resolve_adopt
                                          latest
                                          (pending_generation (root_metadata shared))
                                          repository_data)"
    and "root_resolve_adopt
             (pending_generation (root_metadata shared))
             repository_data
             local
             shared
             local'
             shared'"
  shows "generation (root_metadata shared') = pending_generation (root_metadata shared')
         \<and> repository_data_at (root_store shared') (generation (root_metadata shared')) = Some repository_data
         \<and> root_operation local' = Some Fail_publish"
proof -
  from assms(3) obtain metadata' where
    task: "(True, metadata') = resolve_generation_task (pending_generation (root_metadata shared)) (root_metadata shared)"
    and local': "root_operation local' = Some Fail_publish"
    and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
    using assms(2) by (auto simp: root_resolve_adopt_def)
  from assms(1,2) have ok: "generation (root_metadata shared) \<le> pending_generation (root_metadata shared)"
    "latest \<le> pending_generation (root_metadata shared)"
    "\<And>root_generation. latest \<le> root_generation
       \<Longrightarrow> generation (root_metadata shared) \<le> root_generation
       \<Longrightarrow> root_generation \<le> pending_generation (root_metadata shared)
       \<Longrightarrow> repository_data_at (root_store shared) root_generation = Some repository_data"
    by (auto simp: root_fault_guarantee_def)
  from task ok(1) have "metadata' = (root_metadata shared)\<lparr>generation := pending_generation (root_metadata shared)\<rparr>"
    by (auto simp: resolve_generation_task_def split: if_splits)
  with shared' ok(3)[of "pending_generation (root_metadata shared)"] ok(1,2) local' show ?thesis by simp
qed

subsection \<open>The environment keeps the guarantee\<close>

text \<open>
  A step of the environment that satisfies the rely adds no root blob, replaces none, and keeps
  the roots from the safe generation up and the blobs they reference, so the extra clauses of the
  guarantee survive it.
\<close>

lemma root_fault_guarantee_after_rely:
  assumes "root_fault_guarantee local shared" and "root_rely local shared shared'"
  shows "root_fault_guarantee local shared'"
proof -
  from assms(2) have register: "root_metadata shared' = root_metadata shared"
    and unwritten: "rely_root_roots_unwritten shared shared'"
    and write_once: "rely_root_blobs_write_once shared shared'"
    and roots_stay: "rely_root_roots_stay shared shared'"
    and unresolved_stay: "rely_root_unresolved_stay shared shared'"
    by (simp_all add: root_rely_def rely_root_register_unchanged_def)
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    and ok: "\<And>operation. root_operation local = Some operation
               \<Longrightarrow> root_resolution_ok (root_store shared) (root_metadata shared) operation"
    by (auto simp: root_fault_guarantee_def)
  have absent: "\<And>root_generation. root_store shared (Index_generation_blob root_generation) = None
                   \<Longrightarrow> root_store shared' (Index_generation_blob root_generation) = None"
    using unwritten by (simp add: rely_root_roots_unwritten_def)
  have kept: "\<And>root_generation. generation (root_metadata shared) \<le> root_generation
                \<Longrightarrow> root_store shared (Index_generation_blob root_generation) \<noteq> None
                \<Longrightarrow> root_store shared' (Index_generation_blob root_generation)
                    = root_store shared (Index_generation_blob root_generation)"
  proof -
    fix root_generation
    assume "generation (root_metadata shared) \<le> root_generation"
      and present: "root_store shared (Index_generation_blob root_generation) \<noteq> None"
    with roots_stay have "root_store shared' (Index_generation_blob root_generation) \<noteq> None"
      by (auto simp: rely_root_roots_stay_def)
    with write_once present show "root_store shared' (Index_generation_blob root_generation)
                                  = root_store shared (Index_generation_blob root_generation)"
      by (auto simp: rely_root_blobs_write_once_def)
  qed
  have data_same: "\<And>root_generation. generation (root_metadata shared) \<le> root_generation
                    \<Longrightarrow> repository_data_at (root_store shared') root_generation
                        = repository_data_at (root_store shared) root_generation"
  proof -
    fix root_generation
    assume lower: "generation (root_metadata shared) \<le> root_generation"
    show "repository_data_at (root_store shared') root_generation
          = repository_data_at (root_store shared) root_generation"
    proof (cases "root_store shared (Index_generation_blob root_generation) = None")
      case True
      with absent show ?thesis by (simp add: repository_data_at_def)
    next
      case False
      from kept[OF lower False] show ?thesis by (simp add: repository_data_at_def)
    qed
  qed
  have intact': "unresolved_intact (root_store shared') (root_metadata shared')"
    unfolding unresolved_intact_def register
  proof (intro allI impI)
    fix root_generation
    assume above: "generation (root_metadata shared) < root_generation"
      and below: "root_generation \<le> pending_generation (root_metadata shared)"
      and present': "root_store shared' (Index_generation_blob root_generation) \<noteq> None"
    have present: "root_store shared (Index_generation_blob root_generation) \<noteq> None"
    proof
      assume "root_store shared (Index_generation_blob root_generation) = None"
      from absent[OF this] present' show False by simp
    qed
    from unresolved[unfolded unresolved_intact_def, rule_format, OF above below present]
    obtain repository_data where
      at: "repository_data_at (root_store shared) root_generation = Some repository_data"
      and refs: "reachable_blobs (root_store shared) repository_data \<subseteq> present_blobs (root_store shared)"
      by (auto simp: intact_def)
    from data_same[of root_generation] above at
    have at': "repository_data_at (root_store shared') root_generation = Some repository_data" by simp
    from unresolved_generation_blobs_same[OF assms(2) unresolved above below] at at'
    have same: "reachable_blobs (root_store shared') repository_data
                  = reachable_blobs (root_store shared) repository_data"
      by (simp add: safe_generation_blobs_def)
    have "reachable_blobs (root_store shared) repository_data
            \<subseteq> present_blobs (root_store shared')"
    proof
      fix blob_name
      assume member: "blob_name \<in> reachable_blobs (root_store shared) repository_data"
      with refs have old: "blob_name \<in> present_blobs (root_store shared)" by blast
      then have stored: "root_store shared blob_name \<noteq> None" by (simp add: present_blobs_def)
      from member at above below
      have "blob_name \<in> unresolved_blobs (root_store shared) (root_metadata shared)"
        unfolding unresolved_blobs_def by (auto simp: safe_generation_blobs_def)
      with stored unresolved_stay have stored': "root_store shared' blob_name \<noteq> None"
        by (simp add: rely_root_unresolved_stay_def)
      from kept_content[OF write_once stored stored']
      have "root_store shared' blob_name = root_store shared blob_name" .
      with old show "blob_name \<in> present_blobs (root_store shared')" by (simp add: present_blobs_def)
    qed
    with at' same show "intact (root_store shared') root_generation" by (auto simp: intact_def)
  qed
  have written': "written_roots_present local shared'"
    using written kept register by (auto simp: written_roots_present_def)
  have resolution: "\<And>operation. root_operation local = Some operation
      \<Longrightarrow> root_resolution_ok (root_store shared') (root_metadata shared') operation"
  proof -
    fix operation
    assume op: "root_operation local = Some operation"
    from ok[OF op] have h: "root_resolution_ok (root_store shared) (root_metadata shared) operation" .
    show "root_resolution_ok (root_store shared') (root_metadata shared') operation"
    proof (cases operation)
      case (Resolve_read latest)
      from h[unfolded Resolve_read root_resolution_ok.simps]
      have h1: "generation (root_metadata shared) \<le> latest" and h2: "latest \<le> pending_generation (root_metadata shared)"
        and h4: "repository_data_at (root_store shared) latest \<noteq> None" by blast+
      show ?thesis
        unfolding Resolve_read root_resolution_ok.simps register
        using h1 h2 h4 data_same[OF h1] by simp
    next
      case (Resolve_adopt latest candidate repository_data)
      from h[unfolded Resolve_adopt root_resolution_ok.simps]
      have a1: "latest \<le> candidate" and a2: "generation (root_metadata shared) \<le> candidate"
        and a3: "candidate \<le> pending_generation (root_metadata shared)"
        and d: "\<forall>root_generation. latest \<le> root_generation
                  \<longrightarrow> generation (root_metadata shared) \<le> root_generation
                  \<longrightarrow> root_generation \<le> candidate
                  \<longrightarrow> repository_data_at (root_store shared) root_generation = Some repository_data" by blast+
      have d': "\<forall>root_generation. latest \<le> root_generation
                  \<longrightarrow> generation (root_metadata shared) \<le> root_generation
                  \<longrightarrow> root_generation \<le> candidate
                  \<longrightarrow> repository_data_at (root_store shared') root_generation = Some repository_data"
      proof (intro allI impI)
        fix root_generation
        assume l1: "latest \<le> root_generation" and l2: "generation (root_metadata shared) \<le> root_generation"
          and l3: "root_generation \<le> candidate"
        from data_same[OF l2] d[rule_format, OF l1 l2 l3]
        show "repository_data_at (root_store shared') root_generation = Some repository_data"
          by simp
      qed
      show ?thesis
        unfolding Resolve_adopt root_resolution_ok.simps register using a1 a2 a3 d' by blast
    next
      case (Resolve_copy latest repository_data)
      from h[unfolded Resolve_copy root_resolution_ok.simps]
      have c1: "latest \<le> generation (root_metadata shared)"
        and c2: "generation (root_metadata shared) < pending_generation (root_metadata shared)"
        and d: "\<forall>root_generation. latest \<le> root_generation
                  \<longrightarrow> generation (root_metadata shared) \<le> root_generation
                  \<longrightarrow> root_generation \<le> generation (root_metadata shared)
                  \<longrightarrow> repository_data_at (root_store shared) root_generation = Some repository_data" by blast+
      have d': "\<forall>root_generation. latest \<le> root_generation
                  \<longrightarrow> generation (root_metadata shared) \<le> root_generation
                  \<longrightarrow> root_generation \<le> generation (root_metadata shared)
                  \<longrightarrow> repository_data_at (root_store shared') root_generation = Some repository_data"
      proof (intro allI impI)
        fix root_generation
        assume l1: "latest \<le> root_generation" and l2: "generation (root_metadata shared) \<le> root_generation"
          and l3: "root_generation \<le> generation (root_metadata shared)"
        from data_same[OF l2] d[rule_format, OF l1 l2 l3]
        show "repository_data_at (root_store shared') root_generation = Some repository_data"
          by simp
      qed
      show ?thesis
        unfolding Resolve_copy root_resolution_ok.simps register using c1 c2 d' by blast
    qed (simp_all add: register)
  qed
  have inflight': "root_inflight_ok local shared'"
  proof -
    from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
    then have below: "inflight_roots_below local shared"
      and present: "inflight_references_present local shared"
      by (simp_all add: root_inflight_ok_def)
    have stays: "rely_root_inflight_stay local shared shared'"
      using assms(2) by (simp add: root_rely_def)
    have once: "blobs_write_once (root_store shared) (root_store shared')"
      using write_once by (simp add: rely_root_blobs_write_once_def blobs_write_once_def)
    have "inflight_references_present local shared'"
      unfolding inflight_references_present_def
    proof (intro allI impI)
      fix root_generation repository_data
      assume member: "(root_generation, repository_data) \<in> root_inflight local"
        and above: "generation (root_metadata shared') < root_generation"
      from above register have above': "generation (root_metadata shared) < root_generation" by simp
      from below[unfolded inflight_roots_below_def] member
      have below': "root_generation \<le> pending_generation (root_metadata shared)" by blast
      from present[unfolded inflight_references_present_def] member above'
      have refs: "references_present (root_store shared) repository_data" by blast
      have same: "reachable_blobs (root_store shared') repository_data
                  = reachable_blobs (root_store shared) repository_data"
      proof (rule reachable_blobs_stable[OF once refs])
        show "\<forall>blob_name \<in> reachable_blobs (root_store shared) repository_data.
                root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None"
          using stays member above' below' by (auto simp: rely_root_inflight_stay_def inflight_blobs_def)
      qed
      have "reachable_blobs (root_store shared) repository_data \<subseteq> present_blobs (root_store shared')"
      proof
        fix blob_name
        assume in_reach: "blob_name \<in> reachable_blobs (root_store shared) repository_data"
        with refs have old: "blob_name \<in> present_blobs (root_store shared)" by (auto simp: references_present_def)
        then have stored: "root_store shared blob_name \<noteq> None" by (simp add: present_blobs_def)
        from stays member above' below' in_reach stored
        have stored': "root_store shared' blob_name \<noteq> None"
          by (auto simp: rely_root_inflight_stay_def inflight_blobs_def)
        from kept_content[OF write_once stored stored'] old
        show "blob_name \<in> present_blobs (root_store shared')" by (simp add: present_blobs_def)
      qed
      with same show "references_present (root_store shared') repository_data"
        by (simp add: references_present_def)
    qed
    with infl register show ?thesis
      by (auto simp: root_inflight_ok_def inflight_roots_below_def)
  qed
  from root_guarantee_after_rely[OF base assms(2)] intact' written' resolution inflight'
  show ?thesis by (simp add: root_fault_guarantee_def)
qed

text \<open>The positions the rules that touch the root protocol alone move to hold no data.\<close>

lemma root_fault_alone_step_no_data:
  assumes "root_fault_alone_step local shared local' shared'"
    and "root_operation local' = Some operation"
  shows "root_write_data operation = None \<or> root_late_landing local shared local' shared'"
  using assms unfolding root_fault_alone_step_def
  by (auto simp: root_write_index_blob_failed_def root_start_resolution_def root_resolve_list_def
      root_resolve_read_def root_resolve_copy_def split: write_response.splits)
     (metis write_response.exhaust)

subsection \<open>What the rules that touch the root protocol alone do to the store\<close>

lemma write_blob_atomic_create_shape:
  assumes "(response, repository_store') \<in> write_blob_atomic True blob_name content repository_store"
  shows "repository_store' = repository_store
         \<or> (repository_store blob_name = None
            \<and> repository_store' = repository_store(blob_name \<mapsto> content))"
  using write_blob_atomic_store_cases[OF assms]
  by (auto simp: write_blob_effect_def split: if_splits)

text \<open>
  The store is unchanged, or gains one root blob. The register is unchanged. A root blob that
  appears holds the data of the write in flight, or data that the safe generation holds (the copy).
\<close>

lemma root_fault_alone_step_store:
  assumes "root_fault_alone_step local shared local' shared'"
  shows "root_store shared' = root_store shared
         \<or> (\<exists>root_generation content.
               root_store shared (Index_generation_blob root_generation) = None
               \<and> root_store shared'
                   = (root_store shared)(Index_generation_blob root_generation \<mapsto> content))"
  using assms unfolding root_fault_alone_step_def
proof (elim disjE)
  assume "root_write_index_blob_failed local shared local' shared'"
  then obtain new repository_data repository_store' where
    written: "(Write_failed, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_write_index_blob_failed_def)
  from write_blob_atomic_create_shape[OF written] shared'
  show ?thesis by auto
next
  assume "root_start_resolution local shared local' shared'"
  then show ?thesis by (auto simp: root_start_resolution_def)
next
  assume "root_resolve_list local shared local' shared'"
  then show ?thesis by (auto simp: root_resolve_list_def list_blobs_by_prefix_def)
next
  assume "root_resolve_read local shared local' shared'"
  then show ?thesis
    by (auto simp: root_resolve_read_def read_blob_def split: if_splits)
next
  assume "root_resolve_copy local shared local' shared'"
  then obtain response repository_data repository_store' where
    written: "(response, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob (generation (root_metadata shared) + 1))
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_resolve_copy_def)
  from write_blob_atomic_create_shape[OF written] shared'
  show ?thesis by auto
next
  assume "root_late_landing local shared local' shared'"
  then show ?thesis
    by (auto simp: root_late_landing_def land_blob_def write_blob_effect_def split: if_splits)
qed

lemma root_fault_alone_step_metadata:
  assumes "root_fault_alone_step local shared local' shared'"
  shows "root_metadata shared' = root_metadata shared"
  using assms unfolding root_fault_alone_step_def
  by (auto simp: root_write_index_blob_failed_def root_start_resolution_def root_resolve_list_def
      root_resolve_read_def root_resolve_copy_def root_late_landing_def)

lemma root_fault_alone_step_blob_data:
  assumes "root_fault_guarantee local shared" and "root_fault_alone_step local shared local' shared'"
    and "root_store shared (Index_generation_blob root_generation) = None"
    and "root_store shared' (Index_generation_blob root_generation) = Some content"
  shows "(\<exists>operation repository_data. root_operation local = Some operation
                                      \<and> root_write_data operation = Some repository_data
                                      \<and> content = Repository_data_blob repository_data)
         \<or> (\<exists>repository_data. content = Repository_data_blob repository_data
                              \<and> repository_data_at (root_store shared) (generation (root_metadata shared))
                                  = Some repository_data)
         \<or> (\<exists>repository_data. content = Repository_data_blob repository_data
                              \<and> (root_generation, repository_data) \<in> root_inflight local)"
  using assms(2) unfolding root_fault_alone_step_def
proof (elim disjE)
  assume "root_write_index_blob_failed local shared local' shared'"
  then obtain new repository_data expected repository_store' where
    operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
    and written: "(Write_failed, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_write_index_blob_failed_def)
  from write_blob_atomic_create_shape[OF written] shared' assms(3,4) operation
  show ?thesis
    by (auto split: if_splits)
next
  assume "root_start_resolution local shared local' shared'"
  with assms(3,4) show ?thesis by (auto simp: root_start_resolution_def)
next
  assume "root_resolve_list local shared local' shared'"
  with assms(3,4) show ?thesis by (auto simp: root_resolve_list_def list_blobs_by_prefix_def)
next
  assume "root_resolve_read local shared local' shared'"
  with assms(3,4) show ?thesis by (auto simp: root_resolve_read_def read_blob_def split: if_splits)
next
  assume "root_resolve_copy local shared local' shared'"
  then obtain latest repository_data response repository_store' where
    operation: "root_operation local = Some (Resolve_copy latest repository_data)"
    and written: "(response, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob (generation (root_metadata shared) + 1))
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_resolve_copy_def)
  from assms(1) operation have ok: "root_resolution_ok
                                        (root_store shared)
                                        (root_metadata shared)
                                        (Resolve_copy latest repository_data)"
    by (auto simp: root_fault_guarantee_def)
  from ok have at: "repository_data_at (root_store shared) (generation (root_metadata shared))
                      = Some repository_data"
    by (auto simp: root_resolution_ok.simps)
  from write_blob_atomic_create_shape[OF written] assms(3,4) shared' at
  show ?thesis by (auto split: if_splits)
next
  assume "root_late_landing local shared local' shared'"
  with assms(3,4) show ?thesis
    by (auto simp: root_late_landing_def land_blob_def write_blob_effect_def split: if_splits)
qed

subsection \<open>The footprint under the rules that touch the root protocol alone\<close>

text \<open>
  A write of one root blob changes the data of the safe generation and of the unresolved roots only
  by what the written data reaches.
\<close>

lemma footprint_after_root_write:
  assumes frame: "\<forall>blob_name. blob_name \<noteq> Index_generation_blob new
                    \<longrightarrow> repository_store' blob_name = repository_store blob_name"
    and landed: "repository_store' (Index_generation_blob new)
                   = repository_store (Index_generation_blob new)
                 \<or> repository_store' (Index_generation_blob new)
                   = Some (Repository_data_blob repository_data)"
    and not_empty: "new \<noteq> empty_repo_gen" and not_safe: "new \<noteq> generation metadata"
  shows "safe_generation_blobs repository_store' (generation metadata)
           \<union> unresolved_blobs repository_store' metadata
         \<subseteq> safe_generation_blobs repository_store (generation metadata)
           \<union> unresolved_blobs repository_store metadata
           \<union> reachable_blobs repository_store repository_data"
proof -
  have outside: "\<forall>blob_name. blob_shard blob_name \<noteq> None
                  \<longrightarrow> repository_store' blob_name = repository_store blob_name"
  proof (intro allI impI)
    fix blob_name
    assume "blob_shard blob_name \<noteq> None"
    then have "blob_name \<noteq> Index_generation_blob new" by auto
    with frame show "repository_store' blob_name = repository_store blob_name" by blast
  qed
  from not_safe frame have "repository_data_at repository_store' (generation metadata)
                              = repository_data_at repository_store (generation metadata)"
    by (intro repository_data_at_same_root) simp
  then have safe: "safe_generation_blobs repository_store' (generation metadata)
                    = safe_generation_blobs repository_store (generation metadata)"
    using reachable_blobs_same_outside_shards[OF outside]
    by (simp add: safe_generation_blobs_def split: option.splits)
  from unresolved_blobs_write_root[OF frame landed not_empty, of metadata] safe
  show ?thesis by blast
qed

text \<open>
  A write of one root blob, or a late landing, adds to the blobs of the writes in flight only what the
  data of the write that was added reaches.
\<close>

lemma inflight_blobs_after_root_write:
  assumes outside: "\<forall>blob_name. blob_shard blob_name \<noteq> None
                      \<longrightarrow> repository_store' blob_name = repository_store blob_name"
    and inflight: "root_inflight local' \<subseteq> insert (new_generation, new_data) (root_inflight local)"
  shows "inflight_blobs local' repository_store' metadata
         \<subseteq> inflight_blobs local repository_store metadata
           \<union> reachable_blobs repository_store new_data"
proof
  fix blob_name
  assume "blob_name \<in> inflight_blobs local' repository_store' metadata"
  then obtain root_generation repository_data where
    member: "(root_generation, repository_data) \<in> root_inflight local'"
    and range: "generation metadata < root_generation
                \<and> root_generation \<le> pending_generation metadata"
    and reach: "blob_name \<in> reachable_blobs repository_store' repository_data"
    by (auto simp: inflight_blobs_def)
  from reach reachable_blobs_same_outside_shards[OF outside]
  have reach_old: "blob_name \<in> reachable_blobs repository_store repository_data" by simp
  from member inflight have "(root_generation, repository_data) = (new_generation, new_data)
                             \<or> (root_generation, repository_data) \<in> root_inflight local" by auto
  then show "blob_name \<in> inflight_blobs local repository_store metadata
             \<union> reachable_blobs repository_store new_data"
  proof
    assume "(root_generation, repository_data) = (new_generation, new_data)"
    with reach_old show ?thesis by simp
  next
    assume "(root_generation, repository_data) \<in> root_inflight local"
    with range reach_old show ?thesis by (auto simp: inflight_blobs_def)
  qed
qed

lemma root_protects_answer_failed:
  assumes "root_fault_step local shared (Some (Root_answered Publish_failed)) local' shared'"
  shows "root_protects local' shared' \<subseteq> root_protects local shared"
  using root_fault_step_answer_failed[OF assms] by (auto simp: root_protects_def root_write_references_def)

lemma root_protects_late_landing:
  assumes "root_fault_guarantee local shared" and "root_late_landing local shared local' shared'"
  shows "root_protects local' shared' \<subseteq> root_protects local shared"
proof -
  from assms(2) obtain landed repository_data where
    member: "(landed, repository_data) \<in> root_inflight local"
    and local': "local' = local\<lparr>
         root_written_data := (if root_store shared (Index_generation_blob landed) = None
                               then (root_written_data local)(landed \<mapsto> repository_data)
                               else root_written_data local)\<rparr>"
    and shared': "shared' = shared\<lparr>root_store := land_blob
                                                     True
                                                     (Index_generation_blob landed)
                                                     (Repository_data_blob repository_data)
                                                     (root_store shared)\<rparr>"
    by (auto simp: root_late_landing_def)
  from assms(1) have base: "root_guarantee local shared" and infl_ok: "root_inflight_ok local shared"
    by (simp_all add: root_fault_guarantee_def)
  from infl_ok member have below: "landed \<le> pending_generation (root_metadata shared)"
    and nonempty: "empty_repo_gen < landed"
    by (auto simp: root_inflight_ok_def inflight_roots_below_def)
  show ?thesis
  proof (cases "root_store shared (Index_generation_blob landed) = None")
    case False
    then have "root_store shared' = root_store shared"
      using shared' by (auto simp: land_blob_def write_blob_effect_def)
    then show ?thesis
      using local' shared' by (auto simp: root_protects_def root_write_references_def)
  next
    case absent: True
    have store': "root_store shared' = (root_store shared)(Index_generation_blob landed
                                            \<mapsto> Repository_data_blob repository_data)"
      using shared' absent by (auto simp: land_blob_def write_blob_effect_def)
    from base have intact: "root_safe_generation_intact shared" by (simp add: root_guarantee_def)
    have not_safe: "landed \<noteq> generation (root_metadata shared)"
    proof
      assume eq: "landed = generation (root_metadata shared)"
      from intact have "intact (root_store shared) (generation (root_metadata shared))"
        by (simp add: root_safe_generation_intact_def)
      from intact_root_present[OF this] eq nonempty absent
      show False by simp
    qed
    have frame: "\<forall>blob_name. blob_name \<noteq> Index_generation_blob landed
                  \<longrightarrow> root_store shared' blob_name = root_store shared blob_name"
      using store' by simp
    have outside: "\<forall>blob_name. blob_shard blob_name \<noteq> None
                    \<longrightarrow> root_store shared' blob_name = root_store shared blob_name"
      using store' by auto
    have same_reach: "\<And>data. reachable_blobs (root_store shared') data = reachable_blobs (root_store shared) data"
      using reachable_blobs_same_outside_shards[OF outside] .
    have landed': "root_store shared' (Index_generation_blob landed)
                     = root_store shared (Index_generation_blob landed)
                   \<or> root_store shared' (Index_generation_blob landed)
                     = Some (Repository_data_blob repository_data)"
      using store' by simp
    from nonempty have not_empty: "landed \<noteq> empty_repo_gen" by simp
    have safe: "safe_generation_blobs (root_store shared') (generation (root_metadata shared))
                = safe_generation_blobs (root_store shared) (generation (root_metadata shared))"
    proof -
      from not_safe frame have "repository_data_at (root_store shared') (generation (root_metadata shared))
                                  = repository_data_at (root_store shared) (generation (root_metadata shared))"
        by (intro repository_data_at_same_root) simp
      then show ?thesis using same_reach by (simp add: safe_generation_blobs_def split: option.splits)
    qed
    have inflight: "inflight_blobs local' (root_store shared') (root_metadata shared')
                    = inflight_blobs local (root_store shared) (root_metadata shared)"
      using local' shared' same_reach by (simp add: inflight_blobs_def)
    have refs: "root_write_references (root_store shared') (root_operation local')
                = root_write_references (root_store shared) (root_operation local)"
      using local' same_reach by (simp add: root_write_references_def split: option.splits)
    have unresolved: "unresolved_blobs (root_store shared') (root_metadata shared)
        \<subseteq> unresolved_blobs (root_store shared) (root_metadata shared)
          \<union> inflight_blobs local (root_store shared) (root_metadata shared)"
    proof (cases "generation (root_metadata shared) < landed")
      case True
      from unresolved_blobs_write_root[OF frame landed' not_empty, of "root_metadata shared"]
      have "unresolved_blobs (root_store shared') (root_metadata shared)
            \<subseteq> unresolved_blobs (root_store shared) (root_metadata shared)
              \<union> reachable_blobs (root_store shared) repository_data" .
      moreover from True member below
      have "reachable_blobs (root_store shared) repository_data
            \<subseteq> inflight_blobs local (root_store shared) (root_metadata shared)"
        by (auto simp: inflight_blobs_def)
      ultimately show ?thesis by blast
    next
      case False
      show ?thesis
      proof
        fix blob_name
        assume "blob_name \<in> unresolved_blobs (root_store shared') (root_metadata shared)"
        then obtain root_generation where
          range: "generation (root_metadata shared) < root_generation
                  \<and> root_generation \<le> pending_generation (root_metadata shared)"
          and member: "blob_name \<in> safe_generation_blobs (root_store shared') root_generation"
          by (auto simp: unresolved_blobs_def)
        from range False have "root_generation \<noteq> landed" by simp
        with frame have "repository_data_at (root_store shared') root_generation
                           = repository_data_at (root_store shared) root_generation"
          by (intro repository_data_at_same_root) simp
        with member same_reach range show "blob_name \<in> unresolved_blobs (root_store shared) (root_metadata shared)
            \<union> inflight_blobs local (root_store shared) (root_metadata shared)"
          by (auto simp: unresolved_blobs_def safe_generation_blobs_def split: option.splits)
      qed
    qed
    show ?thesis
      using local' shared' safe inflight refs unresolved
      by (auto simp: root_protects_def)
  qed
qed

lemma root_protects_fault_alone:
  assumes "root_fault_guarantee local shared" and "root_fault_alone_step local shared local' shared'"
  shows "root_protects local' shared' \<subseteq> root_protects local shared"
proof (cases "root_late_landing local shared local' shared'")
  case True
  from root_protects_late_landing[OF assms(1) this]
  show ?thesis .
next
  case False
  note not_landing = False
  from assms(1) have base: "root_guarantee local shared"
    and ok: "\<And>operation. root_operation local = Some operation
               \<Longrightarrow> root_resolution_ok (root_store shared) (root_metadata shared) operation"
    by (auto simp: root_fault_guarantee_def)
  from base have ordered: "empty_repo_gen \<le> generation (root_metadata shared)"
    by (simp add: root_guarantee_def generations_ordered_def)
  have refs': "root_write_references (root_store shared') (root_operation local') = {}"
  proof (cases "root_operation local'")
    case None
    then show ?thesis by (simp add: root_write_references_def)
  next
    case (Some operation)
    from root_fault_alone_step_no_data[OF assms(2) Some] not_landing
    show ?thesis using Some by (simp add: root_write_references_def)
  qed
  from assms(2) show ?thesis unfolding root_fault_alone_step_def
  proof (elim disjE)
    assume "root_write_index_blob_failed local shared local' shared'"
    then obtain new repository_data expected repository_store' where
      operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
      and written: "(Write_failed, repository_store') \<in>
          write_blob_atomic
              True
              (Index_generation_blob new)
              (Repository_data_blob repository_data)
              (root_store shared)"
      and local': "root_operation local' = Some Fail_publish"
      and infl: "root_inflight local' = insert (new, repository_data) (root_inflight local)"
      and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
      by (auto simp: root_write_index_blob_failed_def)
    from root_guarantee_operation[OF base operation]
    have "expected = generation (root_metadata shared)" "expected < new" by simp_all
    with ordered have not_empty: "new \<noteq> empty_repo_gen" and not_safe: "new \<noteq> generation (root_metadata shared)"
      by simp_all
    from write_blob_atomic_create_shape[OF written]
    have frame: "\<forall>blob_name. blob_name \<noteq> Index_generation_blob new
                  \<longrightarrow> repository_store' blob_name = root_store shared blob_name"
      and landed: "repository_store' (Index_generation_blob new) = root_store shared (Index_generation_blob new)
                   \<or> repository_store' (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
      by auto
    note fp = footprint_after_root_write[OF frame landed not_empty not_safe]
    have outside: "\<forall>blob_name. blob_shard blob_name \<noteq> None
                    \<longrightarrow> repository_store' blob_name = root_store shared blob_name"
    proof (intro allI impI)
      fix blob_name
      assume "blob_shard blob_name \<noteq> None"
      then have "blob_name \<noteq> Index_generation_blob new" by auto
      with frame show "repository_store' blob_name = root_store shared blob_name" by blast
    qed
    have infl_sub: "root_inflight local' \<subseteq> insert (new, repository_data) (root_inflight local)"
      using infl by simp
    from inflight_blobs_after_root_write[OF outside infl_sub, of "root_metadata shared"]
    have inflight_sub: "inflight_blobs local' repository_store' (root_metadata shared)
        \<subseteq> inflight_blobs local (root_store shared) (root_metadata shared)
          \<union> reachable_blobs (root_store shared) repository_data"
      by simp
    show ?thesis
      using operation shared' refs' inflight_sub fp
      by (auto simp: root_protects_def root_write_references_def)
  next
    assume step: "root_start_resolution local shared local' shared'"
    then have "root_inflight local' = root_inflight local" "shared' = shared"
      by (auto simp: root_start_resolution_def)
    then show ?thesis
      using refs' inflight_blobs_cong[of local' local] by (auto simp: root_protects_def)
  next
    assume step: "root_resolve_list local shared local' shared'"
    then have "root_inflight local' = root_inflight local" "root_store shared' = root_store shared"
      "root_metadata shared' = root_metadata shared"
      by (auto simp: root_resolve_list_def list_blobs_by_prefix_def)
    then show ?thesis
      using refs' inflight_blobs_cong[of local' local] by (auto simp: root_protects_def)
  next
    assume step: "root_resolve_read local shared local' shared'"
    then have "root_inflight local' = root_inflight local" "root_store shared' = root_store shared"
      "root_metadata shared' = root_metadata shared"
      by (auto simp: root_resolve_read_def read_blob_def split: if_splits)
    then show ?thesis
      using refs' inflight_blobs_cong[of local' local] by (auto simp: root_protects_def)
  next
    assume "root_resolve_copy local shared local' shared'"
    then obtain latest repository_data response repository_store' where
      operation: "root_operation local = Some (Resolve_copy latest repository_data)"
      and written: "(response, repository_store') \<in>
          write_blob_atomic
              True
              (Index_generation_blob (generation (root_metadata shared) + 1))
              (Repository_data_blob repository_data)
              (root_store shared)"
      and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
      by (auto simp: root_resolve_copy_def)
    from \<open>root_resolve_copy local shared local' shared'\<close> operation
    have infl: "root_inflight local' \<subseteq> insert (generation (root_metadata shared) + 1, repository_data)
                                              (root_inflight local)"
      by (auto simp: root_resolve_copy_def split: if_splits)
    from ok[OF operation] have at: "repository_data_at (root_store shared) (generation (root_metadata shared))
                                      = Some repository_data"
      by (auto simp: root_resolution_ok.simps)
    from ordered have not_empty: "generation (root_metadata shared) + 1 \<noteq> empty_repo_gen" by simp
    have not_safe: "generation (root_metadata shared) + 1 \<noteq> generation (root_metadata shared)" by simp
    from write_blob_atomic_create_shape[OF written]
    have frame: "\<forall>blob_name. blob_name \<noteq> Index_generation_blob (generation (root_metadata shared) + 1)
                  \<longrightarrow> repository_store' blob_name = root_store shared blob_name"
      and landed: "repository_store' (Index_generation_blob (generation (root_metadata shared) + 1))
                     = root_store shared (Index_generation_blob (generation (root_metadata shared) + 1))
                   \<or> repository_store' (Index_generation_blob (generation (root_metadata shared) + 1))
                     = Some (Repository_data_blob repository_data)"
      by auto
    from footprint_after_root_write[OF frame landed not_empty not_safe]
    have "safe_generation_blobs repository_store' (generation (root_metadata shared))
            \<union> unresolved_blobs repository_store' (root_metadata shared)
          \<subseteq> safe_generation_blobs (root_store shared) (generation (root_metadata shared))
            \<union> unresolved_blobs (root_store shared) (root_metadata shared)
            \<union> reachable_blobs (root_store shared) repository_data"
      by simp
    moreover from at have "reachable_blobs (root_store shared) repository_data
                             \<subseteq> safe_generation_blobs (root_store shared) (generation (root_metadata shared))"
      by (simp add: safe_generation_blobs_def)
    moreover have outside: "\<forall>blob_name. blob_shard blob_name \<noteq> None
                    \<longrightarrow> repository_store' blob_name = root_store shared blob_name"
    proof (intro allI impI)
      fix blob_name
      assume "blob_shard blob_name \<noteq> None"
      then have "blob_name \<noteq> Index_generation_blob (generation (root_metadata shared) + 1)" by auto
      with frame show "repository_store' blob_name = root_store shared blob_name" by blast
    qed
    ultimately show ?thesis
      using shared' refs' inflight_blobs_after_root_write[OF outside infl, of "root_metadata shared"]
      by (auto simp: root_protects_def)
  next
    assume "root_late_landing local shared local' shared'"
    with not_landing show ?thesis by simp
  qed
qed

subsection \<open>A root write in flight has a requester\<close>

text \<open>
  A step of the root protocol starts an operation only by the request of a caller, and an answer
  (the publication or its failure) ends it. The adoption of a resolved generation and the other
  steps of the fault rules need an operation to be in flight.
\<close>

lemma root_resolve_adopt_busy:
  assumes "root_resolve_adopt candidate repository_data local shared local' shared'"
  shows "root_operation local \<noteq> None"
proof -
  from assms obtain latest where "root_operation local = Some (Resolve_adopt
                                                                   latest
                                                                   candidate
                                                                   repository_data)"
    unfolding root_resolve_adopt_def by blast
  then show ?thesis by simp
qed

lemma root_fault_step_busy:
  assumes "root_fault_step local shared event local' shared'" and "root_operation local = None"
  shows "(\<exists>request. event = Some (Root_requested request)) \<or> root_operation local' = None"
proof -
  from assms(2) have no_adopt: "\<And>candidate repository_data.
      \<not> root_resolve_adopt candidate repository_data local shared local' shared'"
    using root_resolve_adopt_busy by blast
  show ?thesis
  using assms no_adopt
  unfolding root_fault_step_def root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def root_write_index_blob_failed_def
    root_start_resolution_def root_resolve_list_def root_resolve_read_def root_resolve_copy_def root_late_landing_def
    root_answer_publish_failed_def
  by simp (elim disjE exE conjE; simp)
qed

lemma root_fault_step_answered:
  assumes "root_fault_step local shared (Some (Root_answered result)) local' shared'"
  shows "root_operation local' = None"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_set_safe_generation_def
    root_answer_publish_failed_def
  by auto

lemma root_fault_alone_step_busy:
  assumes "root_fault_alone_step local shared local' shared'" and "root_operation local' \<noteq> None"
  shows "root_operation local \<noteq> None"
  using assms
  unfolding root_fault_alone_step_def root_write_index_blob_failed_def root_start_resolution_def
    root_resolve_list_def root_resolve_read_def root_resolve_copy_def root_late_landing_def
  by auto

lemma root_adopt_step_busy:
  assumes "root_adopt_step local shared local' shared'"
  shows "root_operation local \<noteq> None"
proof -
  from assms obtain candidate repository_data where
    "root_resolve_adopt candidate repository_data local shared local' shared'"
    unfolding root_adopt_step_def by blast
  then obtain latest where "root_operation local = Some (Resolve_adopt
                                                             latest
                                                             candidate
                                                             repository_data)"
    unfolding root_resolve_adopt_def by blast
  then show ?thesis by simp
qed

lemma root_protocol_step_not_failing:
  assumes "root_protocol_step local shared event local' shared'"
  shows "\<not> root_failing_operation (root_operation local)"
  using assms
  unfolding root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def
  by (auto simp: root_failing_operation_def)

lemma root_fault_step_failing_ends:
  assumes "root_fault_step local shared event local' shared'"
    and "root_failing_operation (root_operation local)"
    and "\<not> root_failing_operation (root_operation local')"
  shows "event = Some (Root_answered Publish_failed) \<and> root_operation local' = None"
proof (cases "root_late_landing local shared local' shared'")
  case True
  then have "root_operation local' = root_operation local" by (auto simp: root_late_landing_def)
  with assms(2,3) show ?thesis by simp
next
  case False
  from assms(1) False have old: "root_protocol_step local shared event local' shared'
                                 \<or> (event = None
                                    \<and> (root_write_index_blob_failed local shared local' shared'
                                       \<or> root_start_resolution local shared local' shared'
                                       \<or> root_resolve_list local shared local' shared'
                                       \<or> root_resolve_read local shared local' shared'
                                       \<or> root_resolve_copy local shared local' shared'))
                                 \<or> (event = Some (Root_answered Publish_failed)
                                    \<and> root_answer_publish_failed local shared local' shared')
                                 \<or> (\<exists>candidate repository_data.
                                      event = Some (Root_resolved candidate repository_data)
                                      \<and> root_resolve_adopt
                                            candidate
                                            repository_data
                                            local
                                            shared
                                            local'
                                            shared')"
    unfolding root_fault_step_def by blast
  from old show ?thesis
  proof (elim disjE conjE exE)
    assume "root_protocol_step local shared event local' shared'"
    from root_protocol_step_not_failing[OF this] assms(2)
    show ?thesis by simp
  next
    assume "event = None" "root_write_index_blob_failed local shared local' shared'"
    then obtain repository_data expected new where
      "root_operation local = Some (Write_root_blob repository_data expected new)"
      by (auto simp: root_write_index_blob_failed_def)
    with assms(2) show ?thesis by (simp add: root_failing_operation_def)
  next
    assume "event = None" "root_start_resolution local shared local' shared'"
    then have "root_operation local' = Some Resolve_list" by (auto simp: root_start_resolution_def)
    with assms(3) show ?thesis by (simp add: root_failing_operation_def)
  next
    assume "event = None" "root_resolve_list local shared local' shared'"
    then have "\<exists>latest. root_operation local' = Some (Resolve_read latest)"
      by (auto simp: root_resolve_list_def)
    with assms(3) show ?thesis by (auto simp: root_failing_operation_def)
  next
    assume "event = None" "root_resolve_read local shared local' shared'"
    then have "\<exists>latest repository_data. root_operation local' = Some (Resolve_adopt
                                                                          latest
                                                                          latest
                                                                          repository_data)"
      by (auto simp: root_resolve_read_def)
    with assms(3) show ?thesis by (auto simp: root_failing_operation_def)
  next
    assume "event = None" "root_resolve_copy local shared local' shared'"
    then have "root_failing_operation (root_operation local')"
      by (auto simp: root_resolve_copy_def root_failing_operation_def split: write_response.splits)
        (metis write_response.exhaust)
    with assms(3) show ?thesis by simp
  next
    assume "event = Some (Root_answered Publish_failed)" "root_answer_publish_failed
                                                              local
                                                              shared
                                                              local'
                                                              shared'"
    then show ?thesis by (auto simp: root_answer_publish_failed_def)
  next
    fix candidate repository_data
    assume "event = Some (Root_resolved candidate repository_data)"
      "root_resolve_adopt candidate repository_data local shared local' shared'"
    then have "root_failing_operation (root_operation local')"
      by (auto simp: root_resolve_adopt_def root_failing_operation_def split: if_splits)
    with assms(3) show ?thesis by simp
  qed
qed

subsection \<open>The writes in flight that a step adds\<close>

text \<open>
  A step of the root protocol or of the adoption leaves the set of writes in flight as it is. A
  step of the root alone adds at most one: the write that failed (its data is the data of the
  operation) or the copy that failed (its data is the data at the safe generation).
\<close>

lemma root_protocol_step_inflight:
  assumes "root_protocol_step local shared event local' shared'"
  shows "root_inflight local' = root_inflight local"
  using assms
  unfolding root_protocol_step_def root_set_pending_generation_def root_ensure_safe_generation_exists_def
    root_mark_repo_corrupted_def root_write_index_blob_def root_start_write_index_gen_def
    root_set_safe_generation_def
  by (elim disjE exE conjE) (auto split: if_splits write_response.splits)

lemma root_adopt_step_inflight:
  assumes "root_adopt_step local shared local' shared'"
  shows "root_inflight local' = root_inflight local"
  using assms by (auto simp: root_adopt_step_def root_resolve_adopt_def)

lemma root_fault_alone_step_inflight:
  assumes "root_fault_guarantee local shared" and "root_fault_alone_step local shared local' shared'"
  shows "root_inflight local' = root_inflight local
         \<or> (\<exists>root_generation repository_data.
              root_inflight local' = insert (root_generation, repository_data) (root_inflight local)
              \<and> ((\<exists>operation. root_operation local = Some operation
                              \<and> root_write_data operation = Some repository_data)
                 \<or> repository_data_at (root_store shared) (generation (root_metadata shared))
                    = Some repository_data))"
  using assms(2) unfolding root_fault_alone_step_def
proof (elim disjE)
  assume "root_write_index_blob_failed local shared local' shared'"
  then obtain repository_data expected new where
    operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
    and "root_inflight local' = insert (new, repository_data) (root_inflight local)"
    unfolding root_write_index_blob_failed_def by auto
  with operation have "root_write_data (Write_root_blob repository_data expected new) = Some repository_data"
    by simp
  then show ?thesis using operation \<open>root_inflight local' = insert (new, repository_data) (root_inflight local)\<close>
    by blast
next
  assume "root_start_resolution local shared local' shared'"
  then show ?thesis by (auto simp: root_start_resolution_def)
next
  assume "root_resolve_list local shared local' shared'"
  then show ?thesis by (auto simp: root_resolve_list_def)
next
  assume "root_resolve_read local shared local' shared'"
  then show ?thesis by (auto simp: root_resolve_read_def)
next
  assume "root_late_landing local shared local' shared'"
  then show ?thesis by (auto simp: root_late_landing_def)
next
  assume copy: "root_resolve_copy local shared local' shared'"
  then obtain latest repository_data response where
    operation: "root_operation local = Some (Resolve_copy latest repository_data)"
    and local': "root_inflight local' = (if response = Write_failed
                               then insert (generation (root_metadata shared) + 1, repository_data)
                                      (root_inflight local)
                               else root_inflight local)"
    unfolding root_resolve_copy_def by auto
  from assms(1) operation have "root_resolution_ok
                                    (root_store shared)
                                    (root_metadata shared)
                                    (Resolve_copy latest repository_data)"
    by (simp add: root_fault_guarantee_def)
  then have "repository_data_at (root_store shared) (generation (root_metadata shared)) = Some repository_data"
    by simp
  with local' show ?thesis by auto
qed

end
