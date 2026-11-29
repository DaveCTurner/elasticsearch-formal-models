theory Root_Protocol_Faults
  imports Root_Protocol_Guarantees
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
     \<and> (\<forall>root_generation. latest < root_generation
           \<longrightarrow> repository_store (Index_generation_blob root_generation) = None)
     \<and> repository_data_at repository_store latest \<noteq> None)"
  | "root_resolution_ok repository_store metadata (Resolve_adopt latest candidate repository_data) =
    (latest \<le> candidate
     \<and> generation metadata \<le> candidate
     \<and> candidate \<le> pending_generation metadata
     \<and> (\<forall>root_generation. latest \<le> root_generation \<longrightarrow> root_generation \<le> candidate
           \<longrightarrow> repository_data_at repository_store root_generation = Some repository_data)
     \<and> (\<forall>root_generation. candidate < root_generation
           \<longrightarrow> repository_store (Index_generation_blob root_generation) = None))"
  | "root_resolution_ok repository_store metadata (Resolve_copy latest repository_data) =
    (latest \<le> generation metadata
     \<and> generation metadata < pending_generation metadata
     \<and> (\<forall>root_generation. latest \<le> root_generation \<longrightarrow> root_generation \<le> generation metadata
           \<longrightarrow> repository_data_at repository_store root_generation = Some repository_data)
     \<and> (\<forall>root_generation. generation metadata < root_generation
           \<longrightarrow> repository_store (Index_generation_blob root_generation) = None))"

definition root_fault_guarantee :: "root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_fault_guarantee local shared =
    (root_guarantee local shared
     \<and> unresolved_intact (root_store shared) (root_metadata shared)
     \<and> written_roots_present local shared
     \<and> (\<forall>operation. root_operation local = Some operation
          \<longrightarrow> root_resolution_ok (root_store shared) (root_metadata shared) operation))"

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
           write_blob
               True
               (Index_generation_blob new)
               (Repository_data_blob repository_data)
               (root_store shared)
       \<and> local' = local\<lparr>
         root_operation    := Some Fail_publish,
         root_written_data := (if repository_store' (Index_generation_blob new) \<noteq> None
                               then (root_written_data local)(new \<mapsto> repository_data)
                               else root_written_data local)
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
           write_blob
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
         root_written_data := (if response \<noteq> Already_exists
                                  \<and> repository_store' (Index_generation_blob (generation (root_metadata shared) + 1))
                                    \<noteq> None
                               then (root_written_data local)(generation (root_metadata shared) + 1
                                                                \<mapsto> repository_data)
                               else root_written_data local)
       \<rparr>
       \<and> shared' = shared\<lparr>root_store := repository_store'\<rparr>)"

definition root_fault_step ::
  "root_local \<Rightarrow> root_shared \<Rightarrow> root_event option \<Rightarrow> root_local \<Rightarrow> root_shared \<Rightarrow> bool"
  where "root_fault_step local shared event local' shared' =
    (root_protocol_step local shared event local' shared'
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
          \<and> root_resolve_adopt candidate repository_data local shared local' shared'))"

subsection \<open>Rules that change only the position\<close>

text \<open>
  A step that leaves the store, the register and the ghosts alone and moves the write to a position
  whose clause holds keeps the guarantee. The positions the happy path has are not changed to here.
\<close>

lemma fault_guarantee_position:
  assumes "root_fault_guarantee local shared"
    and "root_store shared' = root_store shared" "root_metadata shared' = root_metadata shared"
    and "root_written_data local' = root_written_data local"
    and "root_claimed_generations local' = root_claimed_generations local"
    and "root_index_blob_written_twice local' = root_index_blob_written_twice local"
    and "\<And>operation. root_operation local' = Some operation
           \<Longrightarrow> root_write_ok (root_store shared) (root_metadata shared) operation
             \<and> root_resolution_ok (root_store shared) (root_metadata shared) operation"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    by (simp_all add: root_fault_guarantee_def)
  have "root_guarantee local' shared'"
    by (rule guarantee_with_operation[OF base assms(2,3,4,5,6)]) (use assms(7) in blast)
  moreover have "written_roots_present local' shared'"
    using written assms(2,3,4) by (simp add: written_roots_present_def)
  ultimately show ?thesis
    using unresolved assms(2,3,7) by (auto simp: root_fault_guarantee_def)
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
    "\<forall>root_generation. latest < root_generation
       \<longrightarrow> root_store shared (Index_generation_blob root_generation) = None"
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
    and data: "\<And>root_generation. latest \<le> root_generation \<Longrightarrow> root_generation \<le> candidate
                \<Longrightarrow> repository_data_at (root_store shared) root_generation = Some repository_data"
    and none: "\<And>root_generation. candidate < root_generation
                \<Longrightarrow> root_store shared (Index_generation_blob root_generation) = None"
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
    from data[of candidate] bounds(1) have "repository_data_at (root_store shared) candidate = Some repository_data"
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
    using local' shared' metadata' bounds data none by (auto split: if_splits)
  ultimately show ?thesis using guarantee by (simp add: root_fault_guarantee_def)
qed

end
