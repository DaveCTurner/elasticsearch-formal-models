theory System_Unresolved_Roots
  imports "System_Register_Restore_Data"
begin

section \<open>The root blobs above the safe generation\<close>

text \<open>
  After an ambiguous failure of a root write the root blob may lie above the safe generation, and the
  next write resolves the root generation: it adopts the greatest root blob, which then becomes the
  safe generation. At most one root blob lies above the safe generation (the pending generation is
  at most one above it, a write that finds it above resolves first), and it holds the data at the
  safe generation (a copy of it), the data of the write in flight, or the data of a write that failed
  (a member of @{const system_unresolved}). The clauses of this theory say that, so that the adoption
  of the blob is a step from data of known shape to data of known shape.
\<close>

text \<open>
  The positions of the root operation at which no write is in flight and none is started: the resolution
  before the copy, and the operation not yet begun. While a failed write is unresolved the root is at
  one of them.
\<close>

primrec root_quiet_write :: "root_write \<Rightarrow> bool"
  where "root_quiet_write (Claim_generation repository_data expected) = True"
  | "root_quiet_write (Ensure_root_exists repository_data expected new) = False"
  | "root_quiet_write (Mark_root_corrupted corrupted) = False"
  | "root_quiet_write (Write_root_blob repository_data expected new) = False"
  | "root_quiet_write (Commit_root repository_data expected new) = False"
  | "root_quiet_write Fail_publish = False"
  | "root_quiet_write Resolve_list = True"
  | "root_quiet_write (Resolve_read latest) = True"
  | "root_quiet_write (Resolve_adopt latest candidate repository_data) = True"
  | "root_quiet_write (Resolve_copy latest repository_data) = False"

definition root_quiet_operation :: "root_write option \<Rightarrow> bool"
  where "root_quiet_operation operation =
    (case operation of None \<Rightarrow> True | Some write \<Rightarrow> root_quiet_write write)"

text \<open>
  The positions the root may be at while a failed write is unresolved: a quiet one, the copy of the
  resolution (the failed write may still land, so the data stays unresolved while the resolution
  copies the safe data forward), or the answer that the copy failed.
\<close>

definition root_resolving_operation :: "root_write option \<Rightarrow> bool"
  where "root_resolving_operation operation =
    (root_quiet_operation operation
     \<or> (\<exists>latest repository_data. operation = Some (Resolve_copy latest repository_data))
     \<or> operation = Some Fail_publish)"

text \<open>
  The positions at which the root blob of the write in flight may be in the store: after the claim,
  until the answer.
\<close>

primrec root_writing_write :: "root_write \<Rightarrow> bool"
  where "root_writing_write (Claim_generation repository_data expected) = False"
  | "root_writing_write (Ensure_root_exists repository_data expected new) = True"
  | "root_writing_write (Mark_root_corrupted corrupted) = True"
  | "root_writing_write (Write_root_blob repository_data expected new) = True"
  | "root_writing_write (Commit_root repository_data expected new) = True"
  | "root_writing_write Fail_publish = True"
  | "root_writing_write Resolve_list = False"
  | "root_writing_write (Resolve_read latest) = False"
  | "root_writing_write (Resolve_adopt latest candidate repository_data) = False"
  | "root_writing_write (Resolve_copy latest repository_data) = False"

definition root_writing_operation :: "root_write option \<Rightarrow> bool"
  where "root_writing_operation operation =
    (case operation of None \<Rightarrow> False | Some write \<Rightarrow> root_writing_write write)"

text \<open>The data of the finalize or the delete that waits for its write.\<close>

definition awaiting_data :: "system \<Rightarrow> repository_data \<Rightarrow> bool"
  where "awaiting_data sys repository_data =
    ((\<exists>snapshot_id expected existing.
        system_finalize sys = Some (Finalizer_Contract.Await_publication
                                        snapshot_id
                                        expected
                                        existing
                                        repository_data))
     \<or> (\<exists>run rewrite_map.
          system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                        run
                                        rewrite_map
                                        repository_data)))"

text \<open>
  The data that the adoption of a root blob above the safe generation may make the safe data: the
  data at the safe generation, or the data of a failed write.
\<close>

definition adoptable_data :: "system \<Rightarrow> repository_data \<Rightarrow> bool"
  where "adoptable_data sys repository_data =
    (register_data sys = Some repository_data \<or> repository_data \<in> system_unresolved sys)"

definition link_unresolved_roots :: "system \<Rightarrow> bool"
  where "link_unresolved_roots sys =
    (pending_generation (system_metadata (system_common sys))
       \<le> generation (system_metadata (system_common sys)) + 1
     \<and> (system_unresolved sys \<noteq> {}
        \<longrightarrow> generation (system_metadata (system_common sys))
              < pending_generation (system_metadata (system_common sys))
          \<and> root_resolving_operation (root_operation (system_root sys)))
     \<and> (\<forall>root_generation repository_data.
          generation (system_metadata (system_common sys)) < root_generation
          \<longrightarrow> repository_data_at (system_store (system_common sys)) root_generation = Some repository_data
            \<or> (root_generation, repository_data) \<in> root_inflight (system_root sys)
          \<longrightarrow> adoptable_data sys repository_data
            \<or> (root_writing_operation (root_operation (system_root sys))
               \<and> awaiting_data sys repository_data))
     \<and> (root_failing_operation (root_operation (system_root sys))
        \<longrightarrow> generation (system_metadata (system_common sys))
              < pending_generation (system_metadata (system_common sys))
        \<longrightarrow> old_data_awaiting sys))"

lemma link_unresolved_roots_initial:
  assumes "system_initial sys"
  shows "link_unresolved_roots sys"
  using assms
  by (simp add: link_unresolved_roots_def system_initial_def root_initial_def old_data_awaiting_def
      finalizer_initial_def delete_initial_def root_view_def initial_repository_metadata_def
      repository_data_at_def root_failing_operation_def)

text \<open>
  The adoption of a root blob: the data adopted is the data of the root blob of the candidate, and it
  is the data at the safe generation or the data of a failed write.
\<close>

lemma root_adopt_candidate:
  assumes "system_guarantee sys" and "link_unresolved_roots sys"
    and "root_fault_step
             (system_root sys)
             (root_view (system_common sys))
             (Some (Root_resolved candidate repository_data))
             root_after
             shared_after"
  shows "repository_data_at (system_store (system_common sys)) candidate = Some repository_data
         \<and> generation (system_metadata (system_common sys)) \<le> candidate
         \<and> adoptable_data sys repository_data"
proof -
  from root_fault_step_resolved[OF assms(3)] obtain latest where
    op: "root_operation (system_root sys) = Some (Resolve_adopt latest candidate repository_data)"
    unfolding root_resolve_adopt_def by blast
  from assms(1) have "root_fault_clauses (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from this[unfolded root_fault_clauses_def] op
  have "root_resolution_ok
            (root_store (root_view (system_common sys)))
            (root_metadata (root_view (system_common sys)))
            (Resolve_adopt latest candidate repository_data)"
    by blast
  then have ok: "latest \<le> candidate"
    "generation (system_metadata (system_common sys)) \<le> candidate"
    "\<forall>root_generation. latest \<le> root_generation \<longrightarrow> generation (system_metadata (system_common sys)) \<le> root_generation
        \<longrightarrow> root_generation \<le> candidate
        \<longrightarrow> repository_data_at (system_store (system_common sys)) root_generation = Some repository_data"
    by (simp_all add: root_view_def)
  then have at: "repository_data_at (system_store (system_common sys)) candidate = Some repository_data" by blast
  show ?thesis
  proof (cases "candidate = generation (system_metadata (system_common sys))")
    case True
    with at have "register_data sys = Some repository_data" by (simp add: register_data_def)
    then show ?thesis using at ok(2) by (simp add: adoptable_data_def)
  next
    case False
    with ok(2) have above: "generation (system_metadata (system_common sys)) < candidate" by simp
    from assms(2)[unfolded link_unresolved_roots_def] above at op
    have "adoptable_data sys repository_data
          \<or> (root_writing_operation (root_operation (system_root sys))
             \<and> awaiting_data sys repository_data)"
      by blast
    with op show ?thesis using at ok(2) by (auto simp: root_writing_operation_def)
  qed
qed

text \<open>
  The data of a failed write is the data at the safe generation with one snapshot added, or unchanged
  when it is there already (a finalize), or
  with the snapshots of a delete removed (a delete): the data that the write would have published.
\<close>

definition link_unresolved_shape :: "system \<Rightarrow> bool"
  where "link_unresolved_shape sys =
    (\<forall>repository_data old. repository_data \<in> system_unresolved sys
       \<longrightarrow> register_data sys = Some old
       \<longrightarrow> (\<exists>snapshot_id results metas. repository_data
                                      = finalize_add_snapshot snapshot_id results metas old)
         \<or> (\<exists>(run :: delete_run) rewrite_map. old = run_old run
                                              \<and> repository_data = remove_snapshots
                                                                      (run_targets run)
                                                                      (rewrite_updates rewrite_map)
                                                                      old))"

lemma link_unresolved_shape_initial:
  assumes "system_initial sys"
  shows "link_unresolved_shape sys"
  using assms by (simp add: link_unresolved_shape_def system_initial_def)

text \<open>
  After the adoption the register holds the adopted data: the safe generation is the candidate and the
  store is unchanged.
\<close>

lemma adoption_register:
  assumes "system_guarantee sys" and "link_unresolved_roots sys"
    and rstep: "root_fault_step
                    (system_root sys)
                    (root_view (system_common sys))
                    (Some (Root_resolved candidate repository_data))
                    root_after
                    shared_after"
    and common: "system_common sys' = root_inject shared_after (system_common sys)"
  shows "register_data sys' = Some repository_data
         \<and> adoptable_data sys repository_data
         \<and> generation (system_metadata (system_common sys')) = candidate
         \<and> system_store (system_common sys') = system_store (system_common sys)"
proof -
  from root_adopt_candidate[OF assms(1,2) rstep]
  have at: "repository_data_at (system_store (system_common sys)) candidate = Some repository_data"
    and adopt: "adoptable_data sys repository_data" by simp_all
  from root_fault_step_resolved[OF rstep, unfolded root_resolve_adopt_def]
  obtain latest metadata' where
    task: "(True, metadata') = resolve_generation_task candidate (root_metadata (root_view (system_common sys)))"
    and sh: "shared_after = (root_view (system_common sys))\<lparr>root_metadata := metadata'\<rparr>"
    by blast
  from task have "metadata' = (root_metadata (root_view (system_common sys)))\<lparr>generation := candidate\<rparr>"
    unfolding resolve_generation_task_def by (auto split: if_splits)
  with sh common at show ?thesis
    by (simp add: adopt register_data_def root_inject_def root_view_def)
qed

end
