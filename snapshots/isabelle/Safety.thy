theory Safety
  imports System_Invariant
begin

section \<open>Safety theorems\<close>

text \<open>
  The generations a reader may use: the safe generation. A written but uncommitted pending
  generation is not yet readable by the elected master, which reads only the safe one.
\<close>

definition readable_generations :: "system_state \<Rightarrow> generation set"
  where "readable_generations state = {generation (repository_metadata state)}"

text \<open>Every generation a reader may use is intact.\<close>

theorem repository_never_corrupted:
  assumes "system.reachable state"
  shows "\<forall>readable_generation \<in> readable_generations state.
           intact (blob_store state) readable_generation"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def integrity_invariant_def safe_generation_intact_def
      readable_generations_def)

text \<open>The corruption detector never fires: the safe generation is never the corrupted sentinel.\<close>

theorem repository_never_marked_corrupted:
  assumes "system.reachable state"
  shows "generation (repository_metadata state) \<noteq> corrupted_repo_gen"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def integrity_invariant_def generation_not_corrupted_def)

text \<open>No create-if-absent write of an existing root blob is ever attempted.\<close>

theorem index_blobs_write_once:
  assumes "system.reachable state"
  shows "\<not> index_blob_written_twice state"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def generation_invariant_def no_index_blob_overwrite_def)

text \<open>
  No blob is ever replaced: every write of a data node or of the master that may overwrite finds
  its target absent, so a blob that a readable generation references keeps the content it was written
  with. The one blob overwritten in place, @{text "index.latest"}, is never referenced.
\<close>

theorem blobs_never_overwritten:
  assumes "system.reachable state"
  shows "\<not> blob_overwritten state"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def integrity_invariant_def no_blob_overwrite_def)

text \<open>The pending generation never falls below the safe one.\<close>

theorem pending_generation_at_least_generation:
  assumes "system.reachable state"
  shows "generation (repository_metadata state) \<le> pending_generation (repository_metadata state)"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def generation_invariant_def generation_at_most_pending_def)

text \<open>
  A snapshot whose creation was acknowledged is restorable from then on, until a delete of it
  starts: it is in the data of the safe generation, which is intact, so every blob a restore of it
  reads is present. The statement is about the blobs. It does not say that a restore succeeds:
  version compatibility, metadata transformation and the allocation of the restored shards are
  outside it. @{const delete_started} is always empty, because deletes of snapshots are not modelled.
\<close>

theorem created_snapshot_restorable:
  assumes "system.reachable state"
    and "snapshot \<in> finalized state"
    and "snapshot \<notin> delete_started state"
  shows "restorable (blob_store state) (generation (repository_metadata state)) snapshot"
proof -
  note invariant = reachable_system_invariant[OF assms(1)]
  from invariant have integrity: "integrity_invariant state"
    and history: "finalization_history state"
    by (simp_all add: system_invariant_def restore_invariant_def)
  from finalized_in_safe_data[OF integrity history assms(2)]
  obtain repository_data where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data"
    and member: "snapshot \<in> snapshots repository_data"
    by blast
  from integrity have "intact (blob_store state) (generation (repository_metadata state))"
    and "\<forall>blob_name content. blob_store state blob_name = Some content
           \<longrightarrow> content_fits blob_name content"
    by (auto simp: integrity_invariant_def safe_generation_intact_def blobs_typed_def)
  from intact_restorable[OF this(1) read member this(2)]
  show ?thesis .
qed

text \<open>
  Every read a restore performs succeeds: the blob that the next step of any restore in flight
  reads is present. This is what @{const restorable} guarantees. The same scope remark as for
  @{thm created_snapshot_restorable} applies.
\<close>

theorem restore_reads_succeed:
  assumes "system.reachable state"
  shows "\<forall>restore_record \<in> restore_snapshots_in_flight state.
           restore_snapshot_next_reads restore_record \<subseteq> present_blobs (blob_store state)"
    and "\<forall>restore_record \<in> restore_shards_in_flight state.
           restore_shard_next_reads restore_record \<subseteq> present_blobs (blob_store state)"
  using reachable_system_invariant[OF assms] restore_snapshot_next_reads_present
    restore_shard_next_reads_present
  by (auto simp: system_invariant_def restore_invariant_def)

text \<open>
  No snapshot is lost. A finalized snapshot is in the data written at every generation from the
  one at which it was finalized, until a delete of it starts. A generation is written once its root
  blob has been written, so this covers the pending generation, written but not yet committed,
  which a reader that lists the repository directly may read, and generations whose root blob the
  cleanup has since deleted. A writer building on stale data would drop snapshots while every blob
  still looked intact. @{const delete_started} is always empty, because deletes of snapshots are not
  modelled, so the premise that no delete has started holds vacuously.
\<close>

theorem no_lost_updates:
  assumes "system.reachable state"
    and "snapshot \<in> finalized state"
    and "snapshot \<notin> delete_started state"
  shows "\<forall>root_generation \<ge> finalization_generation state snapshot.
           root_generation \<in> written_generations state
           \<longrightarrow> snapshot \<in> snapshots_in state root_generation"
proof -
  from reachable_system_invariant[OF assms(1)] have history: "finalization_history state"
    by (simp add: system_invariant_def restore_invariant_def)
  then have recorded: "finalizations_recorded state"
    and keeps: "written_data_keeps_finalized state"
    by (simp_all add: finalization_history_def)
  from recorded assms(2) obtain finalization_gen where
    fin: "finalization_generations state snapshot = Some finalization_gen"
    by (auto simp: finalizations_recorded_def)
  then have "finalization_generation state snapshot = finalization_gen"
    by (simp add: finalization_generation_def)
  with keeps fin show ?thesis
    unfolding written_data_keeps_finalized_def by blast
qed

text \<open>
  The steps that are allowed to lower the safe generation. The Java has such paths: the cluster-state
  task of @{text writeIndexGen} resets @{text generation} to @{const empty_repo_gen} when the
  expected generation is empty and to the expected generation when the metadata is uninitialised or
  the repository is in best-effort mode, and @{text initializeRepoGenerationTracking} sets it to the
  generation loaded from the container when it is unknown (steps/M0-java-notes.md section 3). The
  model has no rule that does any of this: it starts from the empty generation and every rule that
  moves the safe generation moves it up. The corruption detector @{text markRepoCorrupted} does set
  it to the corrupted sentinel, but it is unreachable. So the relation is empty. A later rule that
  can lower the safe generation must be added to it, and the theorem below then says exactly which
  steps escape the monotonicity.
\<close>

definition reset_step :: "system_state \<Rightarrow> system_state \<Rightarrow> bool"
  where "reset_step state state' = False"

lemma set_safe_generation_keeps_generation_monotonic:
  assumes "generation_invariant state"
    and "set_safe_generation state state'"
  shows "generation (repository_metadata state) \<le> generation (repository_metadata state')"
proof -
  from assms(2) obtain snapshot repository_data expected new where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_safe_generation repository_data expected new))"
    by (auto simp: set_safe_generation_def)
  from generation_invariant_claim[OF assms(1) in_flight, of new]
    generation_invariant_operation[OF assms(1) in_flight]
  have "expected < new" and "generation (repository_metadata state) = expected" by simp_all
  with assms(2) in_flight show ?thesis
    by (auto simp: set_safe_generation_def set_safe_generation_task_def split: if_splits)
qed

text \<open>
  The safe generation never decreases, except by a step of @{const reset_step}, which the model
  does not have. The pending generation is never below the safe one in a reachable state
  (@{thm pending_generation_at_least_generation}).
\<close>

theorem generation_monotonic:
  assumes "system.reachable state"
    and "system_step state state'"
  shows "generation (repository_metadata state) \<le> generation (repository_metadata state')
         \<or> reset_step state state'"
proof -
  note invariant = reachable_system_invariant[OF assms(1)]
  then have generation_invariant: "generation_invariant state"
    and integrity: "integrity_invariant state"
    by (simp_all add: system_invariant_def)
  show ?thesis
  proof (cases "mark_repo_corrupted state state'")
    case True
    with mark_repo_corrupted_impossible[OF generation_invariant integrity]
    show ?thesis by blast
  next
    case not_corrupted: False
    show ?thesis
    proof (cases "set_safe_generation state state'")
      case True
      with set_safe_generation_keeps_generation_monotonic[OF generation_invariant]
      show ?thesis
        by blast
    next
      case False
      from system_step_generation_finalized[OF assms(2) False not_corrupted]
      show ?thesis by simp
    qed
  qed
qed

text \<open>
  The generation the elected master reads, the safe generation, never goes backwards along a run:
  for two states of one run, the later one reads a generation at least as high as the earlier one.
\<close>

lemma reachable_run:
  assumes "system.reachable state"
    and "system_step\<^sup>*\<^sup>* state state'"
  shows "system.reachable state'"
  using assms(2,1) by (induction rule: rtranclp_induct) (auto intro: system.reachable_step)

theorem generation_read_never_decreases:
  assumes "system.reachable state"
    and "system_step\<^sup>*\<^sup>* state state'"
  shows "generation (repository_metadata state) \<le> generation (repository_metadata state')"
  using assms(2,1)
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by simp
next
  case (step intermediate final)
  from reachable_run[OF step.prems step.hyps(1)] have "system.reachable intermediate" .
  from generation_monotonic[OF this step.hyps(2)] step.IH[OF step.prems]
  show ?case
    by (auto simp: reset_step_def)
qed

section \<open>Supporting statements\<close>

subsection \<open>Internal consistency of the repository data\<close>

text \<open>
  The data of every generation whose root blob has been written is internally consistent: the
  shards a snapshot records have shard generations and the shard generations are exactly those of
  the snapshots' shards, and the index metadata blobs are those of the snapshots' indices. This is
  the data of every written generation, not only of the safe one: the generations whose root blob
  the cleanup has since deleted and the pending generation, which is written before it is
  committed. Snapshot ids are unique because the model keeps them in a set. The Java's check that
  snapshot names are unique is not modelled (@{const repository_data_consistent}).
\<close>

theorem written_data_internally_consistent:
  assumes "system.reachable state"
    and "written_repository_data state root_generation = Some repository_data"
  shows "repository_data_consistent repository_data"
  using reachable_system_invariant[OF assms(1)] assms(2)
  by (auto simp: system_invariant_def data_consistency_invariant_def written_data_consistent_def)

text \<open>In particular the data a reader of the safe generation resolves is consistent.\<close>

corollary safe_data_internally_consistent:
  assumes "system.reachable state"
    and "repository_data_at (blob_store state) (generation (repository_metadata state))
         = Some repository_data"
  shows "repository_data_consistent repository_data"
  using reachable_system_invariant[OF assms(1)] assms(2)
  by (auto simp: system_invariant_def restore_invariant_def intro: safe_data_consistent)

end
