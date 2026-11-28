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
  with. (The repository's @{text "index.latest"} is not modelled.)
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
  it to the corrupted sentinel, but it is unreachable. So the relation is empty. A rule that
  could lower the safe generation would belong to it, and the theorem below then says exactly which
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

subsection \<open>Sound shard generation blobs\<close>

text \<open>
  The weak invariant of DESIGN.md section 15. A shard generation blob that the data of a written
  generation references and that is in the store is sound: it lists every data file of every shard
  snapshot the data records for that shard (the lower bound, an inclusion, so it may list more),
  and every data blob it lists is present (the danger bound), so a later snapshot that reuses a
  blob from it reuses one that exists. The entries it may list beyond the data's own snapshots need
  not be restorable, and nothing requires them to be: no statement here, and no clause or proof
  behind it, uses equality between the files a shard generation blob lists and those of the data's
  snapshots. A shard generation blob that the data does not reference is not covered: the data node
  writes it before the data blobs it lists, and before the master has finalized the snapshot.
  A reference to a blob that is not in the store is not covered either: the cleanup removes the
  blobs of an old generation, so only the generations a reader may use are known to be present
  (the corollary below).
\<close>

theorem shard_generation_blobs_sound:
  assumes "system.reachable state"
    and "written_repository_data state root_generation = Some repository_data"
    and "shard_generations repository_data index shard = Some (Shard_generation uuid)"
    and "blob_store state (Shard_generation_blob index shard uuid) \<noteq> None"
  shows "shard_generation_sound (blob_store state) repository_data index shard uuid"
  using reachable_system_invariant[OF assms(1)] assms(2,3,4)
  by (auto simp: system_invariant_def shard_generation_invariant_def
      written_shard_generations_sound_def data_shard_generations_sound_def)

text \<open>
  For the safe generation, which is intact, every shard generation blob it references is present,
  so each is sound without a proviso.
\<close>

corollary safe_generation_shard_generations_sound:
  assumes "system.reachable state"
    and "repository_data_at (blob_store state) (generation (repository_metadata state))
         = Some repository_data"
    and "shard_generations repository_data index shard = Some (Shard_generation uuid)"
  shows "shard_generation_sound (blob_store state) repository_data index shard uuid"
proof -
  note invariant = reachable_system_invariant[OF assms(1)]
  from invariant have base: "base_invariant state" and sound: "written_shard_generations_sound state"
    by (simp_all add: system_invariant_def base_invariant_def shard_generation_invariant_def)
  from invariant have intact: "intact (blob_store state) (generation (repository_metadata state))"
    by (simp add: system_invariant_def integrity_invariant_def safe_generation_intact_def)
  with assms(2) have "reachable_blobs (blob_store state) repository_data
                      \<subseteq> present_blobs (blob_store state)"
    by (auto simp: intact_def)
  moreover have "Shard_generation_blob index shard uuid \<in> reachable_blobs (blob_store state) repository_data"
    using assms(3)
    by (auto simp: reachable_blobs_def blob_closure_def referenced_blobs_def shard_generation_blobs_def)
  ultimately have "blob_store state (Shard_generation_blob index shard uuid) \<noteq> None"
    by (auto simp: present_blobs_def)
  moreover from safe_data_sound[OF base sound] safe_data_read[OF assms(2)]
  have "data_shard_generations_sound (blob_store state) repository_data" by simp
  ultimately show ?thesis using assms(3) by (simp add: data_shard_generations_sound_def)
qed

text \<open>
  The shard generation blob that each shard status of a snapshot in progress names is sound for the
  data of the safe generation, in the sense that fits it. A shard assigned a generation names the
  blob the data of the safe generation references, which is sound. A shard that has reported names
  the blob it wrote, which lists the files of its own shard snapshot and, by the lower bound,
  those of every earlier snapshot of the shard, and whose listed data blobs are present.
\<close>

theorem shard_statuses_name_sound_generations:
  assumes "system.reachable state"
    and "snapshots_in_progress state snapshot = Some statuses"
  shows "statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
           \<Longrightarrow> shard_generation_sound (blob_store state) (safe_data state) index shard uuid"
    and "statuses (index, shard) = Some (Shard_success (Shard_generation uuid))
           \<Longrightarrow> reported_shard_sound (blob_store state) (safe_data state) snapshot index shard uuid
             \<and> shard_generation_blob_ok (blob_store state) index shard uuid"
proof -
  note invariant = reachable_system_invariant[OF assms(1)]
  from invariant have base: "base_invariant state"
    and sound: "written_shard_generations_sound state"
    and recorded: "init_statuses_recorded state"
    and reported: "reported_statuses_sound state"
    and in_progress: "in_progress_integrity state"
    by (simp_all add: system_invariant_def base_invariant_def shard_generation_invariant_def
        integrity_invariant_def)
  show "statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
          \<Longrightarrow> shard_generation_sound (blob_store state) (safe_data state) index shard uuid"
  proof -
    assume init: "statuses (index, shard) = Some (Shard_init (Shard_generation uuid))"
    from recorded assms(2) init have "Shard_generation uuid
                                      = recorded_shard_generation (safe_data state) index shard"
      by (auto simp: init_statuses_recorded_def)
    from recorded_shard_generation_uuid[OF this[symmetric]]
    have current: "shard_generations (safe_data state) index shard = Some (Shard_generation uuid)" .
    from in_progress assms(2) init have "shard_generation_blob_ok
                                             (blob_store state)
                                             index
                                             shard
                                             uuid"
      by (auto simp: in_progress_integrity_def)
    then have "blob_store state (Shard_generation_blob index shard uuid) \<noteq> None"
      by (auto simp: shard_generation_blob_ok_def)
    with safe_data_sound[OF base sound] current show ?thesis
      by (simp add: data_shard_generations_sound_def)
  qed
  show "statuses (index, shard) = Some (Shard_success (Shard_generation uuid))
          \<Longrightarrow> reported_shard_sound (blob_store state) (safe_data state) snapshot index shard uuid
            \<and> shard_generation_blob_ok (blob_store state) index shard uuid"
  proof -
    assume success: "statuses (index, shard) = Some (Shard_success (Shard_generation uuid))"
    from reported assms(2) success have
      "\<exists>reported_uuid. Shard_generation uuid = Shard_generation reported_uuid
                       \<and> reported_shard_sound
                             (blob_store state)
                             (safe_data state)
                             snapshot
                             index
                             shard
                             reported_uuid"
      unfolding reported_statuses_sound_def by blast
    moreover from in_progress assms(2) success have
      "shard_generation_blob_ok (blob_store state) index shard uuid"
      by (auto simp: in_progress_integrity_def)
    ultimately show ?thesis by auto
  qed
qed

text \<open>
  The shard generation blob that each shard snapshot record in flight names, measured against the
  data of the safe generation. The record that has still to read the blob names the blob the data
  references, which is sound. The record that has read it holds a history that satisfies the lower
  bound. The record that has written the new blob has a blob that is the history with an entry for
  the snapshot's files, so the lower bound holds for it, while the data blobs it lists may still be
  outstanding (the danger bound for that position is the existing clause that every listed stored
  blob is present or outstanding). The record that has written its shard-level @{text "snap-"}
  blob holds the pair the report hands to the master.
\<close>

theorem shard_records_name_sound_generations:
  assumes "system.reachable state"
    and "shard_in_flight state key = Some shard_record"
  shows "shard_record = Read_shard_generation snapshot index shard uuid
           \<Longrightarrow> shard_generation_sound (blob_store state) (safe_data state) index shard uuid"
    and "shard_record = Write_shard_generation_blob snapshot index shard history
           \<Longrightarrow> shard_snapshots_listed (blob_store state) (safe_data state) index shard history
             \<and> shard_names_recorded (safe_data state) index shard history"
    and "shard_record = Write_data_blobs snapshot index shard new files outstanding
           \<Longrightarrow> \<exists>entries. blob_store state (Shard_generation_blob index shard new)
                        = Some (Shard_generation_content entries)
                       \<and> entry_includes entries (snapshot_name_of snapshot) files
                       \<and> shard_snapshots_listed
                             (blob_store state)
                             (safe_data state)
                             index
                             shard
                             entries
                       \<and> shard_names_recorded
                             (safe_data state)
                             index
                             shard
                             (entries(snapshot_name_of snapshot := None))"
    and "shard_record = Report_shard_generation snapshot index shard new
           \<Longrightarrow> reported_shard_sound (blob_store state) (safe_data state) snapshot index shard new"
proof -
  note invariant = reachable_system_invariant[OF assms(1)]
  from invariant have records: "shard_records_listed state"
    by (simp add: system_invariant_def shard_generation_invariant_def)
  from shard_records_listedD[OF records assms(2)] have listed: "shard_record_listed state shard_record" .
  show "shard_record = Read_shard_generation snapshot index shard uuid
          \<Longrightarrow> shard_generation_sound (blob_store state) (safe_data state) index shard uuid"
    using listed shard_statuses_name_sound_generations(1)[OF assms(1)] by auto
  show "shard_record = Write_shard_generation_blob snapshot index shard history
          \<Longrightarrow> shard_snapshots_listed (blob_store state) (safe_data state) index shard history
            \<and> shard_names_recorded (safe_data state) index shard history"
    using listed by auto
  show "shard_record = Write_data_blobs snapshot index shard new files outstanding
          \<Longrightarrow> \<exists>entries. blob_store state (Shard_generation_blob index shard new)
                       = Some (Shard_generation_content entries)
                      \<and> entry_includes entries (snapshot_name_of snapshot) files
                      \<and> shard_snapshots_listed
                            (blob_store state)
                            (safe_data state)
                            index
                            shard
                            entries
                      \<and> shard_names_recorded
                            (safe_data state)
                            index
                            shard
                            (entries(snapshot_name_of snapshot := None))"
    using listed by auto
  show "shard_record = Report_shard_generation snapshot index shard new
          \<Longrightarrow> reported_shard_sound (blob_store state) (safe_data state) snapshot index shard new"
    using listed by auto
qed

subsection \<open>Snapshot immutability\<close>

text \<open>
  Once a snapshot is finalized, the shards it records and the references of those shards are, in the
  data of every generation written from its finalization on, those it had in the data its root blob
  was first written with. The statement is over the ghost history of the root blobs, so it covers
  the pending generation and the generations whose root blob the cleanup has deleted. It is derived
  step by step from @{const keeps_snapshots}: the data a finalize writes keeps every snapshot of the
  data at the expected generation unchanged. Deletes are not modelled, so there is no premise that
  none has started. A delete step would have to restrict the generations the statement covers.
\<close>

theorem finalized_snapshot_shards_immutable:
  assumes "system.reachable state"
    and "snapshot \<in> finalized state"
  shows "\<exists>finalization_data.
           written_repository_data state (finalization_generation state snapshot)
             = Some finalization_data
           \<and> (\<forall>root_generation repository_data.
                finalization_generation state snapshot \<le> root_generation
                \<longrightarrow> written_repository_data state root_generation = Some repository_data
                \<longrightarrow> snapshot \<in> snapshots repository_data
                  \<and> snapshot_shards repository_data snapshot
                    = snapshot_shards finalization_data snapshot
                  \<and> snapshot_references repository_data snapshot
                    = snapshot_references finalization_data snapshot)"
proof -
  note invariant = reachable_system_invariant[OF assms(1)]
  from invariant have history: "finalization_history state"
    and immutable: "finalized_snapshots_immutable state"
    by (simp_all add: system_invariant_def restore_invariant_def)
  then have recorded: "finalizations_recorded state"
    and keeps: "written_data_keeps_finalized state"
    by (simp_all add: finalization_history_def)
  from recorded assms(2) obtain finalization_gen where
    fin: "finalization_generations state snapshot = Some finalization_gen"
    by (auto simp: finalizations_recorded_def)
  then have generation: "finalization_generation state snapshot = finalization_gen"
    by (simp add: finalization_generation_def)
  from immutable fin have
    "\<exists>finalization_data. written_repository_data state finalization_gen = Some finalization_data
                         \<and> (\<forall>root_generation repository_data. finalization_gen \<le> root_generation
                              \<longrightarrow> written_repository_data state root_generation = Some repository_data
                              \<longrightarrow> snapshot_unchanged finalization_data repository_data snapshot)"
    unfolding finalized_snapshots_immutable_def by blast
  then obtain finalization_data where
    written: "written_repository_data state finalization_gen = Some finalization_data"
    and stable: "\<forall>root_generation repository_data. finalization_gen \<le> root_generation
                   \<longrightarrow> written_repository_data state root_generation = Some repository_data
                   \<longrightarrow> snapshot_unchanged finalization_data repository_data snapshot"
    by blast
  have "\<forall>root_generation repository_data.
          finalization_gen \<le> root_generation
          \<longrightarrow> written_repository_data state root_generation = Some repository_data
          \<longrightarrow> snapshot \<in> snapshots repository_data
            \<and> snapshot_shards repository_data snapshot = snapshot_shards finalization_data snapshot
            \<and> snapshot_references repository_data snapshot
              = snapshot_references finalization_data snapshot"
  proof (intro allI impI)
    fix root_generation repository_data
    assume "finalization_gen \<le> root_generation"
      and root: "written_repository_data state root_generation = Some repository_data"
    from stable this(1) root have "snapshot_unchanged finalization_data repository_data snapshot"
      by blast
    moreover from root have "root_generation \<in> written_generations state"
      unfolding written_generations_def by (rule domI)
    from keeps[unfolded written_data_keeps_finalized_def, rule_format, OF fin
        \<open>finalization_gen \<le> root_generation\<close> this] root
    have "snapshot \<in> snapshots repository_data" by (simp add: snapshots_in_def)
    ultimately show "snapshot \<in> snapshots repository_data
                     \<and> snapshot_shards repository_data snapshot
                       = snapshot_shards finalization_data snapshot
                     \<and> snapshot_references repository_data snapshot
                       = snapshot_references finalization_data snapshot"
      by (simp add: snapshot_unchanged_def)
  qed
  with written generation show ?thesis by auto
qed

text \<open>
  The blobs a finalized snapshot names (@{const snapshot_blobs}): its root and index metadata
  blobs, its shard-level @{text "snap-"} blobs and the data blobs those list, in the data its root
  blob was first written with. They are present, and they are of kinds a restore reads.
\<close>

theorem finalized_snapshot_blobs_present:
  assumes "system.reachable state"
    and "snapshot \<in> finalized state"
    and "written_repository_data state (finalization_generation state snapshot)
         = Some finalization_data"
  shows "snapshot_blobs (blob_store state) finalization_data snapshot \<subseteq> present_blobs (blob_store state)"
    and "\<forall>blob_name \<in> snapshot_blobs (blob_store state) finalization_data snapshot.
           restore_read_blob blob_name"
proof -
  note invariant = reachable_system_invariant[OF assms(1)]
  from invariant have base: "base_invariant state" and immutable: "finalized_snapshots_immutable state"
    by (simp_all add: system_invariant_def base_invariant_def)
  from finalized_snapshot_restorable_data(2)[OF base immutable assms(2,3)]
  show "snapshot_blobs (blob_store state) finalization_data snapshot \<subseteq> present_blobs (blob_store state)"
    and "\<forall>blob_name \<in> snapshot_blobs (blob_store state) finalization_data snapshot.
           restore_read_blob blob_name"
    by (simp_all add: snapshot_blobs_present)
qed

text \<open>
  The form of the statement about content is over a run (@{text "system_step\<^sup>*\<^sup>*"}), not over a
  single step. The set of blobs is fixed in the first state: the blobs the snapshot names in the
  data it was finalized with, as the first state's store reads them. Each step of the run keeps
  every blob of the set that is present, because no step replaces or removes a blob a restore reads
  (@{thm blobs_never_overwritten}, and the cleanup removes none of them), so the induction over the
  run carries the step argument. A single step is the case of a run of length one.
\<close>

text \<open>
  Over a run, the content of every blob a finalized snapshot names never changes. The model keeps
  the content of the root @{text "snap-"} and @{text "meta-"} blobs and of the index metadata blobs
  abstract (one constant each), so for them the statement is that no step rewrites them and every
  reference to them stays a reference to a present blob. The content of a shard-level
  @{text "snap-"} blob is its list of data files, and the statement says it is the same list, so
  every data blob it names stays present with its content. Assumption A9 allows a valid capture to
  overwrite a blob whose name is derived from a snapshot id with different bytes of the same
  meaning. The model has no such write, and @{thm blobs_never_overwritten} shows that none of its
  writes finds the blob present, so the theorem is about the references and the abstract content,
  and leaves the bytes to A9. A clone of a snapshot, which is not modelled, creates a second snapshot
  that shares the first one's data blobs. For the first snapshot to stay immutable the clone must
  only read its blobs, write blobs named after the new snapshot, list the shared data files in the
  new snapshot's shard generation blob, and a delete of either snapshot must not remove a data blob
  the other still references.
\<close>

theorem finalized_snapshot_blobs_never_change:
  assumes "system.reachable state"
    and "snapshot \<in> finalized state"
    and "written_repository_data state (finalization_generation state snapshot)
         = Some finalization_data"
    and "system_step\<^sup>*\<^sup>* state state'"
  shows "\<forall>blob_name \<in> snapshot_blobs (blob_store state) finalization_data snapshot.
           blob_store state' blob_name = blob_store state blob_name"
  using assms(4)
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by simp
next
  case (step intermediate final)
  note present = finalized_snapshot_blobs_present[OF assms(1,2,3)]
  from reachable_run[OF assms(1) step.hyps(1)] have reachable: "system.reachable intermediate" .
  from reachable_system_invariant[OF reachable] have protection: "protection_invariant intermediate"
    by (simp add: system_invariant_def)
  from reachable_system_invariant[OF system.reachable_step[OF reachable step.hyps(2)]]
  have no_overwrite: "\<not> blob_overwritten final"
    by (simp add: system_invariant_def integrity_invariant_def no_blob_overwrite_def)
  note keeps = system_step_keeps_read_blobs[OF protection step.hyps(2) no_overwrite]
  show ?case
  proof
    fix blob_name
    assume member: "blob_name \<in> snapshot_blobs (blob_store state) finalization_data snapshot"
    with present have read: "restore_read_blob blob_name" and "blob_store state blob_name \<noteq> None"
      by (auto simp: present_blobs_def)
    with step.IH member have "blob_store intermediate blob_name \<noteq> None" by simp
    with keeps read have "blob_store final blob_name = blob_store intermediate blob_name"
      by (simp add: store_keeps_read_blobs_def)
    with step.IH member show "blob_store final blob_name = blob_store state blob_name" by simp
  qed
qed

end
