theory Restore_Invariants
  imports Integrity_Step
begin

section \<open>Restore invariants\<close>

text \<open>
  The clauses about restores in flight (every blob the next read of a restore names is present,
  and stays present: the cleanup removes only blobs a restore never reads) and the preservation of those clauses by each
  rule. The clauses about finalized snapshots, which are part of the same invariant, are in
  @{text Restore_Finalize_Extends}, @{text Restore_Finalization_History},
  @{text Restore_In_Progress_Snapshots} and @{text Restore_Later_Snapshots}, and their conjunction is assembled in @{text Restore_Step}.
\<close>

subsection \<open>Every step but a restore extends the store\<close>

text \<open>
  A write that creates a blob, or overwrites @{text "index.latest"}, or is a create-if-absent
  write, extends the store: no blob disappears and no blob except @{text "index.latest"} changes
  content.
\<close>

lemma write_blob_store_extends:
  assumes "(response, repository_store') \<in> write_blob
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "fail_if_already_exists \<or> repository_store blob_name = None \<or> blob_name = Index_latest_blob"
  shows "store_extends repository_store repository_store'"
  using assms by (auto simp: write_blob_def write_blob_effect_def store_extends_def)

text \<open>
  When no write ever replaced a blob, every step extends the store. The ghost flag
  @{const blob_overwritten} says that a write found its target present, so a state whose flag is
  clear was reached by writes that created blobs.
\<close>

lemma system_step_store_extends:
  assumes "system_step state state'"
    and "\<not> blob_overwritten state'"
    and "\<not> delete_old_metadata_blob state state'"
  shows "store_extends (blob_store state) (blob_store state')"
  using assms(1) unfolding system_step_def
proof (elim disjE)
  assume "start_snapshot state state'"
  then show ?thesis by (auto simp: start_snapshot_def store_extends_refl)
next
  assume "start_snapshot_shard state state'"
  then show ?thesis by (auto simp: start_snapshot_shard_def store_extends_refl)
next
  assume "read_shard_generation state state'"
  then show ?thesis
    by (auto simp: read_shard_generation_def store_extends_refl dest: read_blob_store)
next
  assume "write_shard_generation_blob state state'"
  then show ?thesis
    using assms(2) unfolding write_shard_generation_blob_def
    by (auto intro: write_blob_store_extends)
next
  assume "write_data_blob state state'"
  then show ?thesis
    using assms(2) unfolding write_data_blob_def by (auto intro: write_blob_store_extends)
next
  assume "write_shard_snapshot_blob state state'"
  then show ?thesis
    using assms(2) unfolding write_shard_snapshot_blob_def
    by (auto intro: write_blob_store_extends)
next
  assume "report_shard_generation state state'"
  then show ?thesis by (auto simp: report_shard_generation_def store_extends_refl)
next
  assume "start_finalize_snapshot state state'"
  then show ?thesis by (auto simp: start_finalize_snapshot_def store_extends_refl)
next
  assume "get_repository_data state state'"
  then show ?thesis
    by (auto simp: get_repository_data_def store_extends_refl dest: read_blob_store split: if_splits)
next
  assume "write_metadata_blob state state'"
  then show ?thesis
    using assms(2) unfolding write_metadata_blob_def by (auto intro: write_blob_store_extends)
next
  assume "start_write_index_gen state state'"
  then show ?thesis by (auto simp: start_write_index_gen_def store_extends_refl)
next
  assume "set_pending_generation state state'"
  then show ?thesis by (auto simp: set_pending_generation_def store_extends_refl)
next
  assume "ensure_safe_generation_exists state state'"
  then show ?thesis
    by (auto simp: ensure_safe_generation_exists_def store_extends_refl dest: blob_exists_store
        split: if_splits)
next
  assume "mark_repo_corrupted state state'"
  then show ?thesis by (auto simp: mark_repo_corrupted_def store_extends_refl)
next
  assume "write_index_blob state state'"
  then show ?thesis
    unfolding write_index_blob_def by (auto intro: write_blob_store_extends)
next
  assume "write_index_latest state state'"
  then show ?thesis
    unfolding write_index_latest_def by (auto intro: write_blob_store_extends)
next
  assume "set_safe_generation state state'"
  then show ?thesis by (auto simp: set_safe_generation_def store_extends_refl)
next
  assume "delete_old_metadata_blob state state'"
  with assms(3) show ?thesis by simp
next
  assume "restore_step state state'"
  then show ?thesis by (simp add: restore_step_fields store_extends_refl)
qed

text \<open>
  The cleanup's delete removes a blob of a kind a restore never reads, so every step keeps the
  blobs a restore reads, the cleanup's delete as well as every write. This replaces the growth of
  the store as the fact the restore proofs rest on.
\<close>

lemma delete_old_metadata_blob_keeps_read_blobs:
  assumes "protection_invariant state"
    and "delete_old_metadata_blob state state'"
  shows "store_keeps_read_blobs (blob_store state) (blob_store state')"
proof -
  from assms(2) obtain outstanding blob_name response repository_store' where
    cleanup: "Delete_old_metadata_blobs outstanding \<in> cleanup_in_flight state"
    and member: "blob_name \<in> outstanding"
    and deleted: "(response, repository_store')
                  \<in> delete_blobs_ignoring_if_not_exists {blob_name} (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store        := repository_store',
      cleanup_in_flight := add_cleanup
                             (outstanding - {blob_name})
                             (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})
    \<rparr>"
    unfolding delete_old_metadata_blob_def by blast
  from assms(1) cleanup member have "cleanup_blob blob_name"
    by (auto simp: protection_invariant_def cleanup_blobs_removable_def)
  with delete_blobs_single[OF deleted] state' show ?thesis
    using restore_read_blob_not_cleanup_blob
    by (auto simp: store_keeps_read_blobs_def)
qed

lemma system_step_keeps_read_blobs:
  assumes "protection_invariant state"
    and "system_step state state'"
    and "\<not> blob_overwritten state'"
  shows "store_keeps_read_blobs (blob_store state) (blob_store state')"
proof (cases "delete_old_metadata_blob state state'")
  case True
  then show ?thesis by (rule delete_old_metadata_blob_keeps_read_blobs[OF assms(1)])
next
  case False
  from store_extends_keeps_read_blobs[OF system_step_store_extends[OF assms(2,3) False]]
  show ?thesis .
qed

subsection \<open>Clauses\<close>

text \<open>
  The snapshot and the @{type repository_data} a master's restore record resolved the snapshot
  in.
\<close>

primrec restore_snapshot_target :: "restore_snapshot \<Rightarrow> snapshot_id \<times> repository_data"
  where "restore_snapshot_target (Get_snapshot_info snapshot repository_data include_global indices) =
    (snapshot, repository_data)"
  | "restore_snapshot_target (Get_global_metadata snapshot repository_data indices) =
    (snapshot, repository_data)"
  | "restore_snapshot_target (Get_index_metadata snapshot repository_data indices outstanding) =
    (snapshot, repository_data)"

text \<open>
  The blobs the next step of a master's restore record may read. A restore that is at the end of
  its reads has none.
\<close>

primrec restore_snapshot_next_reads :: "restore_snapshot \<Rightarrow> blob_name set"
  where "restore_snapshot_next_reads (Get_snapshot_info
                                          snapshot
                                          repository_data
                                          include_global
                                          indices)
         =
    {Snapshot_info_blob snapshot}"
  | "restore_snapshot_next_reads (Get_global_metadata snapshot repository_data indices) =
    {Global_metadata_blob snapshot}"
  | "restore_snapshot_next_reads (Get_index_metadata snapshot repository_data indices outstanding) =
    {Index_metadata_blob index uuid
     | index uuid. index \<in> outstanding
       \<and> index_meta_data_generations repository_data snapshot index = Some uuid}"

text \<open>The blobs the next step of a data node's restore record may read.\<close>

primrec restore_shard_next_reads :: "restore_shard \<Rightarrow> blob_name set"
  where "restore_shard_next_reads (Load_shard_snapshot snapshot index shard) =
    {Shard_snapshot_blob index shard snapshot}"
  | "restore_shard_next_reads (Restore_files snapshot index shard outstanding) =
    Data_blob index shard ` outstanding"

text \<open>
  Every master's restore record resolved a snapshot that is @{const restorable_data} in the
  repository data it holds. The restore only reads, and the cleanup deletes only blobs of kinds a restore never
  reads, so the blobs it will read stay present.
\<close>

definition restore_snapshot_integrity :: "system_state \<Rightarrow> bool"
  where "restore_snapshot_integrity state =
    (\<forall>restore_record \<in> restore_snapshots_in_flight state.
       restorable_data
           (blob_store state)
           (snd (restore_snapshot_target restore_record))
           (fst (restore_snapshot_target restore_record)))"

text \<open>
  A data node's restore record at each position. Before the shard-level @{text "snap-"} blob is
  read, the blob is present with its data blobs. After it is read, the blob lists the files the
  record still has to read, and the data blobs it lists are present.
\<close>

primrec restore_shard_integrity_at :: "system_state \<Rightarrow> restore_shard \<Rightarrow> bool"
  where "restore_shard_integrity_at state (Load_shard_snapshot snapshot index shard)
         = shard_snapshot_blob_ok (blob_store state) index shard snapshot"
  | "restore_shard_integrity_at state (Restore_files snapshot index shard outstanding) =
    (\<exists>files. blob_store state (Shard_snapshot_blob index shard snapshot)
                = Some (Shard_snapshot_content files)
             \<and> stored_data_blobs index shard files \<subseteq> present_blobs (blob_store state)
             \<and> (\<forall>uuid \<in> outstanding. Stored_file uuid \<in> files))"

definition restore_shard_integrity :: "system_state \<Rightarrow> bool"
  where "restore_shard_integrity state =
    (\<forall>restore_record \<in> restore_shards_in_flight state. restore_shard_integrity_at state restore_record)"

subsection \<open>The history of the root blobs\<close>

text \<open>
  Every finalized snapshot has a finalization generation, which lies above the empty generation and
  is not above the safe generation: the safe generation moved to it when the finalize completed.
\<close>

definition finalizations_recorded :: "system_state \<Rightarrow> bool"
  where "finalizations_recorded state =
    ((\<forall>snapshot \<in> finalized state. finalization_generations state snapshot \<noteq> None)
     \<and> (\<forall>snapshot finalization_gen. finalization_generations state snapshot = Some finalization_gen
          \<longrightarrow> empty_repo_gen < finalization_gen
            \<and> finalization_gen \<le> generation (repository_metadata state)))"

text \<open>Every root blob in the store holds the data that the ghost history recorded for its generation.\<close>

definition index_blobs_recorded :: "system_state \<Rightarrow> bool"
  where "index_blobs_recorded state =
    (\<forall>blob_generation repository_data.
       blob_store state (Index_generation_blob blob_generation)
         = Some (Repository_data_blob repository_data)
       \<longrightarrow> written_repository_data state blob_generation = Some repository_data)"

text \<open>No generation above the pending one has been written.\<close>

definition written_not_above_pending :: "system_state \<Rightarrow> bool"
  where "written_not_above_pending state =
    (\<forall>blob_generation. blob_generation \<in> written_generations state
       \<longrightarrow> blob_generation \<le> pending_generation (repository_metadata state))"

text \<open>
  A finalized snapshot is in the data written at every generation from its finalization generation
  on, the written but uncommitted pending generation included. This is the clause behind
  @{text no_lost_updates}. With the blob of the safe generation recorded it also says that a
  finalized snapshot is in the data of the safe generation.
\<close>

definition written_data_keeps_finalized :: "system_state \<Rightarrow> bool"
  where "written_data_keeps_finalized state =
    (\<forall>snapshot finalization_gen written_generation.
       finalization_generations state snapshot = Some finalization_gen
       \<longrightarrow> finalization_gen \<le> written_generation
       \<longrightarrow> written_generation \<in> written_generations state
       \<longrightarrow> snapshot \<in> snapshots_in state written_generation)"

text \<open>
  The four clauses about the history of the root blobs. Together they say that a finalized snapshot
  is in every generation written from its finalization generation on, and that the safe generation
  is one of those.
\<close>

definition finalization_history :: "system_state \<Rightarrow> bool"
  where "finalization_history state =
    (finalizations_recorded state
     \<and> index_blobs_recorded state
     \<and> written_not_above_pending state
     \<and> written_data_keeps_finalized state)"

text \<open>
  The @{type repository_data} that the root-blob protocol is writing for a finalize holds the
  finalizing snapshot and keeps every snapshot that the data at the expected generation holds,
  with its shards and references, and a generation it has claimed is not the empty one. Then the
  root blob it writes, once the safe generation moves to it, loses no snapshot and changes none.
\<close>

definition protocol_extends_data ::
  "system_state \<Rightarrow> snapshot_id \<Rightarrow> write_index_gen \<Rightarrow> bool"
  where "protocol_extends_data state snapshot position =
    ((\<forall>repository_data. operation_repository_data position = Some repository_data
        \<longrightarrow> snapshot \<in> snapshots repository_data
          \<and> (\<exists>existing. repository_data_at (blob_store state) (expected_generation position)
                         = Some existing
                        \<and> keeps_snapshots existing repository_data))
     \<and> (\<forall>new. claimed_generation position = Some new \<longrightarrow> empty_repo_gen < new))"

primrec finalize_data_extends :: "system_state \<Rightarrow> finalize_snapshot \<Rightarrow> bool"
  where "finalize_data_extends state (Get_repository_data snapshot generations expected) = True"
  | "finalize_data_extends state (Write_metadata_blobs
                                      snapshot
                                      generations
                                      expected
                                      existing
                                      metas
                                      outstanding)
     =
      True"
  | "finalize_data_extends state (Write_index_gen snapshot protocol)
     = protocol_extends_data state snapshot protocol"

definition finalize_extends_repository :: "system_state \<Rightarrow> bool"
  where "finalize_extends_repository state =
    (\<forall>operation. in_flight state = Some operation \<longrightarrow> finalize_data_extends state operation)"

text \<open>
  A snapshot in progress is not in the repository data of the safe generation: its id is new, and
  the only rule that adds it to the data is the end of its own finalize, which also ends its
  progress. Adding the snapshot to the data therefore leaves every earlier snapshot as it was.
\<close>

definition in_progress_not_in_repository :: "system_state \<Rightarrow> bool"
  where "in_progress_not_in_repository state =
    (\<forall>snapshot repository_data.
       snapshots_in_progress state snapshot \<noteq> None
       \<longrightarrow> repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data
       \<longrightarrow> snapshot \<notin> snapshots repository_data)"

definition restore_invariant :: "system_state \<Rightarrow> bool"
  where "restore_invariant state =
    (restore_snapshot_integrity state
     \<and> restore_shard_integrity state
     \<and> finalize_extends_repository state
     \<and> in_progress_not_in_repository state
     \<and> finalization_history state)"

lemma restore_invariant_initial: "initial_state state \<Longrightarrow> restore_invariant state"
  by (simp add: initial_state_def restore_invariant_def restore_snapshot_integrity_def
      restore_shard_integrity_def finalize_extends_repository_def
      in_progress_not_in_repository_def finalization_history_def finalizations_recorded_def
      index_blobs_recorded_def written_not_above_pending_def written_data_keeps_finalized_def
      written_generations_def)

subsection \<open>Preservation by each rule\<close>

text \<open>The rules other than the restore rules leave the restore records alone.\<close>

lemma system_step_restore_records:
  assumes "system_step state state'"
    and "\<not> restore_step state state'"
  shows "restore_snapshots_in_flight state' = restore_snapshots_in_flight state"
    and "restore_shards_in_flight state' = restore_shards_in_flight state"
  using assms unfolding system_step_def
  by (auto simp: start_snapshot_def start_snapshot_shard_def read_shard_generation_def
      write_shard_generation_blob_def write_data_blob_def write_shard_snapshot_blob_def
      report_shard_generation_def start_finalize_snapshot_def get_repository_data_def
      write_metadata_blob_def start_write_index_gen_def set_pending_generation_def
      ensure_safe_generation_exists_def mark_repo_corrupted_def write_index_blob_def
      write_index_latest_def set_safe_generation_def delete_old_metadata_blob_def
      split: if_splits)

text \<open>
  The clauses about the restore records are preserved by a step that leaves the records alone and
  extends the store, because everything they state is monotone in the store.
\<close>

text \<open>A data node's restore_record is judged by the blob store alone.\<close>

lemma restore_shard_integrity_at_cong:
  "blob_store state' = blob_store state
    \<Longrightarrow> restore_shard_integrity_at state' restore_record = restore_shard_integrity_at state restore_record"
  by (cases "restore_record") simp_all

lemma restore_shard_integrity_at_keeps_read_blobs:
  assumes "store_keeps_read_blobs (blob_store state) (blob_store state')"
    and "restore_shard_integrity_at state restore_record"
  shows "restore_shard_integrity_at state' restore_record"
proof (cases "restore_record")
  case (Load_shard_snapshot snapshot index shard)
  with assms show ?thesis
    using shard_snapshot_blob_ok_keeps_read_blobs by auto
next
  case (Restore_files snapshot index shard outstanding)
  with assms obtain files where
    content: "blob_store state (Shard_snapshot_blob index shard snapshot)
              = Some (Shard_snapshot_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs (blob_store state)"
    and listed: "\<forall>uuid \<in> outstanding. Stored_file uuid \<in> files"
    by auto
  from assms(1) content have "blob_store state' (Shard_snapshot_blob index shard snapshot)
                               = Some (Shard_snapshot_content files)"
    by (simp add: store_keeps_read_blobs_def)
  moreover have "stored_data_blobs index shard files \<subseteq> present_blobs (blob_store state')"
    using present store_keeps_read_blobs_present[OF assms(1)] by (auto simp: stored_data_blobs_def)
  ultimately show ?thesis using Restore_files listed by auto
qed

lemma restore_records_integrity_keeps_read_blobs:
  assumes "restore_snapshot_integrity state"
    and "restore_shard_integrity state"
    and "store_keeps_read_blobs (blob_store state) (blob_store state')"
    and "restore_snapshots_in_flight state' = restore_snapshots_in_flight state"
    and "restore_shards_in_flight state' = restore_shards_in_flight state"
  shows "restore_snapshot_integrity state' \<and> restore_shard_integrity state'"
  using assms restorable_data_keeps_read_blobs restore_shard_integrity_at_keeps_read_blobs
  unfolding restore_snapshot_integrity_def restore_shard_integrity_def by metis

text \<open>
  The two clauses after a restore step that leaves the store alone: the new records are among the
  old ones and a few new ones that satisfy the clause.
\<close>

lemma restore_snapshot_integrity_subset:
  assumes "restore_snapshot_integrity state"
    and "blob_store state' = blob_store state"
    and "restore_snapshots_in_flight state' \<subseteq> restore_snapshots_in_flight state \<union> new_records"
    and "\<forall>new \<in> new_records.
           restorable_data
               (blob_store state)
               (snd (restore_snapshot_target new))
               (fst (restore_snapshot_target new))"
  shows "restore_snapshot_integrity state'"
  unfolding restore_snapshot_integrity_def
proof (intro ballI)
  fix restore_record
  assume "restore_record \<in> restore_snapshots_in_flight state'"
  with assms(3) have "restore_record \<in> restore_snapshots_in_flight state \<union> new_records" by blast
  then show "restorable_data
                 (blob_store state')
                 (snd (restore_snapshot_target restore_record))
                 (fst (restore_snapshot_target restore_record))"
    using assms(1,2,4) by (auto simp: restore_snapshot_integrity_def)
qed

lemma restore_shard_integrity_subset:
  assumes "restore_shard_integrity state"
    and "blob_store state' = blob_store state"
    and "restore_shards_in_flight state' \<subseteq> restore_shards_in_flight state \<union> new_records"
    and "\<forall>new \<in> new_records. restore_shard_integrity_at state new"
  shows "restore_shard_integrity state'"
  unfolding restore_shard_integrity_def
proof (intro ballI)
  fix restore_record
  assume "restore_record \<in> restore_shards_in_flight state'"
  with assms(3) have "restore_record \<in> restore_shards_in_flight state \<union> new_records" by blast
  then have "restore_shard_integrity_at state restore_record"
    using assms(1,4) by (auto simp: restore_shard_integrity_def)
  then show "restore_shard_integrity_at state' restore_record"
    by (simp add: restore_shard_integrity_at_cong[OF assms(2)])
qed

text \<open>
  A restore that starts resolves a snapshot in the data of the intact safe generation. The
  snapshot is restorable there, because the generation is intact and every blob has the kind of
  content its name says.
\<close>

lemma start_restore_preserves_restore_records_integrity:
  assumes "integrity_invariant state"
    and "restore_snapshot_integrity state"
    and "restore_shard_integrity state"
    and "start_restore state state'"
  shows "restore_snapshot_integrity state' \<and> restore_shard_integrity state'"
proof -
  from assms(4) obtain snapshot repository_data include_global_state indices where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data"
    and member: "snapshot \<in> snapshots repository_data"
    and state': "state' = state\<lparr>
       restore_snapshots_in_flight :=
         insert (Get_snapshot_info snapshot repository_data include_global_state indices)
                (restore_snapshots_in_flight state)
     \<rparr>"
    by (auto simp: start_restore_def)
  from assms(1) have "intact (blob_store state) (generation (repository_metadata state))"
    and typed: "\<forall>blob_name content. blob_store state blob_name = Some content
                  \<longrightarrow> content_fits blob_name content"
    by (auto simp: integrity_invariant_def safe_generation_intact_def blobs_typed_def)
  from intact_restorable[OF this(1) read member typed] read
  have restorable: "restorable_data (blob_store state) repository_data snapshot"
    by (auto simp: restorable_def)
  have store: "blob_store state' = blob_store state" using state' by simp
  show ?thesis
  proof (intro conjI)
    show "restore_snapshot_integrity state'"
      using restore_snapshot_integrity_subset[OF assms(2) store, of
          "{Get_snapshot_info snapshot repository_data include_global_state indices}"]
        state' restorable
      by simp
    show "restore_shard_integrity state'"
      using restore_shard_integrity_subset[OF assms(3) store, of "{}"] state' by simp
  qed
qed

lemma read_snapshot_info_preserves_restore_records_integrity:
  assumes "restore_snapshot_integrity state"
    and "restore_shard_integrity state"
    and "read_snapshot_info state state'"
  shows "restore_snapshot_integrity state' \<and> restore_shard_integrity state'"
proof -
  from assms(3) obtain snapshot repository_data include_global_state indices where
    old: "Get_snapshot_info snapshot repository_data include_global_state indices
            \<in> restore_snapshots_in_flight state"
    and state': "state' = state\<lparr>
       restore_snapshots_in_flight :=
         insert
           (if include_global_state
            then Get_global_metadata snapshot repository_data indices
            else Get_index_metadata snapshot repository_data indices indices)
           (restore_snapshots_in_flight state
            - {Get_snapshot_info snapshot repository_data include_global_state indices})
     \<rparr>"
    by (auto simp: read_snapshot_info_def dest: read_blob_store)
  from assms(1) old have restorable: "restorable_data (blob_store state) repository_data snapshot"
    by (auto simp: restore_snapshot_integrity_def)
  have store: "blob_store state' = blob_store state" using state' by simp
  show ?thesis
  proof (intro conjI)
    show "restore_snapshot_integrity state'"
      using restore_snapshot_integrity_subset[OF assms(1) store, of
          "{Get_global_metadata snapshot repository_data indices,
            Get_index_metadata snapshot repository_data indices indices}"]
        state' restorable
      by (auto split: if_splits)
    show "restore_shard_integrity state'"
      using restore_shard_integrity_subset[OF assms(2) store, of "{}"] state' by simp
  qed
qed

lemma read_global_metadata_preserves_restore_records_integrity:
  assumes "restore_snapshot_integrity state"
    and "restore_shard_integrity state"
    and "read_global_metadata state state'"
  shows "restore_snapshot_integrity state' \<and> restore_shard_integrity state'"
proof -
  from assms(3) obtain snapshot repository_data indices where
    old: "Get_global_metadata snapshot repository_data indices \<in> restore_snapshots_in_flight state"
    and state': "state' = state\<lparr>
       restore_snapshots_in_flight :=
         insert
           (Get_index_metadata snapshot repository_data indices indices)
           (restore_snapshots_in_flight state - {Get_global_metadata
                                                     snapshot
                                                     repository_data
                                                     indices})
     \<rparr>"
    by (auto simp: read_global_metadata_def dest: read_blob_store)
  from assms(1) old have restorable: "restorable_data (blob_store state) repository_data snapshot"
    by (auto simp: restore_snapshot_integrity_def)
  have store: "blob_store state' = blob_store state" using state' by simp
  show ?thesis
  proof (intro conjI)
    show "restore_snapshot_integrity state'"
      using restore_snapshot_integrity_subset[OF assms(1) store, of
          "{Get_index_metadata snapshot repository_data indices indices}"]
        state' restorable
      by auto
    show "restore_shard_integrity state'"
      using restore_shard_integrity_subset[OF assms(2) store, of "{}"] state' by simp
  qed
qed

lemma read_index_metadata_preserves_restore_records_integrity:
  assumes "restore_snapshot_integrity state"
    and "restore_shard_integrity state"
    and "read_index_metadata state state'"
  shows "restore_snapshot_integrity state' \<and> restore_shard_integrity state'"
proof -
  from assms(3) obtain snapshot repository_data indices outstanding index where
    old: "Get_index_metadata snapshot repository_data indices outstanding
            \<in> restore_snapshots_in_flight state"
    and state': "state' = state\<lparr>
       restore_snapshots_in_flight :=
         insert
           (Get_index_metadata snapshot repository_data indices (outstanding - {index}))
           (restore_snapshots_in_flight state
            - {Get_index_metadata snapshot repository_data indices outstanding})
     \<rparr>"
    by (auto simp: read_index_metadata_def dest: read_blob_store)
  from assms(1) old have restorable: "restorable_data (blob_store state) repository_data snapshot"
    by (auto simp: restore_snapshot_integrity_def)
  have store: "blob_store state' = blob_store state" using state' by simp
  show ?thesis
  proof (intro conjI)
    show "restore_snapshot_integrity state'"
      using restore_snapshot_integrity_subset[OF assms(1) store, of
          "{Get_index_metadata snapshot repository_data indices (outstanding - {index})}"]
        state' restorable
      by auto
    show "restore_shard_integrity state'"
      using restore_shard_integrity_subset[OF assms(2) store, of "{}"] state' by simp
  qed
qed

text \<open>
  The data nodes' records for the shards of the requested indices start with their shard-level
  blob present, because the master's restore_record was restorable.
\<close>

lemma start_restore_shards_preserves_restore_records_integrity:
  assumes "restore_snapshot_integrity state"
    and "restore_shard_integrity state"
    and "start_restore_shards state state'"
  shows "restore_snapshot_integrity state' \<and> restore_shard_integrity state'"
proof -
  from assms(3) obtain snapshot repository_data indices where
    old: "Get_index_metadata snapshot repository_data indices {} \<in> restore_snapshots_in_flight state"
    and state': "state' = state\<lparr>
      restore_snapshots_in_flight := restore_snapshots_in_flight state - {Get_index_metadata
                                                                              snapshot
                                                                              repository_data
                                                                              indices
                                                                              {}},
      restore_shards_in_flight    := restore_shards_in_flight state
                                     \<union> {Load_shard_snapshot snapshot index shard
                                        | index shard.
                                          (index, shard) \<in> snapshot_shards repository_data snapshot
                                          \<and> index \<in> indices}
    \<rparr>"
    by (auto simp: start_restore_shards_def)
  from assms(1) old have restorable: "restorable_data (blob_store state) repository_data snapshot"
    by (auto simp: restore_snapshot_integrity_def)
  have store: "blob_store state' = blob_store state" using state' by simp
  show ?thesis
  proof (intro conjI)
    show "restore_snapshot_integrity state'"
      using restore_snapshot_integrity_subset[OF assms(1) store, of "{}"] state' by simp
    have new_ok: "\<forall>new \<in> {Load_shard_snapshot snapshot index shard
                          | index shard. (index, shard) \<in> snapshot_shards repository_data snapshot}.
                    restore_shard_integrity_at state new"
      using restorable by (auto simp: restorable_data_def)
    have within: "restore_shards_in_flight state'
                  \<subseteq> restore_shards_in_flight state
                    \<union> {Load_shard_snapshot snapshot index shard
                       | index shard. (index, shard) \<in> snapshot_shards repository_data snapshot}"
      using state' by auto
    show "restore_shard_integrity state'"
      by (rule restore_shard_integrity_subset[OF assms(2) store within new_ok])
  qed
qed

lemma read_shard_snapshot_preserves_restore_records_integrity:
  assumes "restore_snapshot_integrity state"
    and "restore_shard_integrity state"
    and "read_shard_snapshot state state'"
  shows "restore_snapshot_integrity state' \<and> restore_shard_integrity state'"
proof -
  from assms(3) obtain snapshot index shard files read_store where
    old: "Load_shard_snapshot snapshot index shard \<in> restore_shards_in_flight state"
    and response: "(Blob_content (Shard_snapshot_content files), read_store)
                   \<in> read_blob (Shard_snapshot_blob index shard snapshot) (blob_store state)"
    and state': "state' = state\<lparr>
       restore_shards_in_flight :=
         insert
           (Restore_files snapshot index shard {uuid. Stored_file uuid \<in> files})
           (restore_shards_in_flight state - {Load_shard_snapshot snapshot index shard})
     \<rparr>"
    by (auto simp: read_shard_snapshot_def)
  have read: "blob_store state (Shard_snapshot_blob index shard snapshot)
              = Some (Shard_snapshot_content files)"
    using read_blob_response(1)[OF response, of "Shard_snapshot_content files"] by simp
  from assms(2) old
  have "shard_snapshot_blob_ok (blob_store state) index shard snapshot"
    by (auto simp: restore_shard_integrity_def)
  with read have present: "stored_data_blobs index shard files \<subseteq> present_blobs (blob_store state)"
    by (auto simp: shard_snapshot_blob_ok_def)
  have store: "blob_store state' = blob_store state" using state' by simp
  show ?thesis
  proof (intro conjI)
    show "restore_snapshot_integrity state'"
      using restore_snapshot_integrity_subset[OF assms(1) store, of "{}"] state' by simp
    show "restore_shard_integrity state'"
      using restore_shard_integrity_subset[OF assms(2) store, of
          "{Restore_files snapshot index shard {uuid. Stored_file uuid \<in> files}}"]
        state' read present
      by auto
  qed
qed

lemma read_data_blob_preserves_restore_records_integrity:
  assumes "restore_snapshot_integrity state"
    and "restore_shard_integrity state"
    and "read_data_blob state state'"
  shows "restore_snapshot_integrity state' \<and> restore_shard_integrity state'"
proof -
  from assms(3) obtain snapshot index shard outstanding uuid where
    old: "Restore_files snapshot index shard outstanding \<in> restore_shards_in_flight state"
    and state': "state' = state\<lparr>
       restore_shards_in_flight :=
         insert
           (Restore_files snapshot index shard (outstanding - {uuid}))
           (restore_shards_in_flight state - {Restore_files snapshot index shard outstanding})
     \<rparr>"
    by (auto simp: read_data_blob_def dest: read_blob_store)
  from assms(2) old
  have "restore_shard_integrity_at state (Restore_files snapshot index shard outstanding)"
    by (auto simp: restore_shard_integrity_def)
  then have next_ok:
    "restore_shard_integrity_at state (Restore_files snapshot index shard (outstanding - {uuid}))"
    by auto
  have store: "blob_store state' = blob_store state" using state' by simp
  show ?thesis
  proof (intro conjI)
    show "restore_snapshot_integrity state'"
      using restore_snapshot_integrity_subset[OF assms(1) store, of "{}"] state' by simp
    show "restore_shard_integrity state'"
      using restore_shard_integrity_subset[OF assms(2) store, of
          "{Restore_files snapshot index shard (outstanding - {uuid})}"]
        state' next_ok
      by auto
  qed
qed

lemma system_step_preserves_restore_records_integrity:
  assumes "protection_invariant state"
    and "integrity_invariant state"
    and "restore_snapshot_integrity state"
    and "restore_shard_integrity state"
    and "system_step state state'"
    and "\<not> blob_overwritten state'"
  shows "restore_snapshot_integrity state' \<and> restore_shard_integrity state'"
proof (cases "restore_step state state'")
  case True
  then show ?thesis
    using assms(2-6) start_restore_preserves_restore_records_integrity
      read_snapshot_info_preserves_restore_records_integrity
      read_global_metadata_preserves_restore_records_integrity
      read_index_metadata_preserves_restore_records_integrity
      start_restore_shards_preserves_restore_records_integrity
      read_shard_snapshot_preserves_restore_records_integrity
      read_data_blob_preserves_restore_records_integrity
    unfolding restore_step_def by metis
next
  case False
  from system_step_keeps_read_blobs[OF assms(1,5,6)] system_step_restore_records[OF assms(5) False]
    restore_records_integrity_keeps_read_blobs[OF assms(3,4)]
  show ?thesis by blast
qed

end
