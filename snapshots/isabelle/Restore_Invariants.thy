theory Restore_Invariants
  imports Integrity_Invariants
begin

section \<open>Restore invariants\<close>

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
  assume "restore_step state state'"
  then show ?thesis by (simp add: restore_step_fields store_extends_refl)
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
  repository data it holds. The restore only reads, and nothing is deleted, so the blobs it will
  read stay present.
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

text \<open>
  A finalized snapshot is in the repository data of the safe generation. This is what makes a
  created snapshot restorable: with the safe generation intact, every snapshot in its data is.
\<close>

definition finalized_in_repository :: "system_state \<Rightarrow> bool"
  where "finalized_in_repository state =
    (\<forall>snapshot \<in> finalized state.
       \<exists>repository_data.
         repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data
         \<and> snapshot \<in> snapshots repository_data)"

text \<open>
  The @{type repository_data} that the root-blob protocol is writing for a finalize holds the
  finalizing snapshot and every snapshot that the data at the expected generation holds, and a
  generation it has claimed is not the empty one. Then the root blob it writes, once the safe
  generation moves to it, loses no snapshot.
\<close>

definition protocol_extends_data ::
  "system_state \<Rightarrow> snapshot_id \<Rightarrow> write_index_gen \<Rightarrow> bool"
  where "protocol_extends_data state snapshot position =
    ((\<forall>repository_data. operation_repository_data position = Some repository_data
        \<longrightarrow> snapshot \<in> snapshots repository_data
          \<and> (\<exists>existing. repository_data_at (blob_store state) (expected_generation position)
                         = Some existing
                        \<and> snapshots existing \<subseteq> snapshots repository_data))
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

definition restore_invariant :: "system_state \<Rightarrow> bool"
  where "restore_invariant state =
    (restore_snapshot_integrity state
     \<and> restore_shard_integrity state
     \<and> finalized_in_repository state
     \<and> finalize_extends_repository state)"

lemma restore_invariant_initial: "initial_state state \<Longrightarrow> restore_invariant state"
  by (simp add: initial_state_def restore_invariant_def restore_snapshot_integrity_def
      restore_shard_integrity_def finalized_in_repository_def finalize_extends_repository_def)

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
      write_index_latest_def set_safe_generation_def split: if_splits)

text \<open>
  The clauses about the restore records are preserved by a step that leaves the records alone and
  extends the store, because everything they state is monotone in the store.
\<close>

text \<open>A data node's restore_record is judged by the blob store alone.\<close>

lemma restore_shard_integrity_at_cong:
  "blob_store state' = blob_store state
    \<Longrightarrow> restore_shard_integrity_at state' restore_record = restore_shard_integrity_at state restore_record"
  by (cases "restore_record") simp_all

lemma restore_shard_integrity_at_extends:
  assumes "store_extends (blob_store state) (blob_store state')"
    and "restore_shard_integrity_at state restore_record"
  shows "restore_shard_integrity_at state' restore_record"
proof (cases "restore_record")
  case (Load_shard_snapshot snapshot index shard)
  with assms show ?thesis
    using shard_snapshot_blob_ok_extends by auto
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
    by (simp add: store_extends_def)
  moreover from present store_extends_present[OF assms(1)]
  have "stored_data_blobs index shard files \<subseteq> present_blobs (blob_store state')" by blast
  ultimately show ?thesis using Restore_files listed by auto
qed

lemma restore_records_integrity_extends:
  assumes "restore_snapshot_integrity state"
    and "restore_shard_integrity state"
    and "store_extends (blob_store state) (blob_store state')"
    and "restore_snapshots_in_flight state' = restore_snapshots_in_flight state"
    and "restore_shards_in_flight state' = restore_shards_in_flight state"
  shows "restore_snapshot_integrity state' \<and> restore_shard_integrity state'"
  using assms restorable_data_extends restore_shard_integrity_at_extends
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
  assumes "integrity_invariant state"
    and "restore_snapshot_integrity state"
    and "restore_shard_integrity state"
    and "system_step state state'"
    and "\<not> blob_overwritten state'"
  shows "restore_snapshot_integrity state' \<and> restore_shard_integrity state'"
proof (cases "restore_step state state'")
  case True
  then show ?thesis
    using assms start_restore_preserves_restore_records_integrity
      read_snapshot_info_preserves_restore_records_integrity
      read_global_metadata_preserves_restore_records_integrity
      read_index_metadata_preserves_restore_records_integrity
      start_restore_shards_preserves_restore_records_integrity
      read_shard_snapshot_preserves_restore_records_integrity
      read_data_blob_preserves_restore_records_integrity
    unfolding restore_step_def by metis
next
  case False
  from system_step_store_extends[OF assms(4,5)] system_step_restore_records[OF assms(4) False]
    restore_records_integrity_extends[OF assms(2,3)]
  show ?thesis by blast
qed

subsection \<open>The finalize in flight never loses a snapshot\<close>

text \<open>The data a protocol position writes stays above the data it was built on, whatever is added to the store.\<close>

lemma protocol_extends_data_move:
  assumes "protocol_extends_data state snapshot position"
    and "store_extends (blob_store state) (blob_store state')"
    and "operation_repository_data position' = operation_repository_data position"
    and "expected_generation position' = expected_generation position"
    and "claimed_generation position' = claimed_generation position"
  shows "protocol_extends_data state' snapshot position'"
proof -
  have "\<And>repository_data. operation_repository_data position = Some repository_data
          \<Longrightarrow> snapshot \<in> snapshots repository_data
            \<and> (\<exists>existing. repository_data_at (blob_store state') (expected_generation position)
                           = Some existing
                          \<and> snapshots existing \<subseteq> snapshots repository_data)"
  proof -
    fix repository_data
    assume "operation_repository_data position = Some repository_data"
    with assms(1) obtain existing where
      "snapshot \<in> snapshots repository_data"
      "repository_data_at (blob_store state) (expected_generation position) = Some existing"
      "snapshots existing \<subseteq> snapshots repository_data"
      by (auto simp: protocol_extends_data_def)
    with repository_data_at_extends[OF assms(2)] show
      "snapshot \<in> snapshots repository_data
       \<and> (\<exists>existing. repository_data_at (blob_store state') (expected_generation position)
                      = Some existing
                     \<and> snapshots existing \<subseteq> snapshots repository_data)"
      by blast
  qed
  moreover from assms(1,5) have "\<forall>new. claimed_generation position' = Some new \<longrightarrow> empty_repo_gen < new"
    by (simp add: protocol_extends_data_def)
  ultimately show ?thesis
    using assms(3,4) by (simp add: protocol_extends_data_def)
qed

lemma finalize_data_extends_extends:
  assumes "finalize_data_extends state operation"
    and "store_extends (blob_store state) (blob_store state')"
  shows "finalize_data_extends state' operation"
proof (cases operation)
  case (Write_index_gen snapshot protocol)
  with assms show ?thesis
    using protocol_extends_data_move[OF _ assms(2)] by simp
qed simp_all

text \<open>
  A step that leaves the master's record alone and extends the store preserves the clause. Every
  rule of a data node and every restore rule is such a step.
\<close>

lemma finalize_extends_repository_extends:
  assumes "finalize_extends_repository state"
    and "store_extends (blob_store state) (blob_store state')"
    and "in_flight state' = in_flight state"
  shows "finalize_extends_repository state'"
  using assms finalize_data_extends_extends
  unfolding finalize_extends_repository_def by metis

lemma start_finalize_snapshot_preserves_finalize_extends_repository:
  assumes "start_finalize_snapshot state state'"
  shows "finalize_extends_repository state'"
  using assms
  by (auto simp: start_finalize_snapshot_def finalize_extends_repository_def)

lemma get_repository_data_preserves_finalize_extends_repository:
  assumes "get_repository_data state state'"
  shows "finalize_extends_repository state'"
  using assms
  by (auto simp: get_repository_data_def finalize_extends_repository_def)

lemma write_metadata_blob_preserves_finalize_extends_repository:
  assumes "write_metadata_blob state state'"
  shows "finalize_extends_repository state'"
  using assms
  by (auto simp: write_metadata_blob_def finalize_extends_repository_def)

lemma mark_repo_corrupted_preserves_finalize_extends_repository:
  assumes "mark_repo_corrupted state state'"
  shows "finalize_extends_repository state'"
  using assms by (auto simp: mark_repo_corrupted_def finalize_extends_repository_def)

lemma set_safe_generation_preserves_finalize_extends_repository:
  assumes "set_safe_generation state state'"
  shows "finalize_extends_repository state'"
  using assms by (auto simp: set_safe_generation_def finalize_extends_repository_def)

text \<open>
  Once the finalize has its @{type repository_data}, it is the existing data of the expected
  generation with the snapshot added, so it holds the snapshot and everything the existing data
  held.
\<close>

lemma start_write_index_gen_preserves_finalize_extends_repository:
  assumes "integrity_invariant state"
    and "start_write_index_gen state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(2) obtain snapshot generations expected existing metas where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            {})"
    and state': "state' = state\<lparr>
       in_flight := Some (Write_index_gen snapshot
                            (Set_pending_generation
                               (add_snapshot snapshot generations metas existing)
                               expected))
     \<rparr>"
    by (auto simp: start_write_index_gen_def)
  from assms(1) in_flight
  have "repository_data_at (blob_store state) expected = Some existing"
    by (auto simp: integrity_invariant_def operation_integrity_def)
  then show ?thesis
    using state'
    by (auto simp: finalize_extends_repository_def protocol_extends_data_def add_snapshot_def)
qed

lemma set_pending_generation_preserves_finalize_extends_repository:
  assumes "generation_invariant state"
    and "finalize_extends_repository state"
    and "set_pending_generation state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(3) obtain snapshot repository_data expected new metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_pending_generation repository_data expected))"
    and task: "(new, metadata') = set_pending_generation_task (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata := metadata',
      in_flight           := Some (Write_index_gen snapshot
                                     (Ensure_safe_generation_exists repository_data expected new))
    \<rparr>"
    by (auto simp: set_pending_generation_def)
  from assms(1) task have "empty_repo_gen < new"
    by (auto simp: generation_invariant_def pending_at_least_empty_def set_pending_generation_task_def)
  with assms(2) in_flight state' show ?thesis
    by (auto simp: finalize_extends_repository_def protocol_extends_data_def)
qed

lemma ensure_safe_generation_exists_preserves_finalize_extends_repository:
  assumes "finalize_extends_repository state"
    and "ensure_safe_generation_exists state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(2) obtain snapshot repository_data expected new where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Ensure_safe_generation_exists
                                               repository_data
                                               expected
                                               new))"
    and store: "blob_store state' = blob_store state"
    and state': "state' = state\<lparr>
       in_flight := Some (Write_index_gen snapshot
                            (if expected = empty_repo_gen
                                \<or> blob_store state (Index_generation_blob expected) \<noteq> None
                             then Write_index_blob repository_data expected new
                             else Mark_repo_corrupted expected))
     \<rparr>"
    by (auto simp: ensure_safe_generation_exists_def blob_exists_def split: if_splits)
  from assms(1) in_flight
  have old: "protocol_extends_data
                 state
                 snapshot
                 (Ensure_safe_generation_exists repository_data expected new)"
    by (auto simp: finalize_extends_repository_def)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store by (simp add: store_extends_refl)
  have "protocol_extends_data
            state'
            snapshot
            (if expected = empty_repo_gen \<or> blob_store state (Index_generation_blob expected) \<noteq> None
             then Write_index_blob repository_data expected new
             else Mark_repo_corrupted expected)"
  proof (cases "expected = empty_repo_gen \<or> blob_store state (Index_generation_blob expected) \<noteq> None")
    case True
    from protocol_extends_data_move[OF old extends, of "Write_index_blob
                                                            repository_data
                                                            expected
                                                            new"]
    show ?thesis using True by simp
  next
    case False
    then show ?thesis by (simp add: protocol_extends_data_def)
  qed
  with state' show ?thesis by (simp add: finalize_extends_repository_def)
qed

lemma write_index_blob_preserves_finalize_extends_repository:
  assumes "finalize_extends_repository state"
    and "write_index_blob state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response written_store where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_blob repository_data expected new))"
    and write_result: "(response, written_store) \<in> write_blob
                                                       True
                                                       (Index_generation_blob new)
                                                       (Repository_data_blob repository_data)
                                                       (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store               := written_store,
      in_flight                := (case response of
                                     Write_succeeded \<Rightarrow>
                                       Some (Write_index_gen snapshot
                                               (Write_index_latest repository_data expected new))
                                   | Already_exists \<Rightarrow> None),
      index_blob_written_twice := (index_blob_written_twice state \<or> response = Already_exists)
    \<rparr>"
    by (auto simp: write_index_blob_def)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using write_blob_store_extends[OF write_result] state' by simp
  from assms(1) in_flight
  have old: "protocol_extends_data state snapshot (Write_index_blob repository_data expected new)"
    by (auto simp: finalize_extends_repository_def)
  show ?thesis
    unfolding finalize_extends_repository_def
  proof (intro allI impI)
    fix operation
    assume "in_flight state' = Some operation"
    with state' have operation_is:
      "operation = Write_index_gen snapshot (Write_index_latest repository_data expected new)"
      by (auto split: write_response.splits)
    from protocol_extends_data_move[OF old extends, of "Write_index_latest
                                                            repository_data
                                                            expected
                                                            new"]
    show "finalize_data_extends state' operation"
      using operation_is by simp
  qed
qed

lemma write_index_latest_preserves_finalize_extends_repository:
  assumes "finalize_extends_repository state"
    and "write_index_latest state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response written_store where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_latest repository_data expected new))"
    and write_result: "(response, written_store) \<in> write_blob
                                                       False
                                                       Index_latest_blob
                                                       (Index_latest_generation new)
                                                       (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store := written_store,
      in_flight  := Some (Write_index_gen snapshot
                            (Set_safe_generation repository_data expected new))
    \<rparr>"
    by (auto simp: write_index_latest_def)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using write_blob_store_extends[OF write_result] state' by simp
  from assms(1) in_flight
  have old: "protocol_extends_data state snapshot (Write_index_latest repository_data expected new)"
    by (auto simp: finalize_extends_repository_def)
  from protocol_extends_data_move[OF old extends, of "Set_safe_generation
                                                          repository_data
                                                          expected
                                                          new"]
  show ?thesis using state' by (auto simp: finalize_extends_repository_def)
qed

subsection \<open>Finalized snapshots stay in the repository\<close>

text \<open>
  Only two rules change the safe generation or the set of finalized snapshots: the last step of
  @{text writeIndexGen} and the corruption detector.
\<close>

lemma system_step_generation_finalized:
  assumes "system_step state state'"
    and "\<not> set_safe_generation state state'"
    and "\<not> mark_repo_corrupted state state'"
  shows "generation (repository_metadata state') = generation (repository_metadata state)"
    and "finalized state' = finalized state"
  using assms unfolding system_step_def
  by (auto simp: start_snapshot_def start_snapshot_shard_def read_shard_generation_def
      write_shard_generation_blob_def write_data_blob_def write_shard_snapshot_blob_def
      report_shard_generation_def start_finalize_snapshot_def get_repository_data_def
      write_metadata_blob_def start_write_index_gen_def set_pending_generation_def
      set_pending_generation_task_def ensure_safe_generation_exists_def write_index_blob_def
      write_index_latest_def restore_step_def start_restore_def read_snapshot_info_def
      read_global_metadata_def read_index_metadata_def start_restore_shards_def
      read_shard_snapshot_def read_data_blob_def split: if_splits)

lemma finalized_in_repository_extends:
  assumes "finalized_in_repository state"
    and "store_extends (blob_store state) (blob_store state')"
    and "generation (repository_metadata state') = generation (repository_metadata state)"
    and "finalized state' = finalized state"
  shows "finalized_in_repository state'"
  using assms repository_data_at_extends unfolding finalized_in_repository_def by metis

text \<open>
  The corruption detector cannot fire: its position records the safe generation's blob missing,
  while the safe generation is intact.
\<close>

lemma mark_repo_corrupted_impossible:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "mark_repo_corrupted state state'"
  shows False
proof -
  from assms(3) obtain snapshot expected where
    in_flight: "in_flight state = Some (Write_index_gen snapshot (Mark_repo_corrupted expected))"
    by (auto simp: mark_repo_corrupted_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  from assms(2) in_flight have missing: "expected \<noteq> empty_repo_gen
                                         \<and> blob_store state (Index_generation_blob expected) = None"
    by (auto simp: integrity_invariant_def operation_integrity_def protocol_integrity_def)
  from assms(2) generation missing have "blob_store state (Index_generation_blob expected) \<noteq> None"
    by (metis integrity_invariantE intact_root_present safe_generation_intact_def)
  with missing show False by simp
qed

text \<open>
  The new safe generation holds the data the finalize wrote, which holds the finalized snapshot
  and every snapshot of the generation it replaces.
\<close>

lemma set_safe_generation_preserves_finalized_in_repository:
  assumes "integrity_invariant state"
    and "finalized_in_repository state"
    and "finalize_extends_repository state"
    and "set_safe_generation state state'"
  shows "finalized_in_repository state'"
proof -
  from assms(4) obtain snapshot repository_data expected new succeeded metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_safe_generation repository_data expected new))"
    and task: "(succeeded, metadata')
               = set_safe_generation_task expected new (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata   := metadata',
      in_flight             := None,
      snapshots_in_progress := (if succeeded
                                then complete_snapshot_task snapshot (snapshots_in_progress state)
                                else snapshots_in_progress state),
      finalized             := (if succeeded then insert snapshot (finalized state)
                                else finalized state)
    \<rparr>"
    by (auto simp: set_safe_generation_def)
  have store: "blob_store state' = blob_store state" using state' by simp
  show ?thesis
  proof (cases succeeded)
    case False
    with task have "metadata' = repository_metadata state"
      by (auto simp: set_safe_generation_task_def split: if_splits)
    with False state' show ?thesis
      using assms(2) by (simp add: finalized_in_repository_def)
  next
    case True
    with task have unchanged: "generation (repository_metadata state) = expected"
      and metadata: "metadata' = \<lparr>generation = new, pending_generation = new\<rparr>"
      by (auto simp: set_safe_generation_task_def split: if_splits)
    from assms(1) in_flight obtain data_written new_written where
      data: "operation_repository_data (Set_safe_generation repository_data expected new) = Some data_written"
      and claimed: "claimed_generation (Set_safe_generation repository_data expected new) = Some new_written"
      and written: "blob_store state (Index_generation_blob new_written)
                    = Some (Repository_data_blob data_written)"
      by (auto simp: integrity_invariant_def operation_integrity_def protocol_integrity_def)
    from data claimed have same: "data_written = repository_data" "new_written = new" by auto
    from assms(3) in_flight data claimed obtain existing where
      member: "snapshot \<in> snapshots repository_data"
      and existing: "repository_data_at (blob_store state) expected = Some existing"
      and covers: "snapshots existing \<subseteq> snapshots repository_data"
      and not_empty: "empty_repo_gen < new"
      by (auto simp: finalize_extends_repository_def protocol_extends_data_def)
    from written same not_empty
    have read: "repository_data_at (blob_store state) new = Some repository_data"
      by (auto simp: repository_data_at_def)
    show ?thesis
      unfolding finalized_in_repository_def
    proof
      fix other
      assume "other \<in> finalized state'"
      with True state' have "other = snapshot \<or> other \<in> finalized state" by simp
      then show "\<exists>data. repository_data_at (blob_store state') (generation (repository_metadata state')) = Some data
                        \<and> other \<in> snapshots data"
      proof
        assume "other = snapshot"
        with state' metadata store read member show ?thesis by auto
      next
        assume "other \<in> finalized state"
        with assms(2) unchanged existing obtain old where
          "repository_data_at (blob_store state) expected = Some old" "other \<in> snapshots old"
          by (auto simp: finalized_in_repository_def)
        with existing covers have "other \<in> snapshots repository_data" by auto
        with state' metadata store read show ?thesis by auto
      qed
    qed
  qed
qed

lemma system_step_preserves_finalized_in_repository:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "finalized_in_repository state"
    and "finalize_extends_repository state"
    and "system_step state state'"
    and "\<not> blob_overwritten state'"
  shows "finalized_in_repository state'"
proof (cases "set_safe_generation state state'")
  case True
  with assms(2,3,4) show ?thesis
    using set_safe_generation_preserves_finalized_in_repository by blast
next
  case False
  note not_set = False
  show ?thesis
  proof (cases "mark_repo_corrupted state state'")
    case True
    with assms(1,2) show ?thesis using mark_repo_corrupted_impossible by blast
  next
    case False
    from system_step_store_extends[OF assms(5,6)]
      system_step_generation_finalized[OF assms(5) not_set False]
    show ?thesis
      using finalized_in_repository_extends[OF assms(3)] by blast
  qed
qed

subsection \<open>The restore invariant\<close>

lemma system_step_preserves_finalize_extends_repository:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "finalize_extends_repository state"
    and "system_step state state'"
    and "\<not> blob_overwritten state'"
  shows "finalize_extends_repository state'"
proof -
  note extends = system_step_store_extends[OF assms(4,5)]
  from assms(4) show ?thesis
    unfolding system_step_def
  proof (elim disjE)
    assume "start_snapshot state state'"
    then have "in_flight state' = in_flight state" by (auto simp: start_snapshot_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "start_snapshot_shard state state'"
    then have "in_flight state' = in_flight state" by (auto simp: start_snapshot_shard_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "read_shard_generation state state'"
    then have "in_flight state' = in_flight state" by (auto simp: read_shard_generation_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "write_shard_generation_blob state state'"
    then have "in_flight state' = in_flight state" by (auto simp: write_shard_generation_blob_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "write_data_blob state state'"
    then have "in_flight state' = in_flight state" by (auto simp: write_data_blob_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "write_shard_snapshot_blob state state'"
    then have "in_flight state' = in_flight state" by (auto simp: write_shard_snapshot_blob_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "report_shard_generation state state'"
    then have "in_flight state' = in_flight state" by (auto simp: report_shard_generation_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "start_finalize_snapshot state state'"
    then show ?thesis by (rule start_finalize_snapshot_preserves_finalize_extends_repository)
  next
    assume "get_repository_data state state'"
    then show ?thesis by (rule get_repository_data_preserves_finalize_extends_repository)
  next
    assume "write_metadata_blob state state'"
    then show ?thesis by (rule write_metadata_blob_preserves_finalize_extends_repository)
  next
    assume "start_write_index_gen state state'"
    then show ?thesis
      by (rule start_write_index_gen_preserves_finalize_extends_repository[OF assms(2)])
  next
    assume "set_pending_generation state state'"
    then show ?thesis
      by (rule set_pending_generation_preserves_finalize_extends_repository[OF assms(1,3)])
  next
    assume "ensure_safe_generation_exists state state'"
    then show ?thesis
      by (rule ensure_safe_generation_exists_preserves_finalize_extends_repository[OF assms(3)])
  next
    assume "mark_repo_corrupted state state'"
    then show ?thesis by (rule mark_repo_corrupted_preserves_finalize_extends_repository)
  next
    assume "write_index_blob state state'"
    then show ?thesis
      by (rule write_index_blob_preserves_finalize_extends_repository[OF assms(3)])
  next
    assume "write_index_latest state state'"
    then show ?thesis
      by (rule write_index_latest_preserves_finalize_extends_repository[OF assms(3)])
  next
    assume "set_safe_generation state state'"
    then show ?thesis by (rule set_safe_generation_preserves_finalize_extends_repository)
  next
    assume "restore_step state state'"
    then have "in_flight state' = in_flight state" by (rule restore_step_fields)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  qed
qed

theorem system_step_preserves_restore_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "restore_invariant state"
    and "system_step state state'"
  shows "restore_invariant state'"
proof -
  have "integrity_invariant state'"
    using system_step_preserves_integrity_invariant[OF assms(1,2,4)] .
  then have no_overwrite: "\<not> blob_overwritten state'"
    by (simp add: integrity_invariant_def no_blob_overwrite_def)
  from assms(3) have
    records: "restore_snapshot_integrity state" "restore_shard_integrity state"
    and finalized: "finalized_in_repository state"
    and extends: "finalize_extends_repository state"
    by (simp_all add: restore_invariant_def)
  show ?thesis
    using system_step_preserves_restore_records_integrity[OF assms(2) records assms(4) no_overwrite]
      system_step_preserves_finalized_in_repository[OF assms(1,2) finalized extends assms(4) no_overwrite]
      system_step_preserves_finalize_extends_repository[OF assms(1,2) extends assms(4) no_overwrite]
    by (simp add: restore_invariant_def)
qed

subsection \<open>Every read of a restore finds its blob\<close>

text \<open>
  The blob the next step of a restore reads is present. The clauses say that the blobs a restore
  will read stay present, which is this statement for every position.
\<close>

lemma restore_snapshot_next_reads_present:
  assumes "restore_snapshot_integrity state"
    and "restore_record \<in> restore_snapshots_in_flight state"
  shows "restore_snapshot_next_reads restore_record \<subseteq> present_blobs (blob_store state)"
proof -
  from assms have "restorable_data
                       (blob_store state)
                       (snd (restore_snapshot_target restore_record))
                       (fst (restore_snapshot_target restore_record))"
    by (auto simp: restore_snapshot_integrity_def)
  then show ?thesis
    by (cases restore_record) (auto simp: restorable_data_def snapshot_references_def)
qed

lemma restore_shard_next_reads_present:
  assumes "restore_shard_integrity state"
    and "restore_record \<in> restore_shards_in_flight state"
  shows "restore_shard_next_reads restore_record \<subseteq> present_blobs (blob_store state)"
proof -
  from assms have "restore_shard_integrity_at state restore_record"
    by (auto simp: restore_shard_integrity_def)
  then show ?thesis
    by (cases restore_record)
       (auto simp: shard_snapshot_blob_ok_def present_blobs_def stored_data_blobs_def)
qed

end
