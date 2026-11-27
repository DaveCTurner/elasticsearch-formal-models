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
    (\<forall>record \<in> restore_snapshots_in_flight state.
       restorable_data
           (blob_store state)
           (snd (restore_snapshot_target record))
           (fst (restore_snapshot_target record)))"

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
    (\<forall>record \<in> restore_shards_in_flight state. restore_shard_integrity_at state record)"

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

end
