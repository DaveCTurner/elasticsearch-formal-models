theory Restore_Later_Snapshots
  imports Restore_Finalization_History
begin

section \<open>A later snapshot leaves the earlier ones restorable\<close>

text \<open>
  A snapshot that is finalized stays restorable when a later snapshot is finalized.
\<close>

subsection \<open>A later snapshot leaves the earlier ones restorable\<close>

text \<open>
  A snapshot that is finalized is restorable at the safe generation (it is in the data of that
  generation, which is intact). The data a later finalize is writing keeps that snapshot, so the
  snapshot is restorable in the data being written, against the blobs that are present now.
\<close>

lemma finalize_data_keeps_finalized_restorable:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "finalization_history state"
    and "finalize_extends_repository state"
    and "in_flight state = Some (Write_index_gen snapshot position)"
    and "operation_repository_data position = Some repository_data"
    and "other \<in> finalized state"
  shows "restorable_data (blob_store state) repository_data other"
proof -
  from generation_invariant_operation[OF assms(1) assms(5)]
  have generation: "generation (repository_metadata state) = expected_generation position" by simp
  from assms(4,5,6) obtain existing where
    existing: "repository_data_at (blob_store state) (expected_generation position) = Some existing"
    and keeps: "keeps_snapshots existing repository_data"
    by (auto simp: finalize_extends_repository_def protocol_extends_data_def)
  from finalized_in_safe_data[OF assms(2,3,7)] obtain old where
    old: "repository_data_at (blob_store state) (generation (repository_metadata state)) = Some old"
    and member: "other \<in> snapshots old"
    by blast
  from old generation existing have "old = existing" by simp
  from assms(2) have "intact (blob_store state) (generation (repository_metadata state))"
    and "blobs_typed state"
    by (simp_all add: integrity_invariant_def safe_generation_intact_def)
  from intact_restorable[OF this(1) old member] this(2)
  have "restorable (blob_store state) (generation (repository_metadata state)) other"
    by (simp add: blobs_typed_def)
  with old \<open>old = existing\<close> have "restorable_data (blob_store state) existing other"
    by (auto simp: restorable_def)
  from restorable_data_keeps_snapshots[OF this keeps]
  show ?thesis .
qed

text \<open>
  When the safe generation moves to the data of a later snapshot, every snapshot finalized before
  it, and the later snapshot, are restorable at the new safe generation.
\<close>

lemma set_safe_generation_keeps_finalized_restorable:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "finalization_history state"
    and "finalize_extends_repository state"
    and "set_safe_generation state state'"
    and "other \<in> finalized state'"
  shows "restorable (blob_store state') (generation (repository_metadata state')) other"
proof -
  from set_safe_generation_preserves_integrity_invariant[OF assms(1,2,5)]
  have integrity': "integrity_invariant state'" .
  from set_safe_generation_preserves_finalization_history[OF assms(1,2,3,4,5)]
  have history': "finalization_history state'" .
  from finalized_in_safe_data[OF integrity' history' assms(6)]
  obtain data where
    read: "repository_data_at (blob_store state') (generation (repository_metadata state')) = Some data"
    and member: "other \<in> snapshots data"
    by blast
  from integrity' have "intact (blob_store state') (generation (repository_metadata state'))"
    and "blobs_typed state'"
    by (simp_all add: integrity_invariant_def safe_generation_intact_def)
  from intact_restorable[OF this(1) read member] this(2)
  show ?thesis
    by (simp add: blobs_typed_def)
qed

end
