theory Protection_Invariants
  imports Integrity_Write_Index_Gen
begin

section \<open>Protection of the blobs that readers and operations in flight still need\<close>

text \<open>
  A finalize hands a cleanup the list of blobs to delete: the root blobs of the generations it
  replaced and the shard generation blobs its new data no longer names. The cleanup runs later, in
  a separate task, and by then the next snapshot may have started. This family says that no blob
  of a pending cleanup's list is one that anything still needs, and that the list stays that way
  while the repository moves on.

  Everything that reads or references a root blob or a shard generation blob is in this
  definition of the protected blobs: the master reads the root blob of the safe generation and
  the blobs that data references, a shard snapshot reads the shard generation blob that the
  cluster state assigned to it and has written the one it will report, and a finalize in flight
  is about to write data that names its shards' new generations.
\<close>

subsection \<open>The protected blobs\<close>

text \<open>
  The shard generation blob that a shard snapshot record reads or has written: the previous one
  while it is still to be read, the new one from the moment it is written.
\<close>

primrec shard_record_generation_blobs :: "snapshot_shard \<Rightarrow> blob_name set"
  where "shard_record_generation_blobs (Read_shard_generation snapshot index shard previous) =
    {Shard_generation_blob index shard previous}"
  | "shard_record_generation_blobs (Write_shard_generation_blob snapshot index shard history) = {}"
  | "shard_record_generation_blobs (Write_data_blobs snapshot index shard new files outstanding) =
    {Shard_generation_blob index shard new}"
  | "shard_record_generation_blobs (Report_shard_generation snapshot index shard new) =
    {Shard_generation_blob index shard new}"

text \<open>
  The shard generation blobs named by the statuses of a snapshot in progress: the generation a
  shard is assigned to build on, and the one it has reported.
\<close>

definition status_generation_blobs :: "shard_statuses \<Rightarrow> blob_name set"
  where "status_generation_blobs statuses =
    {Shard_generation_blob index shard uuid |index shard uuid. statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
                                             \<or> statuses (index, shard) = Some (Shard_success (Shard_generation uuid))}"

text \<open>The blobs that the data a finalize is writing references.\<close>

definition finalize_protected_blobs :: "finalize_snapshot \<Rightarrow> blob_name set"
  where "finalize_protected_blobs operation =
    (\<Union>position \<in> set_option (protocol_position operation).
       \<Union>repository_data \<in> set_option (operation_repository_data position).
         referenced_blobs repository_data)"

text \<open>
  The blobs no cleanup may remove: the root blob of the safe generation, the blobs the data of the
  safe generation references, the shard generation blobs of the shard snapshots and of the
  snapshots in progress, and the blobs the data of a finalize in flight references.
\<close>

definition protected_blobs :: "system_state \<Rightarrow> blob_name set"
  where "protected_blobs state =
    insert (Index_generation_blob (generation (repository_metadata state)))
      (referenced_blobs
         (existing_repository_data (blob_store state) (generation (repository_metadata state)))
       \<union> (\<Union>record \<in> ran (shard_in_flight state). shard_record_generation_blobs record)
       \<union> (\<Union>statuses \<in> ran (snapshots_in_progress state). status_generation_blobs statuses)
       \<union> (\<Union>operation \<in> set_option (in_flight state). finalize_protected_blobs operation))"

subsection \<open>Clauses\<close>

text \<open>
  Every blob that a pending cleanup has still to delete is of a kind a cleanup removes, and is not
  a protected blob. The next snapshot may start while the cleanup is pending: it reads the
  generation the data of the safe generation records, which is protected, and writes new names.
\<close>

definition cleanup_blobs_removable :: "system_state \<Rightarrow> bool"
  where "cleanup_blobs_removable state =
    (\<forall>cleanup \<in> cleanup_in_flight state. \<forall>blob_name \<in> cleanup_outstanding cleanup.
       cleanup_blob blob_name \<and> blob_name \<notin> protected_blobs state)"

text \<open>
  What keeps the list unprotected as the repository moves on. A shard generation in the list has a
  UUID that was chosen before, so no later operation chooses it again, and a root blob in the list
  is of a generation below the safe one, which only grows.
\<close>

definition cleanup_blobs_superseded :: "system_state \<Rightarrow> bool"
  where "cleanup_blobs_superseded state =
    (\<forall>cleanup \<in> cleanup_in_flight state. \<forall>blob_name \<in> cleanup_outstanding cleanup.
       (\<forall>index shard uuid. blob_name = Shard_generation_blob index shard uuid
          \<longrightarrow> uuid \<in> used_uuids state)
       \<and> (\<forall>old. blob_name = Index_generation_blob old
            \<longrightarrow> old < generation (repository_metadata state)))"

definition protection_invariant :: "system_state \<Rightarrow> bool"
  where "protection_invariant state =
    (cleanup_blobs_removable state \<and> cleanup_blobs_superseded state)"

lemma protection_invariant_initial: "initial_state state \<Longrightarrow> protection_invariant state"
  by (simp add: initial_state_def protection_invariant_def cleanup_blobs_removable_def
      cleanup_blobs_superseded_def)

end
