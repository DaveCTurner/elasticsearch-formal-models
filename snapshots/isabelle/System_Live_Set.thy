theory System_Live_Set
  imports System_Writers
begin

section \<open>The live set: what is on a removal list or in a dropped container is dead\<close>

text \<open>
  Three of the obligations of the removal tails (the listed blobs and the blobs of a container
  still to be dropped never become protected, and nothing is written into such a container) say
  that what a removal can still remove is dead: no later footprint of any component can contain
  it. That is a fact about the whole system, so it is stated as an invariant over system states,
  the live set. It is a conjunction of named clauses, each a property of a removal record against
  the other components' state.

  \<^item> @{text live_used_identifiers} (L1): the UUIDs in a list are used UUIDs, and the snapshot
    ids from which a listed name is derived (@{text "snap-<uuid>.dat"}, @{text "meta-<uuid>.dat"})
    are ids that a create has used and that no entry of the master holds, so a create (which takes
    an id that was never used, A3) and the shard snapshots that follow never mint a listed name.
  \<^item> @{text live_containers} (L3): no entry, shard snapshot, finalize or delete names an index
    whose container a removal still has to drop (A11 for the creates).
  \<^item> @{text live_root_blobs} (L4): the root generation blobs on a list are below the safe
    generation, and generations only grow.

  The clause that links the master's entries and markers to the store (L2) is not part of this
  definition yet.
\<close>

subsection \<open>The names the other components hold\<close>

text \<open>The snapshot id that a blob name is derived from, for the names that are not UUID names.\<close>

primrec blob_derived_snapshot :: "blob_name \<Rightarrow> snapshot_id option"
  where "blob_derived_snapshot (Index_generation_blob blob_generation) = None"
  | "blob_derived_snapshot (Snapshot_info_blob snapshot_id) = Some snapshot_id"
  | "blob_derived_snapshot (Global_metadata_blob snapshot_id) = Some snapshot_id"
  | "blob_derived_snapshot (Index_metadata_blob index uuid) = None"
  | "blob_derived_snapshot (Shard_generation_blob index shard uuid) = None"
  | "blob_derived_snapshot (Shard_snapshot_blob index shard snapshot_id) = Some snapshot_id"
  | "blob_derived_snapshot (Data_blob index shard uuid) = None"

text \<open>The blobs a removal record has to remove, or may have: its list and what it has left.\<close>

definition removal_record_blobs :: "removal_record \<Rightarrow> blob_name set"
  where "removal_record_blobs record = removal_list_blobs record \<union> removal_blobs_left record"

text \<open>The indices of the shards of the entries of the master.\<close>

definition entry_indices :: "sip_state \<Rightarrow> index_id set"
  where "entry_indices state =
    {index. \<exists>entry \<in> set (entries state). \<exists>shard. shards entry (index, shard) \<noteq> None}"

definition entry_snapshots :: "sip_state \<Rightarrow> snapshot_id set"
  where "entry_snapshots state = snapshot ` set (entries state)"

text \<open>The indices of the shard snapshots of the data node.\<close>

definition shard_record_indices :: "shard_records \<Rightarrow> index_id set"
  where "shard_record_indices records = {index. \<exists>shard. records (index, shard) \<noteq> None}"

text \<open>
  The indices the finalize in flight writes metadata for, or has put in its new data: the indices
  of its shard results until the data is built, and of the new data after.
\<close>

definition finalize_indices :: "finalize_local \<Rightarrow> index_id set"
  where "finalize_indices position =
    (case position of
       None \<Rightarrow> {}
     | Some (Read_existing_data snapshot_id results position_generation) \<Rightarrow>
         {index. \<exists>shard. results (index, shard) \<noteq> None}
     | Some (Write_snapshot_metadata snapshot_id results position_generation existing metas written) \<Rightarrow>
         {index. \<exists>shard. results (index, shard) \<noteq> None}
     | Some (Finalizer_Contract.Await_publication snapshot_id position_generation existing new_data) \<Rightarrow>
         data_indices new_data
     | Some (Report_finalized snapshot_id position_generation existing new_data published written) \<Rightarrow>
         data_indices new_data
     | Some (Emit_cleanup_list
                 snapshot_id
                 position_generation
                 existing
                 new_data
                 published
                 cleanup_list) \<Rightarrow>
         data_indices new_data)"

text \<open>
  The indices of the data a delete in flight reads and writes: its old data once it has it, and its
  new data once it has built it.
\<close>

definition delete_indices :: "delete_local \<Rightarrow> index_id set"
  where "delete_indices position =
    (case position of
       None \<Rightarrow> {}
     | Some (List_root_blobs targets expected) \<Rightarrow> {}
     | Some (Read_old_data targets expected root_blobs) \<Rightarrow> {}
     | Some (List_index_containers targets expected root_blobs old) \<Rightarrow> data_indices old
     | Some (Rewrite_shards run rewrite_map) \<Rightarrow> data_indices (run_old run)
     | Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) \<Rightarrow>
         data_indices (run_old run) \<union> data_indices new_data
     | Some (Report_deleted run rewrite_map new_data published removals) \<Rightarrow>
         data_indices (run_old run) \<union> data_indices new_data
     | Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow>
         data_indices (run_old run) \<union> data_indices new_data)"

subsection \<open>The clauses\<close>

definition live_used_identifiers :: "system \<Rightarrow> bool"
  where "live_used_identifiers sys =
    (\<forall>record \<in> ran (removal_records (system_removal sys)).
       \<forall>blob_name \<in> removal_record_blobs record.
         (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids (system_common sys))
         \<and> (\<forall>snapshot_id. blob_derived_snapshot blob_name = Some snapshot_id
              \<longrightarrow> snapshot_id \<in> system_created sys
                \<and> snapshot_id \<notin> entry_snapshots (system_sip sys)))"

definition live_containers :: "system \<Rightarrow> bool"
  where "live_containers sys =
    (\<forall>record \<in> ran (removal_records (system_removal sys)).
       \<forall>index \<in> removal_containers_left record.
         index \<notin> entry_indices (system_sip sys)
         \<and> index \<notin> shard_record_indices (system_shard sys)
         \<and> index \<notin> finalize_indices (system_finalize sys)
         \<and> index \<notin> delete_indices (system_delete sys))"

definition live_root_blobs :: "system \<Rightarrow> bool"
  where "live_root_blobs sys =
    (\<forall>record \<in> ran (removal_records (system_removal sys)).
       \<forall>root_generation. Index_generation_blob root_generation \<in> removal_record_blobs record
         \<longrightarrow> root_generation < safe_generation (system_sip sys))"

definition live_set :: "system \<Rightarrow> bool"
  where "live_set sys = (live_used_identifiers sys \<and> live_containers sys \<and> live_root_blobs sys)"

lemma live_set_initial:
  assumes "system_initial sys"
  shows "live_set sys"
proof -
  from assms have "removal_records (system_removal sys) = Map.empty"
    by (simp add: system_initial_def system_removal.removal_initial_def)
  then show ?thesis
    by (simp add: live_set_def live_used_identifiers_def live_containers_def live_root_blobs_def)
qed

end
