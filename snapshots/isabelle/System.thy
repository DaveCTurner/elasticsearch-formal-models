theory System
  imports Snapshot_Shards_Service Snapshots_Service Restore_Service Transition_System
begin

section \<open>The global state machine\<close>

text \<open>
  One master and one data node work on one repository, so the global state is the repository
  state: the blob store, the repository's cluster-state metadata, the snapshots in progress and
  the two actors' operations.
\<close>

type_synonym system_state = repository_state

text \<open>
  An empty repository: no blobs, generation @{const empty_repo_gen}, no snapshot in progress and
  no operation.
\<close>

definition initial_state :: "system_state \<Rightarrow> bool"
  where "initial_state state =
    (blob_store state = Map.empty
     \<and> repository_metadata state = initial_repository_metadata
     \<and> snapshots_in_progress state = Map.empty
     \<and> shard_in_flight state = None
     \<and> in_flight state = None
     \<and> restore_snapshots_in_flight state = {}
     \<and> restore_shards_in_flight state = {}
     \<and> finalized state = {}
     \<and> delete_started state = {}
     \<and> \<not> index_blob_written_twice state
     \<and> \<not> blob_overwritten state
     \<and> used_uuids state = {})"

text \<open>
  A restore step is one step of a restore: the start of a restore or one of its reads. A restore
  only reads, so it changes nothing but the restore records.
\<close>

definition restore_step :: "system_state \<Rightarrow> system_state \<Rightarrow> bool"
  where "restore_step state state' =
    (start_restore state state'
     \<or> read_snapshot_info state state'
     \<or> read_global_metadata state state'
     \<or> read_index_metadata state state'
     \<or> start_restore_shards state state'
     \<or> read_shard_snapshot state state'
     \<or> read_data_blob state state')"

lemma restore_step_records_only_aux:
  assumes "restore_step state state'"
  shows "state' = state\<lparr>
    restore_snapshots_in_flight := restore_snapshots_in_flight state',
    restore_shards_in_flight    := restore_shards_in_flight state'
  \<rparr>"
  using assms unfolding restore_step_def
proof (elim disjE)
  assume "start_restore state state'"
  then show ?thesis unfolding start_restore_def by auto
next
  assume "read_snapshot_info state state'"
  then show ?thesis unfolding read_snapshot_info_def by auto
next
  assume "read_global_metadata state state'"
  then show ?thesis unfolding read_global_metadata_def by auto
next
  assume "read_index_metadata state state'"
  then show ?thesis unfolding read_index_metadata_def by auto
next
  assume "start_restore_shards state state'"
  then show ?thesis unfolding start_restore_shards_def by auto
next
  assume "read_shard_snapshot state state'"
  then show ?thesis unfolding read_shard_snapshot_def by auto
next
  assume "read_data_blob state state'"
  then show ?thesis unfolding read_data_blob_def by auto
qed

lemma restore_step_records_only:
  assumes "restore_step state state'"
  obtains snapshot_records shard_records where
    "state' = state\<lparr>
      restore_snapshots_in_flight := snapshot_records,
      restore_shards_in_flight    := shard_records
    \<rparr>"
  using restore_step_records_only_aux[OF assms] by blast

text \<open>A restore step leaves every field but the restore records alone.\<close>

lemma restore_step_fields:
  assumes "restore_step state state'"
  shows "blob_store state' = blob_store state"
    and "repository_metadata state' = repository_metadata state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "shard_in_flight state' = shard_in_flight state"
    and "in_flight state' = in_flight state"
    and "finalized state' = finalized state"
    and "delete_started state' = delete_started state"
    and "index_blob_written_twice state' = index_blob_written_twice state"
    and "blob_overwritten state' = blob_overwritten state"
    and "used_uuids state' = used_uuids state"
proof -
  from restore_step_records_only[OF assms] obtain snapshot_records shard_records where
    "state' = state\<lparr>
      restore_snapshots_in_flight := snapshot_records,
      restore_shards_in_flight    := shard_records
    \<rparr>"
    by blast
  then show "blob_store state' = blob_store state"
    and "repository_metadata state' = repository_metadata state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "shard_in_flight state' = shard_in_flight state"
    and "in_flight state' = in_flight state"
    and "finalized state' = finalized state"
    and "delete_started state' = delete_started state"
    and "index_blob_written_twice state' = index_blob_written_twice state"
    and "blob_overwritten state' = blob_overwritten state"
    and "used_uuids state' = used_uuids state"
    by simp_all
qed

text \<open>A global step is one actor taking one local step: one of the rules.\<close>

definition system_step :: "system_state \<Rightarrow> system_state \<Rightarrow> bool"
  where "system_step state state' =
    (start_snapshot state state'
     \<or> start_snapshot_shard state state'
     \<or> read_shard_generation state state'
     \<or> write_shard_generation_blob state state'
     \<or> write_data_blob state state'
     \<or> write_shard_snapshot_blob state state'
     \<or> report_shard_generation state state'
     \<or> start_finalize_snapshot state state'
     \<or> get_repository_data state state'
     \<or> write_metadata_blob state state'
     \<or> start_write_index_gen state state'
     \<or> set_pending_generation state state'
     \<or> ensure_safe_generation_exists state state'
     \<or> mark_repo_corrupted state state'
     \<or> write_index_blob state state'
     \<or> write_index_latest state state'
     \<or> set_safe_generation state state'
     \<or> restore_step state state')"

interpretation system: transition_system initial_state system_step .

lemma initial_state_exists:
  "initial_state
    \<lparr>
      blob_store                  = Map.empty,
      repository_metadata         = initial_repository_metadata,
      snapshots_in_progress       = Map.empty,
      shard_in_flight             = None,
      in_flight                   = None,
      finalized                   = {},
      restore_snapshots_in_flight = {},
      restore_shards_in_flight    = {},
      delete_started              = {},
      index_blob_written_twice    = False,
      blob_overwritten            = False,
      used_uuids                  = {}
    \<rparr>"
  by (simp add: initial_state_def)

end
