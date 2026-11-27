theory System
  imports Snapshot_Shards_Service Snapshots_Service Transition_System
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
     \<or> set_safe_generation state state')"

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
