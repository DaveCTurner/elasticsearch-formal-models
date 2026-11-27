theory System
  imports Blob_Store_Repository Transition_System
begin

section \<open>The global state machine\<close>

text \<open>
  One master runs one @{text writeIndexGen} at a time against one repository, so the global state
  is the repository state: the blob store, the repository's cluster-state metadata and the
  master's operation.
\<close>

type_synonym system_state = repository_state

text \<open>An empty repository: no blobs, generation @{const empty_repo_gen}, no operation.\<close>

definition initial_state :: "system_state \<Rightarrow> bool"
  where "initial_state state =
    (blob_store state = Map.empty
     \<and> repository_metadata state = initial_repository_metadata
     \<and> in_flight state = None
     \<and> \<not> finalized state
     \<and> \<not> index_blob_written_twice state)"

text \<open>A global step is the master taking one local step: one of the rules.\<close>

definition system_step :: "system_state \<Rightarrow> system_state \<Rightarrow> bool"
  where "system_step state state' =
    ((\<exists>repository_data. start_write_index_gen repository_data state state')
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
      blob_store               = Map.empty,
      repository_metadata      = initial_repository_metadata,
      in_flight                = None,
      finalized                = False,
      index_blob_written_twice = False
    \<rparr>"
  by (simp add: initial_state_def)

end
