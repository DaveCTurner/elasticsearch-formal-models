theory Cluster_State
  imports Identifiers
begin

section \<open>Cluster state\<close>

subsection \<open>@{text RepositoryMetadata}\<close>

text \<open>
  The part of the cluster state that describes one repository's root blob
  (@{text RepositoryMetadata}). @{text generation} is the safe generation: the root blob every
  reader may use. @{text pending_generation} is the highest generation any writer has claimed.
\<close>

record repository_metadata =
  generation :: generation
  pending_generation :: generation

definition initial_repository_metadata :: repository_metadata
  where "initial_repository_metadata =
    \<lparr>generation = empty_repo_gen, pending_generation = empty_repo_gen\<rparr>"

subsection \<open>Cluster-state tasks\<close>

text \<open>
  A task submitted to the master service runs atomically on the current state. Each task here
  returns a flag saying whether it took effect and the resulting metadata. A task whose
  precondition does not hold fails: the flag is false and the metadata is unchanged.
\<close>

text \<open>
  @{text writeIndexGen} step 1 (@{text "BlobStoreRepository.java:3051-3135"}): claim the next
  generation. It returns the claimed generation, @{text new_generation}. The task cannot fail
  here: its failure on a read-only repository, and the reset of @{const generation} when the
  generation is empty or unknown, are not modelled.
\<close>

definition set_pending_generation_task ::
  "repository_metadata \<Rightarrow> generation \<times> repository_metadata"
  where "set_pending_generation_task metadata =
    (pending_generation metadata + 1,
     metadata\<lparr>pending_generation := pending_generation metadata + 1\<rparr>)"

text \<open>
  @{text markRepoCorrupted} (@{text "BlobStoreRepository.java:2900-2950"}): requires the safe
  generation to still be the one the caller found missing, and then marks the repository
  corrupted. The pending generation is kept.
\<close>

definition mark_repo_corrupted_task ::
  "generation \<Rightarrow> repository_metadata \<Rightarrow> bool \<times> repository_metadata"
  where "mark_repo_corrupted_task expected_generation metadata =
    (if generation metadata = expected_generation
     then (True, metadata\<lparr>generation := corrupted_repo_gen\<rparr>)
     else (False, metadata))"

text \<open>
  @{text writeIndexGen} step 3 (@{text "BlobStoreRepository.java:3221-3263"}): requires that
  neither the safe nor the pending generation has moved since the writer started, then commits
  the new generation. Either check failing means a newer writer has moved the state.
\<close>

definition set_safe_generation_task ::
  "generation \<Rightarrow> generation \<Rightarrow> repository_metadata \<Rightarrow> bool \<times> repository_metadata"
  where "set_safe_generation_task expected_generation new_generation metadata =
    (if generation metadata = expected_generation \<and> pending_generation metadata = new_generation
     then (True, \<lparr>generation = new_generation, pending_generation = new_generation\<rparr>)
     else (False, metadata))"

end
