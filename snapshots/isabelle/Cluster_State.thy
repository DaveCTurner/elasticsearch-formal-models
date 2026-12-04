theory Cluster_State
  imports Identifiers
begin

section \<open>Cluster state\<close>

text \<open>
  The parts of the Elasticsearch cluster state that the snapshot code reads and writes for one
  repository: @{text RepositoryMetadata} (the safe and the pending generation) and
  @{text SnapshotsInProgress} (the state of each shard of each snapshot in progress). Each
  update is a task of the master service, which runs atomically on the current state, so a task
  is a function from the old value to the new one. The restore, delete and cleanup entries of the
  cluster state are not modelled.
\<close>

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

text \<open>
  The task that makes a root generation found by resolution the safe generation
  (the fix of upstream issue 165731, RP-G7). It requires that the generation lies between the
  safe and the pending generation, and sets the safe generation to it, keeping the pending one.
  It returns whether it took effect.
\<close>

definition resolve_generation_task ::
  "generation \<Rightarrow> repository_metadata \<Rightarrow> bool \<times> repository_metadata"
  where "resolve_generation_task resolved metadata =
    (if generation metadata \<le> resolved \<and> resolved \<le> pending_generation metadata
     then (True, metadata\<lparr>generation := resolved\<rparr>)
     else (False, metadata))"

subsection \<open>@{text SnapshotsInProgress}\<close>

text \<open>
  The status of one shard's snapshot in cluster state (@{text SnapshotsInProgress.ShardSnapshotStatus}).
  @{text Shard_init} is the Java's @{text INIT} state: the master has assigned the shard to a data
  node, together with the shard generation to build on, which is the generation recorded in the
  repository data or @{const New_shard_generation}. @{text Shard_success} is @{text SUCCESS}: the
  data node reported the new shard generation it wrote. The states for failed, aborted and
  paused shards are not modelled.
\<close>

datatype shard_snapshot_status = Shard_init shard_generation | Shard_success shard_generation

text \<open>The statuses of the shards of one snapshot, keyed by index and shard.\<close>

type_synonym shard_statuses = "index_id \<times> shard_id \<Rightarrow> shard_snapshot_status option"

text \<open>
  The snapshots in progress: each snapshot's shard statuses, absent for a snapshot that is not in
  progress. The Java keeps a list of entries, each with a state, the indices, the failure
  information and more. Only the shard statuses are modelled, since the other fields do not
  affect the repository's blobs.
\<close>

type_synonym snapshots_in_progress = "snapshot_id \<Rightarrow> shard_statuses option"

text \<open>
  @{text SnapshotsService.createSnapshot}, a master-service task: add the snapshot's entry. The
  task fails if the snapshot is already in progress. The entry holds the status of every shard of
  the snapshot.
\<close>

definition create_snapshot_task ::
  "snapshot_id \<Rightarrow> shard_statuses \<Rightarrow> snapshots_in_progress \<Rightarrow> bool \<times> snapshots_in_progress"
  where "create_snapshot_task snapshot statuses in_progress =
    (if in_progress snapshot = None
     then (True, in_progress(snapshot \<mapsto> statuses))
     else (False, in_progress))"

text \<open>
  @{text SnapshotsService.ShardSnapshotUpdate} (@{text "SnapshotsService.java:1958"}), a
  master-service task: a data node's success report. The task changes the shard's status only if
  the snapshot is in progress and the shard has not yet completed.
\<close>

definition report_shard_success_task ::
  "snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_generation \<Rightarrow> snapshots_in_progress
    \<Rightarrow> bool \<times> snapshots_in_progress"
  where "report_shard_success_task snapshot index shard reported in_progress =
    (case in_progress snapshot of
       Some statuses \<Rightarrow>
         (case statuses (index, shard) of
            Some (Shard_init previous) \<Rightarrow>
              (True, in_progress(snapshot \<mapsto> statuses((index, shard) \<mapsto> Shard_success reported)))
          | _ \<Rightarrow> (False, in_progress))
     | None \<Rightarrow> (False, in_progress))"

text \<open>
  The state filter of @{text writeIndexGen} for a finalize: the snapshot is complete and leaves
  @{text SnapshotsInProgress}.
\<close>

definition complete_snapshot_task :: "snapshot_id \<Rightarrow> snapshots_in_progress \<Rightarrow> snapshots_in_progress"
  where "complete_snapshot_task snapshot in_progress = in_progress(snapshot := None)"

end
