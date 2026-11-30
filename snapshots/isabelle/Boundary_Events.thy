theory Boundary_Events
  imports Repository_Data
begin

section \<open>Events at the boundaries between subsystems\<close>

text \<open>
  The messages that cross a boundary between two subsystems, with the outcomes that the Java
  reports. The types hold only the alphabet. The contract machines of the subsystems are defined
  over them in the subsystem theories, and the contracts list them under their @{text "Events in"}
  and @{text "Events out"}.

  Every type carries the failure outcomes that the Java reports, so that the interfaces do not
  change when failures are modelled. Failure constructors are not taken: no step of the model
  produces one. Not modelled: the internal responses of the blob container have no failure
  outcome.

  The Java passes the identity of a data node with some of these events (the node that holds the
  primary of a shard, the node that reports). Not modelled: the model has no node identifier type,
  so no event carries one.
\<close>

subsection \<open>Snapshots in progress and the shard snapshotter\<close>

text \<open>
  The data node's view of the entry's @{text SnapshotsInProgress.ShardSnapshotStatus}, which the
  master publishes in cluster state for a data node to react to (states @{text INIT} and
  @{text ABORTED}; the master's own view is @{text shard_snapshot_status}, which has no abort).
  @{text Init_shard_snapshot_status} carries the previous shard generation of the shard, or
  @{text New_shard_generation}. @{text Abort_shard_snapshot_status} is the abort of a shard snapshot, from a
  delete of the snapshot or the removal of the node.
  @{text Clone_shard_status} is published together with the @{text Init_shard_snapshot_status} of a shard of a
  clone entry (@{text SnapshotsInProgress.Entry.source}): the snapshot, the snapshot it is a clone of, the
  index and the shard. The master, which runs the clone, starts the clone of a shard (@{text runReadyShardClone})
  from the pair; a status with no such companion is a shard snapshot proper.
\<close>

datatype data_node_status =
    Init_shard_snapshot_status snapshot_id index_id shard_id shard_generation
  | Abort_shard_snapshot_status snapshot_id index_id shard_id
  | Clone_shard_status snapshot_id snapshot_id index_id shard_id

text \<open>
  The outcome of a shard snapshot, as the data node reports it to the master. The data node chooses
  the new shard generation. @{text Shard_snapshot_failure} (the upload or the shard-level
  @{text "snap-"} write failed, or the shard snapshot was aborted) is not taken: the master would
  mark the shard failed.
\<close>

datatype shard_snapshot_outcome = Shard_snapshot_success shard_generation | Shard_snapshot_failure

text \<open>The report of a data node to the master (@{text UpdateIndexShardSnapshotStatusRequest}).\<close>

datatype shard_snapshot_result =
  Shard_snapshot_result snapshot_id index_id shard_id shard_snapshot_outcome

subsection \<open>Snapshots in progress and the finalizer\<close>

text \<open>
  Start of the finalization of a snapshot, with the expected root generation the finalizer builds
  on (@{text SnapshotsService.endSnapshot}).
\<close>

type_synonym shard_results = "index_id \<times> shard_id \<Rightarrow> shard_generation option"

text \<open>
  The request carries the shard generations that the entry of the snapshot holds as
  @{text SUCCESS} when the master starts the finalization
  (@{text "SnapshotsServiceUtils.buildGenerations"}, @{text "SnapshotsService.java:2383"}).
\<close>

datatype finalize_request = Finalize_start snapshot_id generation shard_results

text \<open>
  The result of a finalization. @{text Finalize_done} carries the new safe generation and is
  reported when the new root is committed, before the cleanup runs. @{text Finalize_failed} is not
  taken. It is possibly ambiguous, since the root
  blob may have landed before the failure (FN-G3): a failed finalize does not say that the
  repository is unchanged.
\<close>

datatype finalize_response = Finalize_done snapshot_id generation | Finalize_failed snapshot_id

subsection \<open>The finalizer and the removal of blobs\<close>

text \<open>
  The list of blobs that the tail of a finalize removes
  (@{text "BlobStoreRepository.cleanupOldMetadata"}): the root @{text "index-<generation>"} blobs
  of old generations and the shard generation blobs that the new data replaced. The finalizer fixes
  the list at the step where its new root is committed and emits it. The tail itself, which removes
  the blobs one task at a time and outlives the finalize, belongs to the removal component.
\<close>

datatype cleanup_request = Cleanup_list "blob_name set"

subsection \<open>The root protocol\<close>

text \<open>
  The request to write the next root generation, from the finalizer, a delete, a clone or a cleanup
  (@{text "BlobStoreRepository.writeIndexGen"}): the new repository data and the generation that the
  caller expects to be the safe one.
\<close>

datatype root_write_request = Write_index_gen repository_data generation

text \<open>
  The result of a root write. @{text Published} carries the new safe generation.
  @{text Publish_failed} is not taken. It is possibly ambiguous, since the root blob @{text "index-<new generation>"} may have been written
  before the failure (RP): a caller that sees it must not assume the repository is unchanged.
\<close>

datatype root_write_result = Published generation | Publish_failed

subsection \<open>Snapshots in progress and delete\<close>

text \<open>
  Start of a delete of a set of snapshots, with the expected root generation
  (@{text SnapshotsService.deleteSnapshotsFromRepository}).
\<close>

datatype delete_request = Delete_start "snapshot_id set" generation

text \<open>
  The result of a delete. @{text Delete_done} is reported after the new root is committed, before
  the removals run, and carries what the Java's response carries
  (@{text "l.onResponse(newRepositoryData)"}) and the master reads: the new safe generation and
  the shard generations of the new repository data, for each shard the generation of its shard
  generation blob, @{const New_shard_generation} for a shard with none. @{text Delete_failed} is
  not taken. Like a failed finalize it is possibly ambiguous when it follows the root write.
\<close>

datatype delete_response =
    Delete_done generation "index_id \<times> shard_id \<Rightarrow> shard_generation"
  | Delete_failed

text \<open>
  The list of blobs that the tail of a delete removes
  (@{text "SnapshotsDeletion.cleanupUnlinkedRootAndIndicesBlobs"} and
  @{text cleanupUnlinkedShardLevelBlobs}), fixed when the delete's new root is committed and
  emitted by the delete after it reports done. The blobs are removed one by one. The index
  containers are dropped whole: the tail lists each container when it reaches it and deletes what
  it finds, so the list names the index, not the blobs. The tail itself belongs to the removal
  component, as for a finalize.
\<close>

datatype delete_cleanup_request = Delete_cleanup_list "blob_name set" "index_id set"

subsection \<open>Restore and snapshots in progress\<close>

text \<open>
  The marker that a restore sets in cluster state when it starts using a snapshot, and clears when
  it finishes (@{text RestoreInProgress}). Snapshots in progress reads it to refuse a delete of a
  snapshot that is in use.
\<close>

datatype restore_marker = Restore_in_use snapshot_id | Restore_finish snapshot_id

subsection \<open>Cluster-state tasks\<close>

text \<open>
  The result of a cluster-state task as the submitter sees it. @{text Task_failed} is a task whose
  precondition did not hold: the state is unchanged. @{text Task_ambiguous} is
  @{text FailedToCommitClusterStateException} or @{text NotMasterException}: the update may still
  take effect, and it always accompanies a master change. The model takes only
  @{text Task_applied}.
\<close>

datatype task_result = Task_applied | Task_failed | Task_ambiguous

end
