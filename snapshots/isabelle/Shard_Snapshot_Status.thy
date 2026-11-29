theory Shard_Snapshot_Status
  imports Identifiers
begin

section \<open>The status of a shard snapshot, common to the master and the data node\<close>

text \<open>
  One datatype for the Java's per-shard state of a snapshot, shared by the components that speak of it.
  The snapshots-in-progress machine keeps one status per shard of each entry. The data node sees the
  same status in state @{text INIT}: the master hands it the shard generation to start from, and the
  data node's report becomes the status @{text SUCCESS}. Components never import components, so the
  type lives here, in a base theory that both may import.
\<close>

text \<open>
  The status of one shard snapshot (@{text SnapshotsInProgress.ShardSnapshotStatus}). @{text
  Shard_queued} is @{text QUEUED}: the shard snapshot waits for an earlier one of the same shard
  or for an executing delete, and has no generation. @{text Shard_init} is @{text INIT}: it holds
  the shard generation the data node starts from. @{text Shard_success} is @{text SUCCESS}: it
  holds the shard generation the data node reported. The node is left out (no event carries one).
  @{text FAILED}, @{text ABORTED}, @{text MISSING}, @{text WAITING} and
  @{text PAUSED_FOR_NODE_REMOVAL} are not modelled.
\<close>

datatype shard_snapshot_status = Shard_queued | Shard_init shard_generation | Shard_success shard_generation

end
