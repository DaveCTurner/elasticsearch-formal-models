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
  @{text Shard_failed} is @{text FAILED}: the data node reported a failure. The Java status holds the
  generation the shard snapshot started from (what @{text notifyUnsuccessfulSnapshotShard} sends), but
  nothing reads it afterwards: the master hands the shard over at the report with the generation the
  @{text INIT} status held, the finalization records no generation for a failed shard and the
  in-flight generations count only successes. The model leaves it out. @{text Shard_missing} is
  @{text MISSING}: the index or the shard is gone. Both are terminal and have no result.
  @{text ABORTED} is not a status of its own: an active shard of an aborted entry stays @{text Shard_init}
  and the entry carries the flag @{text aborted} (the Java's entry state @{text ABORTED}), because
  the master treats an aborted shard exactly as an @{text INIT} one (a success or a failure report
  is applied the same way) and the data node's stopping is among the outcomes of its record.
  @{text WAITING} and @{text PAUSED_FOR_NODE_REMOVAL} are not modelled.
\<close>

datatype shard_snapshot_status =
    Shard_queued
  | Shard_init shard_generation
  | Shard_success shard_generation
  | Shard_failed
  | Shard_missing

end
