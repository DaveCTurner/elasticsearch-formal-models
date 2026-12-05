# Cluster coordination working model

The `Elasticsearch_Cluster_Coordination` session covers cluster coordination and client
linearizability. See the [shared Isabelle guide](../CLAUDE.md) for theory development through
the jEdit MCP server and verification in jEdit.

`Java/Model` gives each started node a set of data paths. A call that writes the persisted state of
a node to its paths is made of steps, as `Writer.commit` is. That is a call of a master-eligible node that writes its
persisted state, the first commit of a coordinating-only node (which replaces its disk), and the writes of the worker
of a data node (`Java_Persist_Term` and `Java_Persist_State`) that change its disk. The worker does not hold the mutex,
so the node's other calls go on while it writes; the other writers do hold it. The steps: `Java_Prepare_Commit` starts it,
`Java_Complete_Commit` writes one of the paths that the write has still to reach (in any order), and the call
returns when it has written the last one, as `Writer.commit` does when it has completed the commit on every path.
The node keeps those remaining paths (`java_remaining`), which start as its active paths. If the commit fails part way then `Java_Fail_Commit`
marks the writer as failed, and it then writes nothing until the node restarts. The model assumes a
change to Elasticsearch for this, which the comment at `java_call` in `Java/Model` describes: today
the writer is replaced by a new one, which hides what the failed write left. A node whose write is
pending (and whose writer holds the mutex) does nothing else, apart from failing and restarting, and a node whose write has failed goes
on with the calls that do not write. A restart (`Java_Restart node role paths`) is possible at any time,
whatever the node was doing: it drops any write in progress, reads the paths that it is given, keeps
the best copy (`restart_read`) and writes it back to every one of them, so the set of paths can
change at a restart. It also catches the current term up to the greatest that any path holds, where
Elasticsearch today throws a `CorruptStateException` (a change to `loadBestOnDiskState`, described at
`restart_read`). A path can hold a copy that is ahead of the node's acknowledged disk, if a write of the node left it: a vote, the
acceptance of a sent publish request, the application of a sent commit, bootstrapping, or, for a node that is not
master-eligible, a stale state that differs only in the value or in the version of a position at term zero
(`ahead_base`): the stale state that a worker or a coordinating-only node writes can reach some paths and not others.
The accepted publication may be of a term before the node's current term: in the abstract model,
accepting and responding to a publication are separate steps (`accept` and `respond` in `Abstract/State`), because a
write can reach the disk without anyone seeing it, and be read back after the node has moved on to a later term. The
abstract node then catches up with it (`catch_up_via`, `catch_up_lower` and `catch_up_commit` in
`Java/Simulation/Disk`). The abstract `apply_commit` is allowed when the accepted tip is from an earlier term than the
current one, for the same reason.

The contract of a restart is what the operator chooses: the set of paths is finite, and some path that is given holds the
acknowledged disk (`restart_paths_ok`). Every other fact about what the paths hold is proved. `copies_ok` in
`Java/Model` says that every copy on a path is earlier than the acknowledged disk in the order of copies, or ahead of
it in one of the ways above (`ahead_any`, which allows any term, because a path that was left out keeps the term that
it had). `Java/Copies` shows that every call preserves it (`copies_ok_call`), from the link to the abstract state, the
values of the nodes (`Client/Values`) and `ahead_trans` in `Java/Link`: a legitimate step of the acknowledged disk
(`disk_step`: a write, or a stale step of a worker or of a coordinating-only node) keeps every legitimate copy
legitimate. `java_invariants` in `Java/Refinement` proves it together with the link and the values, because a restart is
simulated from `copies_ok`. `Java/Simulation/Disk` and `Java/Refinement` simulate everything else.

The model's order of copies (`disk_rank`) does not include the current term, which the restart
raises to the greatest on any path, uses the normalized position (a position at term zero is that of a node that has
accepted nothing), and prefers a committed copy among copies that tie on position.
That does not match `ON_DISK_STATE_ORDER` in Elasticsearch today, which compares the current term
and keeps the first path among ties (see the comment at `disk_rank` in `Java/Base`).

## Correspondence with the Java code

The model transcribes `CoordinationState` and the persisted-state classes of `server/.../gateway`. A reader
who knows the Java can use this table to find each piece of the model.

| Java | Model (`Java/`) |
| --- | --- |
| `CoordinationState` fields (`joinVotes`, `startedJoinSinceLastReboot`, `electionWon`, `lastPublishedVersion`, `lastPublishedConfiguration`, `publishVotes`) | the fields of `node_memory_state` (`join_votes`, ...), `Base` |
| `PersistedState` getters (`getCurrentTerm`, `getLastAcceptedState`) | `current_term`, `last_accepted_*` of `node_memory_state` |
| `setInitialState`, `handleStartJoin`, `handleJoin`, `handleClientValue`, `handlePublishRequest`, `handlePublishResponse`, `handleCommit` | `Java_Set_Initial_State`, `Java_Handle_Start_Join`, ..., `Java_Handle_Commit`, and their cases of `java_call` |
| `VotingConfiguration.hasQuorum`, `ElectionStrategy.isElectionQuorum` and `isPublishQuorum` | `has_quorum`, `java_is_election_quorum`, `java_is_publish_quorum` |
| `Join`, `PublishRequest`, `PublishResponse`, `ApplyCommitRequest` | `Join_Msg`, `Publish_Msg`, `Response_Msg`, `Commit_Msg` |
| `DiscoveryNode` ephemeral ID | `ephemeral_id`, `address` |
| `LucenePersistedState` (writes through on every set) | `java_put` for a `Master_Eligible` node, with the write made of the steps below |
| `AsyncPersistedState` (`newCurrentTermQueued`, `newStateQueued`, `doRun`) | `new_current_term_queued`, `new_state_queued`; `Java_Claim_Persist` is the `synchronized (mutex)` block of `doRun`, `Java_Persist_Term` and `Java_Persist_State` are its two writes; `Data_Only` role |
| `AsyncPersistedState.resetVotingConfiguration`, `STALE_STATE_CONFIGURATION` | `stale_config`: both configurations of the state that the worker writes |
| `CoordinatingOnlyPersistedState` (`startupTerm`, `stateForPersistence`, `markLastAcceptedStateAsCommitted`) | `startup_persisted`, `replaced_disk`, the `Java_Handle_Commit` case of `java_call`; `Coordinating_Only` role |
| `PersistedClusterStateService.OnDiskState` | `on_disk_state`; `NO_ON_DISK_STATE` is `no_on_disk_state` |
| one `Path` under `dataPaths` holding a Lucene index | `data_path`; what each holds is `paths_copies` (`path_store`) |
| `loadBestOnDiskState`, `ON_DISK_STATE_ORDER` | `load_best_on_disk_state`, `best_on_disk_state`, `on_disk_state_order` (see the differences below) |
| `Writer.commit` = `prepareCommit` on every path, then `completeCommit` on every path | `Java_Prepare_Commit`, then `Java_Complete_Commit` on each path of `paths_remaining`, in any order |
| the constructor of `LucenePersistedState` (`maybeWriteInitialState`) | `java_start`: a start writes what it read to every active path |

## What the model adds, and where it differs

These are the things in the model that Java does not have, or does differently. Each is also described where it is
defined.

* **Caller contract** (`caller_contract`, `action_contract`) holds the assertions that Java makes of its callers
  (`Coordinator`), such as that only a master-eligible node handles joins. `java_reachable` is the set of states
  reachable by a caller that respects it.
* **Lifecycle** (`node_lifecycle`, `Java_Decommission`, `Java_Restart`): the model's environment, which starts,
  restarts (possibly with different paths and role) and permanently removes nodes. Java has the process start.
* **Proof-only concepts**: `copies_ok`, `ahead_ok`, `ahead_any`, `ahead_base`, `disk_step`, `stale_step`,
  `published_pair`, `claim_pair` and `restart_paths_ok` describe what the paths can hold and are proved to hold in
  every reachable state (`Copies`), except `restart_paths_ok`, the contract of a restart.
* **Changes to Elasticsearch that the model assumes**, each commented where it is used:
  1. `Java_Fail_Commit`: a writer whose `completeCommit` failed stays failed until the node restarts. Today
     `getWriterSafe` replaces a closed writer.
  2. `load_best_on_disk_state` keeps the best copy and raises its current term to the greatest on any path, where
     Java throws a `CorruptStateException` ("inconsistent terms found").
  3. The order of copies ignores the current term, is over the normalized position, and prefers a committed copy
     among ties, which `ON_DISK_STATE_ORDER` does not (it keeps the first path among ties and has no
     committed-configuration key).
* **Abstractions**: cluster states are opaque (`cluster_state`); there is no cluster UUID, so the committed flag
  that `ON_DISK_STATE_ORDER` uses and the one that `CoordinatingOnlyPersistedState` sets have no counterpart;
  a failure to prepare a commit changes nothing on disk, so it is not a step; a node with no data paths
  (`InMemoryPersistedState`) is not modelled.

For `node_linkD`, append new conjuncts so existing positional references such as
`node_linkD(10)` still refer to the same facts. Splitting a link proof into
`persisted_link` and `transient_link` can help keep automation bounded.
