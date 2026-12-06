# Cluster coordination working model

The `Elasticsearch_Cluster_Coordination` session covers cluster coordination and client
linearizability. See the [shared Isabelle guide](../CLAUDE.md) for theory development through
the jEdit MCP server and verification in jEdit.

`Java/Model` gives each started node a set of data paths. A call that writes the persisted state of
a node to its paths is made of steps, as `Writer.commit` is. That is a call of a master-eligible node that writes its
persisted state, the first commit of a coordinating-only node (which replaces its persisted state), the start of a node that is not
coordinating-only (which writes the state that it read to the paths that it starts with), and the writes of the worker
of a data node (`Java_AsyncPersistedState_doRun_setCurrentTerm` and `Java_AsyncPersistedState_doRun_setLastAcceptedState`) that change its persisted state. The worker does not hold the mutex,
so the node's other calls go on while it writes; the other writers do hold it. The steps: `Java_Writer_prepareCommit` starts it,
`Java_Writer_completeCommit` writes one of the paths that the write has still to reach (in any order), and the call
returns when it has written the last one, as `Writer.commit` does when it has completed the commit on every path.
The paths of a write are never empty (`paths /= {}` is a precondition of a start in the caller contract, `restart_contract`, which both
the first step of a start and a start in one step must meet; any other write has the node's active paths, of which there is at
least one, `recorded_ok`), so the first step has no case for a write with nothing to write.
The node keeps those remaining paths (`java_remaining`), which start as its active paths, and the persisted state that the write is making
(`java_target`, stored with the pending call in `paths_pending`: the state that the Java `Writer` holds while it writes). The first
step computes it, every `completeCommit` step writes that stored persisted state to its path, and the last step persists it. It is the persisted state that the call
returns, which the link needs, and `writer_target_ok` (`Java/Caller_Contract`, preserved by `writer_target_ok_call` in `Java/Copies`) says so of every
reachable state. If the commit fails part way then `Java_Writer_completeCommit_fails`
marks the writer as failed, and it then writes nothing until the node restarts. The model assumes a
change to Elasticsearch for this, which the comment at `java_call` in `Java/Model` describes: today
the writer is replaced by a new one, which hides what the failed write left. A node whose write is
pending (and whose writer holds the mutex) does nothing else, apart from failing and restarting, and a node whose write has failed goes
on with the calls that do not write.
A restart (`Java_GatewayMetaState_start node role paths read_state`) is possible at any time,
whatever the node was doing: it drops any write in progress and reads the paths that it is given. The action carries the
`read_state` that was read, which the contract says is the best copy (`load_best_on_disk_state`). A coordinating-only node writes nothing to
its paths when it starts (until its first commit), so its start is a stutter of the persisted state: the node's in-memory state is the
`read_state` that it read (with `startup_persisted` remembering its term and position), but its persisted state (`paths_persisted_state`) and its abstract
node stay what they were, and the on-disk state that it read is only known to be ahead of the persisted one (`persisted_state_link`). Its first commit
replaces the persisted state by the state that it started with, and the abstract node catches up with it by silent transitions
(`simulate_handle_commit`), in the way that a restart catches up. Any other node that has started writes `read_state` back to every path one at a time, in the steps of a write
(`prepareCommit` with the paths that it starts with as those it has still to reach, `completeCommit`, and the call, which makes the node
start, returns after the last), so a start can fail part way and leave some paths written, and a restart that follows reads them.
The first step of such a start makes the node `Starting` (a `node_lifecycle` state, next to `Started`): the process has restarted, so its
in-memory state is gone, and the lifecycle state keeps only the paths, the persisted state of the previous incarnation and the node's
new ephemeral ID, which this first step bumps (Java makes it before anything is written; a start that interrupts another bumps it again). A
start that has nothing to write is the same two steps (`java_to_starting`, then `java_finish_start`) one straight after the other. A node that is starting up is not running (`java_running`): none of its calls does anything (`java_put` and `java_persist`
reject them), because the transport does not deliver to it and the `Coordinator` has not started. It becomes `Started`, with the in-memory
state that it read and its next ephemeral ID, when the last path has been written, and stays `Starting` if a write fails, until a restart.
`java_memory` of a `Starting` node is that of a coordinating-only node that has read its persisted state, which is what the link to the
abstract model needs of it (`linked_to_starting`). The persisted state of a node that is running and master-eligible is the one in its memory
(`persisted_state_of memory`, the `PersistedState` of `CoordinationState`), which is what `java_persisted_state` reads for it, and that of a node that is
running with role `Data_Only` is the one in the memory of its `AsyncPersistedState` delegate (`completed_persisted_state`); the stored field
`paths_persisted_state` is read for every other node, and is copied from the memory when a running master-eligible or data node starts up again
(`java_to_starting`). `java_start` stores the persisted state it is given only for a coordinating-only node; for a master-eligible or data node the stored field is
the empty persisted state until the node stops, since the started node's persisted state lives only in its memory.
The set of paths can change at a restart. It also catches the current term up to the greatest that any path holds, where
Elasticsearch today throws a `CorruptStateException` (a change to `loadBestOnDiskState`, described at
`restart_read`). A path can hold a copy that is ahead of the node's persisted state, if a write of the node left it: a vote, the
acceptance of a sent publish request, the application of a sent commit, bootstrapping, or, for a node that is not
master-eligible, a stale state that differs only in the position and the value
(`ahead_base`): the stale state that a worker or a coordinating-only node writes can reach some paths and not others.
The accepted publication may be of a term before the node's current term: in the abstract model,
accepting and responding to a publication are separate steps (`accept` and `respond` in `Abstract/State`), because a
write can reach the disk without anyone seeing it, and be read back after the node has moved on to a later term. The
abstract node then catches up with it (`catch_up_via`, `catch_up_lower` and `catch_up_commit` in
`Java/Simulation/Disk`). The abstract `apply_commit` is allowed when the accepted tip is from an earlier term than the
current one, for the same reason.

The contract of a restart is what the operator chooses: the paths that it is given include at least one data path, and at least one
of the node's *recorded paths* (`restart_paths_ok`), or the node has recorded none, and the on-disk state is what was read from them
(`restart_contract`), which only the first step of the start must meet. The recorded paths (`paths_recorded` in
`node_paths`, `java_recorded`) are the paths that held the node's persisted state when its last write completed: the last step of a write
(`completeCommit` of the last remaining path) sets them to the paths of the write (`writer_paths`: the active paths, or the paths that a
start is given). Every one of them holds the target by then, which is an invariant of every reachable state rather than a condition of the
step (`writer_progress_ok`, preserved by `writer_progress_ok_call`: the paths of a write that are not remaining hold its target, and the
remaining ones are among the paths of the write). A start that writes nothing and has
never started records the paths that it is given (which hold nothing, with the empty persisted state), and a coordinating-only
start keeps them. A recorded path holds a copy that is not below the persisted state (in rank and in term), or nothing if the persisted
on-disk state is the empty on-disk state (`recorded_holds`, `recorded_ok` in `Java/Data_Paths`, proved for every reachable state by
`recorded_ok_call` in `Java/Copies`, and in `java_invariants`), so a restart that meets the recorded paths reads an on-disk state that is
ahead of the persisted one (`restart_paths_ok_read`). That is weaker than asking for a path that holds the persisted state exactly. Every other fact about what the paths hold is proved. `copies_ok` in
`Java/Data_Paths` says that every copy on a path is earlier than the persisted state in the order of copies, or ahead of
it in one of the ways above (`ahead_any`, which allows any term, because a path that was left out keeps the term that
it had). `Java/Copies` shows that every call preserves it (`copies_ok_call`), from the link to the abstract state, the
values of the nodes (`Client/Values`) and `ahead_trans` in `Java/Link`: a legitimate step of the persisted state
(`persisted_state_step`: a write, or a stale step of a worker or of a coordinating-only node) keeps every legitimate copy
legitimate. `java_invariants` in `Java/Refinement` proves it together with the link and the values, because a restart is
simulated from `copies_ok`. `Java/Simulation/Disk` and `Java/Refinement` simulate everything else.

`Java/Persisted_State` proves, without changing the model, that the persisted state is derivable from the copies (a proof device: the Java
source has no recorded set and no derived persisted state). The definitions (`path_on_disk_state`, `on_disk_state_below`, `glb_of_paths`, `derived_persisted_state`, `glb_tie`) are in `Java/Data_Paths`, and the invariant `derived_ok` is
proved in `Java/Copies` (`derived_ok_call`, an assumption of the `copies_state` locale) and is a conjunct of `java_invariants`. For a node that is running with a role other than coordinating-only, in every reachable
state (`java_derived_ok`, `java_persisted_state_derived`): its recorded paths are its active paths; every active path that the pending write has
not reached (all of them, with no write pending) holds exactly the persisted state, or nothing when that is the empty on-disk state; and so the
persisted state is a greatest lower bound of the recorded copies (`persisted_state_derived`, `glb_of_paths`: below every one in rank and term,
and equal to the copy of some recorded path). The greatest lower bound is unique up to a tie: `glb_tie` shows that two of them agree in
rank, term, configurations and position, and are equal unless the persisted state is stale, where only `on_disk_value`
can differ (`derived_persisted_state` picks one). `stale_tie` (`Java/Data_Paths`) names this relation; the invariant `stale_copies_ok` (every stale copy on any path claims a position and value and is well-formed; proved by `stale_copies_ok_call` in `Java/Copies`, a conjunct of `java_invariants`) makes any two greatest lower bounds a stale tie (`glb_stale_tie`), and `ahead_any`, `ahead_ok`, `persisted_state_step`, `start_target` and `recorded_holds` do not distinguish the members of a tie (`ahead_base_stale_tie` and the lemmas after it); `java_derived_persisted_state_tie` says that the derived persisted state and the persisted state are a stale tie. For the other started nodes (starting up, or coordinating-only) the persisted
persisted state is only a lower bound of the recorded copies (`derived_not_below`); the derived persisted state is the target of the pending write when the write
has reached every recorded path (`java_derived_covered`). The same, as a term and a position only, is `node_guarantee` (`guarantee_of_paths`: the least term and the least position of the recorded copies):
it is never below the persisted state (`java_guarantee_not_below`), equals it for a running node that is not coordinating-only (`java_guarantee_running`), and is strictly above it in a component
exactly when every recorded copy is strictly above in that component (`java_guarantee_holder`), which happens only for a starting node or a running coordinating-only node (`java_guarantee_gap_node`).
The definitions of the guarantee (`guarantee_term`, `guarantee_position`, `guarantee_of_paths`, `guarantee_state`, `node_guarantee`, `node_guarantee_state`, with `no_on_disk_state`, `path_on_disk_state` and their spec lemmas) are in `Java/Node_State`, so that `lifecycle_to_starting` can use them. The state that a replacement of the stored persisted state by the guarantee would use is `node_guarantee_state` (`guarantee_state`: a copy of least rank on the recorded paths, with the least term): it is `ahead_ok` of the
persisted state, a lower bound of the recorded copies in rank and term, and has the term and position of `node_guarantee` (`java_guarantee_state`). A term and a position alone would not do, because the
persisted state must stay a lower bound of the recorded copies in the full order of copies (`PLAN_recorded_paths.md`, E4a).

The guarantee is bounded and does not fall (`Java/Copies`, `Java/Persisted_State`). Two invariants, conjuncts of `java_invariants` (assumptions `meets` and `bounded` of the `copies_state_bounds` locale, which extends `copies_state`; `recorded_meets_ok_call`, `copies_bounded_ok_call`; exported as `java_recorded_meets_ok`, `java_copies_bounded_ok`): `recorded_meets_ok` says that for a started node the recorded paths are empty or meet its active paths, and that while it has a write pending they are empty or meet the paths of the write (`writer_paths`); `copies_bounded_ok` says that a pending write is a start exactly when the node is not running, that the copies on the paths of a pending write are at most its target in term and position (`store_bounded`), and that the copies on the active paths of a running coordinating-only node that still has `startup_persisted = Some` are at most the startup term and position. The bound is on the active paths and the paths of the write, not on every path: a path that was removed can hold any term. From them: the guarantee is at most the target of a pending write (`java_guarantee_below_target`) and at most the startup term and position of a running coordinating-only node (`java_guarantee_below_startup`); for a running node with another role it is its persisted state (`java_guarantee_running`). The guarantee of a node that is started before and after a call that the caller contract allows is not below what it was, in term and in position (`java_node_guarantee_mono`, from `node_guarantee_mono_call`; the components are compared separately, `pair_below`). A start that meets the contract of a restart reads a state that is `ahead_ok` of `node_guarantee_state`, as well as of the persisted state (`java_restart_reads_guarantee`): the guarantee state is `ahead_ok` of the persisted state, so every copy that is legitimate for the persisted state is legitimate for it (`ahead_trans`), and `restart_paths_ok_read` applies to it.

The stored persisted state of a node that reads it (`stored_node`: starting up, or running as a coordinating-only node; a running master-eligible or data node persists in memory) follows the guarantee. Every step of a write that is not the last (`Java_Writer_completeCommit` in `Java/Model`) writes one path and then replaces the stored persisted state of such a node by `node_guarantee_state` of the copies after the write (`java_with_guarantee` in `Java/Data_Paths`, `java_with_stored` in `Java/Node_State`: `guarantee_state` of the recorded paths); for any other node it changes nothing. The last step needs no update (every path of the write holds the target and the paths of the write become the recorded paths, so for a coordinating-only node the target is the guarantee, and a start finishes as a node that stores nothing); `java_set` and `java_start` keep the stored field; the first step of a start does not: `lifecycle_to_starting` stores `guarantee_state` of the copies and the recorded paths of the node that it makes starting up (a function of the paths record), and a start that writes nothing follows it with the same update, so both are the step that keeps the stored field followed by `java_with_guarantee` (`java_to_starting_eq`, `java_finish_start_to_starting` in `Java/Data_Paths`; `java_to_starting_keep` is the step that keeps it). The persisted state of the node then rises from what it was (`java_persisted_state` of the running node) to `node_guarantee_state`, which is `ahead_ok` of it and, for a start that reads, not ahead of what the restart reads (`guarantee_ahead_ok`, `guarantee_ahead_holds`, `java_guarantee_ahead`); the abstract node catches up silently (`simulate_restart_node`, and the prepare step in `simulate_call`, from `simulate_stored_rise`). This is bookkeeping of the model for what the paths guarantee a restart: the in-memory state of a running node does not change (the in-memory state of a starting node is built from the stored one, `java_memory`), and nothing in Java changes. The new state is `ahead_ok` of the old one (`mid_guarantee`, `more_ahead` in `Java/Copies`: the target is `ahead_ok` of the persisted state, the copies stay legitimate, and `guarantee_state_props` applies to the copies after the write), so a replacement is a step that the persisted state of a node can take: every copy stays legitimate (`ahead_trans`, `copies_ok_with_stored`), `recorded_ok` and the contract of a restart are kept (`recorded_ok_with_stored`), the persisted state does not go down (`lifecycle_mono_more_guarantee`, hence `messages_bounded_ok`), the values stay published (`values_published_with_stored`, `held_pair_ahead_ok` in `Client/Values`), and the invariants that do not read the stored field are unaffected. One new invariant is needed, a conjunct of `java_invariants` and an assumption of `copies_state` (`pending_shape_ok`, `pending_shape_ok_call`, `coord_write_commit`): a write is pending at a node that is not running exactly when it is a start, and the write that a running coordinating-only node that has not failed is making is its first commit (`handleCommit` of a node that still remembers its startup state, with the accepted position). It makes the persisted state that the pending write returns independent of the stored field, so that raising the stored field while the write is pending keeps `writer_target_ok`. The abstract node catches up with the raised state by silent transitions, as with a restart that reads it (`simulate_stored_rise` in `Java/Simulation/Disk`, from `restart_catch_up_started`; used in `simulate_call` in `Java/Refinement`, with the facts of `more_rise_bounds` (`more_rise_bounds_holds`): the guarantee is `ahead_ok` of the persisted state and, for a running coordinating-only node, at most the state that it started with, so the in-memory state is not behind the stored one, `persisted_state_link`). Finally `java_stored_guarantee_state` (`Java/Persisted_State`, by induction over the reachable states with `java_stored_guarantee_step`, not a conjunct of `java_invariants`): for every reachable state and every node that reads the stored persisted state (`stored_node`), `java_persisted_state state node = node_guarantee_state state node`, an equality of states; `java_stored_guarantee` (term and position equal those of `node_guarantee`) is its corollary, and with `java_guarantee_running` the term and position of the persisted state of every started node are the guarantee. The step: every step that makes a node read the stored state or changes what its recorded paths guarantee stores the guarantee state (`lifecycle_to_starting`, `java_with_guarantee`); the last step of a write stores the target, which every path of the write holds, so the guarantee state is the target (`guarantee_state_const`).

The in-memory state of a node has a field `completed_persisted_state` (`Java/Base`, group `AsyncPersistedState of a data node`): the persisted state that the worker
of an `AsyncPersistedState` has completed, which is the in-memory `currentTerm` and `lastAcceptedState` of the `LucenePersistedState` that it wraps (assigned only after a write succeeded).
It is `Some` of the on-disk state that the node read when it started for a node with role `Data_Only`, and `None` otherwise, and the last step of each write of the worker sets it to the
persisted state that was written. The invariant `completed_ok` (`Java/Copies`; `completed_ok_call`, an assumption of the `copies_state` locale, a conjunct of `java_invariants`, exported as `java_completed_ok`) says that,
for a node that is running, the field is `Some` if its role is `Data_Only` and `None` otherwise. `java_persisted_state` of a running data node reads the field (`running_persisted_state`, `Java/Node_State`)
and not the stored `paths_persisted_state`, which `java_set` and `java_with_persisted_state` leave alone for it.

The invariant `nonstale_agree_ok` (`Java/Copies`; `nonstale_agree_ok_call`, an assumption `agree` of the `copies_state` locale, a conjunct of `java_invariants`, exported as `java_nonstale_agree_ok`) says that two copies on the paths of one node that are not stale and have the same rank (`on_disk_state_order`) and term have the same value, accepted configuration and committed configuration (`copies_agree`); equal term and position alone would be false, because a committed and an uncommitted copy at one position differ in the committed configuration. The persisted state agrees with every copy in the same way (`java_persisted_state_copy_agree`), from `copies_ok` alone.

The invariant `messages_bounded_ok` (`Java/Copies`; `messages_bounded_ok_call`, a conjunct of `java_invariants`, exported as `java_messages_bounded_ok`) says that what a node emitted under a master role is bounded by what it has persisted: every `Join_Msg` and every `Response_Msg` in `java_messages` that a node sent with the role `Master_Eligible` (`master_bound_of`; the vote carries the joined term and the node's last accepted position, the response carries the accepted position and its term) has a term and a position that are each at most the term and the position of `java_persisted_state` of the node (the accessor), for as long as the node is not decommissioned, whatever role it has been restarted into. Publish requests and commits are not bounded (a publish request carries a position that the leader has not accepted; a commit carries the position of a publication that a quorum accepted). It rests on the persisted state of a started node never going down in either component (`lifecycle_mono_call`: a write is an `ahead_ok` step, a restart reads a state that is `ahead_ok` of it by `start_target`) and on the persisted state of a master-eligible node being its in-memory state (`emitted_bound_call`).

The model's order of copies (`on_disk_state_order`) does not include the current term, which the restart
raises to the greatest on any path, uses the raw position (a position at term zero is always the zero position, as in Java: `setInitialState` asserts it
and the caller contract gives it, and `Java/Copies` derives it for the positions that a node holds), and prefers a committed copy among copies that tie on position.
That does not match `ON_DISK_STATE_ORDER` in Elasticsearch today, which compares the current term
and keeps the first path among ties (see the comment at `on_disk_state_order` in `Java/Base`).

Every definition that models a Java class or method links to it in a comment in `Java/Base` or `Java/Model`.

For `node_linkD`, append new conjuncts so existing positional references such as
`node_linkD(10)` still refer to the same facts. Splitting a link proof into
`memory_persisted_state_link` and `transient_link` can help keep automation bounded.
