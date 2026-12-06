# Plan: recorded paths, and no persisted disk in the restart contract

Working plan for the `Java/` model of `isabelle/cluster-coordination`. Read `isabelle/CLAUDE.md` first (jEdit MCP
workflow, formatter, naming). Stages are done one at a time, each by one agent, because they share one jEdit instance
and the same theory files. Every stage ends with the whole session green and committed.

## Where the model is now (all committed)

* Lifecycle: `Never_Started | Started node_paths node_memory_state | Starting node_paths nat | Decommissioned`
  (`Node_State`). A start is two steps: `java_to_starting` (bumps the ephemeral ID, makes the node `Starting`, drops its
  in-memory state; `java_memory` of a `Starting` node is `memory_of_disk Coordinating_Only` of the persisted disk) and
  `java_finish_start` (`Starting -> Started`, takes the ID that `Starting` holds). A start with nothing to write
  (`new_role = Coordinating_Only`, or a node that has never started) is both steps in one: `java_call (Java_GatewayMetaState_start ...)`.
  A start that writes goes through `Java_Writer_prepareCommit` (= `java_to_starting`), `Java_Writer_completeCommit`
  (one path per step) and the last step uses `java_completed` (= `java_finish_start` for a start, else the call).
* A node that is not `Started` is not running: `java_put` and `java_persist` check `java_running`.
* `java_set` and `java_start` write no path. Paths are written only by `Java_Writer_completeCommit`, one at a time.
* The restart carries the disk it read in the action. Caller contract `restart_contract`: the read is a best copy
  (`load_best_on_disk_state`) and some path holds the persisted disk exactly (`restart_paths_ok`). `start_target`
  (`ahead_ok` of the persisted disk, or the empty disk for a node with nothing) is what later steps and the
  simulations use (`action_contract` of a start).
* The "persisted disk" is the field `paths_persisted` (`java_disk`). For a master-eligible node it equals
  `disk_of memory` (link clause); for a data node it is the disk the worker has completed; for a coordinating-only node
  it is the disk it read at startup.

## Target semantics (decided with the user)

1. While a node runs, the persisted state is in memory (`CoordinationState.PersistedState`); "persisted disk" hides
   that. At startup the memory is gone and only the paths remain. A restart must not lose what the node persisted.
2. Every path that was active in the last run holds a copy not below what the node persisted (writes go to all
   active paths in turn; a failed write leaves some ahead; the writer is then poisoned). So the contract is: *the
   restart's path set contains at least one path of the last successful start* (the **recorded set**). It is weaker
   than today's "some path holds the exact persisted disk".
3. A node that is not master-eligible may have persisted things in memory that it never wrote (terms, votes), but
   those do not count (votes only count from master-eligible nodes). A start that writes nothing (coordinating-only)
   makes nothing new durable, so it must not move the persisted disk or the abstract node, and must not change the
   recorded set.
4. The persisted disk is eventually *derived* from non-ghost state (greatest lower bound over the recorded paths: the
   state every legal restart is guaranteed to read at least), subject to proved invariants. No ghost fields in the model.

## Stages

### S1. A start that writes nothing is a stutter (persisted disk and abstract node unchanged)

Semantics: for `new_role = Coordinating_Only` the node gets `memory_of_disk role D` (D = the disk that was read, with
`startup_persisted = Some (D term, D position)`), but `paths_persisted` stays what it was and the abstract node does not move.
Consequences to carry through:

* `Node_State`: `java_finish_start` passes `java_disk state node` (not `D`) as the persisted disk to `java_start` when
  the role is `Coordinating_Only`. `unstarted_disk` needs `disk_value = initial_value` (not `undefined`), because a
  never-started coordinating-only node keeps it as its persisted disk and `values_published` needs it held.
* `Link.disk_link`, coordinating-only clause, `Some (startup_term, startup_position)`: replace the equalities
  `startup = disk` and `disk = abstract (term, tip)` by inequalities that say the startup state is ahead of the persisted
  disk: `disk_term disk <= startup_term`, `normalized (disk_position disk) <= normalized startup_position`,
  `position_term startup_position <= startup_term`; keep `disk_catch_up` for the disk.
  Fix every proof that unfolds `disk_link` (Link: frame lemma `disk_link_memory_update`; Disk ~26; Publish_Response_Commit 9;
  Publish_Request; Election; Client_Value; Copies).
* `Simulation/Disk.thy`, `simulate_restart_reads`: roles other than `Coordinating_Only` as now; `Coordinating_Only` is a
  stutter (abstract unchanged), proved from the old node's `disk_catch_up` (the proof already derives `cu_persisted`) and
  `start_target`. `linked_to_starting` (Link) and the `prepare` simulation in `Refinement` read the node's own persisted
  disk as a coordinating-only start, so they become stutters too.
* The first commit of a coordinating-only node (`handleCommit` with `startup_persisted = Some`, writes `replaced_disk`):
  the persisted disk becomes the replaced disk (term/position of the startup state, stale configs). Its simulation
  (`Publish_Response_Commit`, `simulate_handle_commit`) currently stutters because the abstract node equals the startup
  state. It now has to move the abstract node by silent catch-up transitions (the restart machinery: `restart_catch_up`,
  `catch_up_via`, ...) to make `disk_catch_up` hold for the replaced disk. The replaced disk is `ahead_ok` of the persisted
  disk by the stale kind of `ahead_base` (needs `published_position` of the startup position and the inequalities above).
  Thread the facts the simulation locale lacks from `copies_ok` (see how `simulate_plain_call` is called from
  `Refinement`), e.g. as extra assumptions of the simulation lemma.
* `Copies`: `copies_ok_start` (non-writing start: `next_disk = java_disk state node`), `copies_ok_commit` coordinating part
  (the replaced disk is a `stale_step` from the persisted disk), `target_commit_any`, `copies_ok_to_starting`.
* `Client/Values`: `values_published_start_reads`.

Acceptance: whole session green (every theory individually, see Rules), formatter clean, comments in `Model`, `Node_State`,
`Link` (`disk_link` text) and README updated, no `sorry`.

### S2. Recorded set, the new contract, the invariant

* `Base`: add `paths_recorded :: "data_path set"` to `node_paths`. Initially `{}`.
* Update rule: `java_finish_start` sets `paths_recorded := paths` when the role is not `Coordinating_Only` (a start that
  writes completed; also the first start of a never-started master-eligible/data node, which writes nothing but holds the
  empty disk on every path), and leaves it alone otherwise. The last step of any write (the `java_completed` branch of
  `Java_Writer_completeCommit`) also sets `paths_recorded := java_active` (needed for the coordinating-only replacement,
  which writes the node's active paths, which need not be the recorded ones). The user's view is "update when the
  startup write completes"; the extra rule is required for soundness (explained in the S1 notes: after the replacement the
  persisted disk is ahead of what the old recorded paths hold). Document this.
* `Data_Paths`: `restart_paths_ok recorded paths` := `recorded = {} \/ recorded Int paths <> {}`; `restart_contract` loses its
  mention of the persisted disk.
* Invariant `recorded_ok` (add to `copies_ok` or `java_invariants`): for every started node and every `p` in `paths_recorded`,
  either the copy on `p` is not below the persisted disk (rank, and term not lower) or `p` holds nothing and the persisted
  disk is the empty disk. Preserved by: each `Java_Writer_completeCommit` step, `java_set`, failed writes, `java_to_starting`,
  `java_finish_start`, decommission. Needs a lemma that every `ahead_any persisted copy` ranks at least `persisted`
  (check each kind of `ahead_base`; the stale kind needs `normalized` positions and the flags key).
* Reprove `restart_paths_ok_read` (`ahead_ok` of the persisted disk for any set meeting the recorded paths) and
  `start_target_of_restart_contract`.

Acceptance as S1. Update README and the comments describing the contract.

### S3. Derive the persisted disk (remove `paths_persisted`)

Replace the stored persisted disk by the greatest lower bound over the recorded paths' copies (rank and term minimum; a
relation `persisted_of`, since equal-rank copies can differ in value). Running master: equals `disk_of memory`. Running data
node: the disk the worker has completed. `Starting`: the same derivation; a failed start that writes the disk it read onto
every recorded path makes the bound rise, and that `completeCommit` step must then be simulated as a silent catch-up of the
abstract node. Prove the invariants that justify the derivation; no ghost field. Rename what is left (e.g. data-node
completed disk) so that nothing is called "persisted". This is the largest stage. If after a serious attempt the link
cannot be stated without a stored or ghost disk, STOP: leave the tree green at the S2 state, and report precisely what
blocks it. Do not force it.

## Rules for every stage

* One agent at a time on the jEdit session. Follow `isabelle/CLAUDE.md`: `list_theories`, `reload_theory` after any
  on-disk edit, `check` per theory.
* **Check every theory individually.** A failed lemma does NOT make dependent theories fail (jEdit recovers), so checking only
  the top-level theories proves nothing. Before every commit, `check` each theory in `ROOT` against its current revision and read
  the diagnostics. A lemma with several goals proved by `by (cases ...) (simp_all)` only case-splits the first goal; there is no
  `all` method here; use a `shows` conjunction or separate lemmas.
* Format changed theories (`python3 -I isabelle/scripts/format_isabelle.py <file>`), `reload_theory`, recheck.
* Keep the tree green at each commit. If a sub-step cannot be finished, revert to the last green commit.
* **Commits**: after each green sub-step, more often if a natural checkpoint appears. Subject starts with the stage and
  sub-step id, e.g. `MDP S1.2: Relax disk_link for a coordinating-only start`. **No `Co-Authored-By` trailer or any attribution
  line.** Stage only the files you changed (`git add <files>`), never `git add -A` (the untracked `REPORT_copies_ok.md` is not
  part of this work). Never push.
* Update the doc comments that describe what you changed (`Model`, `Node_State`, `Link`, `Data_Paths`, `Caller_Contract`, README).
* No `sorry`, no `quick_and_dirty`. Fidelity to the Java code is a requirement: say so in the report where the model diverges.
* Report: what changed, commits, anything unproved or surprising, and the check results per theory.

## Decisions after S2 (from the user)

* Store the write target with the pending write (the Java `Writer` holds the state it is writing; this is not a ghost
  disk and not the persisted disk). The completeCommit steps write the stored target and no longer recompute it.
* The last write step must not rely on a precondition that "every active path has been written". Prove, as an invariant of
  all reachable states, that the paths of a pending write that are no longer remaining hold the stored target, so that at the
  last step every path of the write holds it. With that, the last step sets `recorded := writer_paths` (= the active paths for
  an ordinary write, the paths of the start for a start); S2's workaround rule (`insert path {p in active | copy p = target}`)
  goes away.
* `paths /= {}` is an explicit precondition of a start (caller contract).
* S3 is split into sessions: (A) stored target, progress invariant, simplified last-step rule, `paths /= {}`;
  (B) S3.1: the invariant that the persisted disk is the greatest lower bound over the recorded copies, for started
  nodes that are not Coordinating_Only (stale ties: canonical value; coherence for non-stale copies); (C..) S3.2: replace the stored persisted
  disk by the derivation (running master: `disk_of memory`; data node and Starting: derived), the rise of the derived disk at a
  completeCommit step of a Starting or coordinating-only node is simulated as a silent catch-up.
