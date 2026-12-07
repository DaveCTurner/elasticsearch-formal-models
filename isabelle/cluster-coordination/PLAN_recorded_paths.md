# Plan: recorded paths, and no persisted state in the restart contract

**This file is now the history.** The current state and the remaining steps are in `PLAN.md`, and the standing rules for
agents are in `AGENT_RULES.md` (they supersede the section "Rules for every stage" below). Read a step's entry here only when you need
its final statements. The section "Where the model is now" is the model as it was at the start (it is out of date).

Working plan for the `Java/` model of `isabelle/cluster-coordination`. Read `isabelle/CLAUDE.md` first (jEdit MCP
workflow, formatter, naming). Stages are done one at a time, each by one agent, because they share one jEdit instance
and the same theory files. Every stage ends with the whole session green and committed.

## Where the model is now (all committed)

* Lifecycle: `Never_Started | Started node_paths node_memory_state | Starting node_paths nat | Decommissioned`
  (`Node_State`). A start is two steps: `java_to_starting` (bumps the ephemeral ID, makes the node `Starting`, drops its
  in-memory state; `java_memory` of a `Starting` node is `memory_of_persisted_state Coordinating_Only` of the persisted state) and
  `java_finish_start` (`Starting -> Started`, takes the ID that `Starting` holds). A start with nothing to write
  (`new_role = Coordinating_Only`, or a node that has never started) is both steps in one: `java_call (Java_GatewayMetaState_start ...)`.
  A start that writes goes through `Java_Writer_prepareCommit` (= `java_to_starting`), `Java_Writer_completeCommit`
  (one path per step) and the last step uses `java_completed` (= `java_finish_start` for a start, else the call).
* A node that is not `Started` is not running: `java_put` and `java_persist` check `java_running`.
* `java_set` and `java_start` write no path. Paths are written only by `Java_Writer_completeCommit`, one at a time.
* The restart carries the on-disk state it read in the action. Caller contract `restart_contract`: the read is a best copy
  (`load_best_on_disk_state`) and some path holds the persisted state exactly (`restart_paths_ok`). `start_target`
  (`ahead_ok` of the persisted state, or the empty persisted state for a node with nothing) is what later steps and the
  simulations use (`action_contract` of a start).
* The "persisted state" is the field `paths_persisted_state` (`java_persisted_state`). For a master-eligible node it equals
  `persisted_state_of memory` (link clause); for a data node it is the persisted state the worker has completed; for a coordinating-only node
  it is the on-disk state it read at startup.

## Target semantics (decided with the user)

1. While a node runs, the persisted state is in memory (`CoordinationState.PersistedState`); "persisted state" hides
   that. At startup the memory is gone and only the paths remain. A restart must not lose what the node persisted.
2. Every path that was active in the last run holds a copy not below what the node persisted (writes go to all
   active paths in turn; a failed write leaves some ahead; the writer is then poisoned). So the contract is: *the
   restart's path set contains at least one path of the last successful start* (the **recorded set**). It is weaker
   than today's "some path holds the exact persisted state".
3. A node that is not master-eligible may have persisted things in memory that it never wrote (terms, votes), but
   those do not count (votes only count from master-eligible nodes). A start that writes nothing (coordinating-only)
   makes nothing new durable, so it must not move the persisted state or the abstract node, and must not change the
   recorded set.
4. The persisted state is eventually *derived* from non-ghost state (greatest lower bound over the recorded paths: the
   state every legal restart is guaranteed to read at least), subject to proved invariants. No ghost fields in the model.

## Stages

### S1. A start that writes nothing is a stutter (persisted state and abstract node unchanged)

Semantics: for `new_role = Coordinating_Only` the node gets `memory_of_persisted_state role D` (D = the on-disk state that was read, with
`startup_persisted = Some (D term, D position)`), but `paths_persisted_state` stays what it was and the abstract node does not move.
Consequences to carry through:

* `Node_State`: `java_finish_start` passes `java_persisted_state state node` (not `D`) as the persisted state to `java_start` when
  the role is `Coordinating_Only`. `unstarted_persisted_state` needs `on_disk_value = initial_value` (not `undefined`), because a
  never-started coordinating-only node keeps it as its persisted state and `values_published` needs it held.
* `Link.persisted_state_link`, coordinating-only clause, `Some (startup_term, startup_position)`: replace the equalities
  `startup = read_state` and `persisted_state = abstract (term, tip)` by inequalities that say the startup state is ahead of the persisted
  persisted state: `on_disk_term persisted_state <= startup_term`, `normalized (on_disk_position persisted_state) <= normalized startup_position`,
  `position_term startup_position <= startup_term`; keep `persisted_state_catch_up` for the persisted state.
  Fix every proof that unfolds `persisted_state_link` (Link: frame lemma `persisted_state_link_memory_update`; Disk ~26; Publish_Response_Commit 9;
  Publish_Request; Election; Client_Value; Copies).
* `Simulation/Disk.thy`, `simulate_restart_reads`: roles other than `Coordinating_Only` as now; `Coordinating_Only` is a
  stutter (abstract unchanged), proved from the old node's `persisted_state_catch_up` (the proof already derives `cu_persisted_state`) and
  `start_target`. `linked_to_starting` (Link) and the `prepare` simulation in `Refinement` read the node's own persisted
  on-disk state as a coordinating-only start, so they become stutters too.
* The first commit of a coordinating-only node (`handleCommit` with `startup_persisted = Some`, writes `replaced_on_disk_state`):
  the persisted state becomes the replaced persisted state (term/position of the startup state, stale configs). Its simulation
  (`Publish_Response_Commit`, `simulate_handle_commit`) currently stutters because the abstract node equals the startup
  state. It now has to move the abstract node by silent catch-up transitions (the restart machinery: `restart_catch_up`,
  `catch_up_via`, ...) to make `persisted_state_catch_up` hold for the replaced persisted state. The replaced persisted state is `ahead_ok` of the persisted
  persisted state by the stale kind of `ahead_base` (needs `published_position` of the startup position and the inequalities above).
  Thread the facts the simulation locale lacks from `copies_ok` (see how `simulate_plain_call` is called from
  `Refinement`), e.g. as extra assumptions of the simulation lemma.
* `Copies`: `copies_ok_start` (non-writing start: `next_persisted_state = java_persisted_state state node`), `copies_ok_commit` coordinating part
  (the replaced persisted state is a `stale_step` from the persisted state), `target_commit_any`, `copies_ok_to_starting`.
* `Client/Values`: `values_published_start_reads`.

Acceptance: whole session green (every theory individually, see Rules), formatter clean, comments in `Model`, `Node_State`,
`Link` (`persisted_state_link` text) and README updated, no `sorry`.

### S2. Recorded set, the new contract, the invariant

* `Base`: add `paths_recorded :: "data_path set"` to `node_paths`. Initially `{}`.
* Update rule: `java_finish_start` sets `paths_recorded := paths` when the role is not `Coordinating_Only` (a start that
  writes completed; also the first start of a never-started master-eligible/data node, which writes nothing but holds the
  empty on-disk state on every path), and leaves it alone otherwise. The last step of any write (the `java_completed` branch of
  `Java_Writer_completeCommit`) also sets `paths_recorded := java_active` (needed for the coordinating-only replacement,
  which writes the node's active paths, which need not be the recorded ones). The user's view is "update when the
  startup write completes"; the extra rule is required for soundness (explained in the S1 notes: after the replacement the
  persisted state is ahead of what the old recorded paths hold). Document this.
* `Data_Paths`: `restart_paths_ok recorded paths` := `recorded = {} \/ recorded Int paths <> {}`; `restart_contract` loses its
  mention of the persisted state.
* Invariant `recorded_ok` (add to `copies_ok` or `java_invariants`): for every started node and every `p` in `paths_recorded`,
  either the copy on `p` is not below the persisted state (rank, and term not lower) or `p` holds nothing and the persisted
  on-disk state is the empty on-disk state. Preserved by: each `Java_Writer_completeCommit` step, `java_set`, failed writes, `java_to_starting`,
  `java_finish_start`, decommission. Needs a lemma that every `ahead_any persisted_state copy` ranks at least `persisted_state`
  (check each kind of `ahead_base`; the stale kind needs `normalized` positions and the flags key).
* Reprove `restart_paths_ok_read` (`ahead_ok` of the persisted state for any set meeting the recorded paths) and
  `start_target_of_restart_contract`.

Acceptance as S1. Update README and the comments describing the contract.

### S3. Derive the persisted state (remove `paths_persisted_state`)

Replace the stored persisted state by the greatest lower bound over the recorded paths' copies (rank and term minimum; a
relation `persisted_state_of`, since equal-rank copies can differ in value). Running master: equals `persisted_state_of memory`. Running data
node: the persisted state the worker has completed. `Starting`: the same derivation; a failed start that writes the on-disk state it read onto
every recorded path makes the bound rise, and that `completeCommit` step must then be simulated as a silent catch-up of the
abstract node. Prove the invariants that justify the derivation; no ghost field. Rename what is left (e.g. data-node
completed persisted state) so that nothing is called "persisted". This is the largest stage. If after a serious attempt the link
cannot be stated without a stored or ghost persisted state, STOP: leave the tree green at the S2 state, and report precisely what
blocks it. Do not force it.

## Rules for every stage

* One agent at a time on the jEdit session. Follow `isabelle/CLAUDE.md`: `list_theories`, `reload_theory` after any
  on-persisted state edit, `check` per theory.
* **Check every theory individually.** A failed lemma does NOT make dependent theories fail (jEdit recovers), so checking only
  the top-level theories proves nothing. Before every commit, `check` each theory in `ROOT` against its current revision and read
  the diagnostics. A lemma with several goals proved by `by (cases ...) (simp_all)` only case-splits the first goal; there is no
  `all` method here; use a `shows` conjunction or separate lemmas.
* Format changed theories (`python3 -I isabelle/scripts/format_isabelle.py <file>`), `reload_theory`, recheck.
* Keep the tree green at each commit. If a sub-step cannot be finished, revert to the last green commit.
* **Commits**: after each green sub-step, more often if a natural checkpoint appears. Subject starts with the stage and
  sub-step id, e.g. `MDP S1.2: Relax persisted_state_link for a coordinating-only start`. **No `Co-Authored-By` trailer or any attribution
  line.** Stage only the files you changed (`git add <files>`), never `git add -A` (the untracked `REPORT_copies_ok.md` is not
  part of this work). Never push.
* Update the doc comments that describe what you changed (`Model`, `Node_State`, `Link`, `Data_Paths`, `Caller_Contract`, README).
* No `sorry`, no `quick_and_dirty`. Fidelity to the Java code is a requirement: say so in the report where the model diverges.
* Report: what changed, commits, anything unproved or surprising, and the check results per theory.

## Decisions after S2 (from the user)

* Store the write target with the pending write (the Java `Writer` holds the state it is writing; this is not a ghost
  persisted state and not the persisted state). The completeCommit steps write the stored target and no longer recompute it.
* The last write step must not rely on a precondition that "every active path has been written". Prove, as an invariant of
  all reachable states, that the paths of a pending write that are no longer remaining hold the stored target, so that at the
  last step every path of the write holds it. With that, the last step sets `recorded := writer_paths` (= the active paths for
  an ordinary write, the paths of the start for a start); S2's workaround rule (`insert path {p in active | copy p = target}`)
  goes away.
* `paths /= {}` is an explicit precondition of a start (caller contract).
* S3 is split into sessions: (A) stored target, progress invariant, simplified last-step rule, `paths /= {}`;
  (B) S3.1: the invariant that the persisted state is the greatest lower bound over the recorded copies, for started
  nodes that are not Coordinating_Only (stale ties: canonical value; coherence for non-stale copies); (C..) S3.2: replace the stored persisted
  persisted state by the derivation (running master: `persisted_state_of memory`; data node and Starting: derived), the rise of the derived persisted state at a
  completeCommit step of a Starting or coordinating-only node is simulated as a silent catch-up.

## Decisions after S3.5 (from the user)

Order: S3.5c, S3.5d, term-zero cleanup, then E1..E5. Every step ends green and committed, with the rules above.

* **S3.5a/b (done)**: a running master-eligible node's persisted state is the one in memory; the data node gets the
  additive field `completed_persisted_state` (the `AsyncPersistedState` delegate's in-memory state).
* **S3.5c**: a running data node's `java_persisted_state` reads `completed_persisted_state`; `java_set` and
  `java_with_persisted_state` stop writing the stored field for it; `lifecycle_to_starting` copies the value into the stored field.
* **S3.5d**: `java_start` stops storing the persisted state for running master and data nodes.
* **Term-zero cleanup (done: TZ1, TZ2)** (Java guarantees term-zero positions are (0,0): `CoordinationState.setInitialState` asserts it,
  `GatewayMetaState.start` uses `onDiskState.lastAcceptedVersion`, and a fresh coordinating-only node writes version 0):
  fix `initial_position` at `position_zero` in the caller contract, drop `normalized` and use the raw position in
  `on_disk_state_order`, simplify the term-zero branches of `ahead_base`, `stale_tie` and `position_less_tie`, and add an
  invariant that a node with an empty configuration has the zero position.
  Done as follows. TZ1: `initial_position = position_zero`; `published_pair`, `published_position` and the bootstrap clause of
  `ahead_base` use `position_zero` instead of "term zero", so `values_published` (no new invariant) gives that a persisted state
  and a claimed position at term zero have the zero position (`persisted_state_position_term_zero`, `claimed_position_term_zero` in
  `Copies`), and `empty_configuration_zero_position` gives it for a master-eligible node with an empty accepted configuration.
  TZ2: `normalized` is gone; `on_disk_state_order`, `memory_persisted_state_link`, `memory_link` and `claimed_state_link` use the raw
  position (the memory link says `last_accepted_position = position_zero` where it said "term zero"), `stale_tie` and `glb_tie`
  agree on the raw position, and `position_less_tie`, `normalized_less_positive`, `normalized_mono`, `durable_position` and the like are removed.
* **Stale copies**: a stale copy's value and configuration are irrelevant; its term and position stay relevant. A data
  node writes stale-marked states and never lowers the term or position at which an earlier (possibly master) incarnation stopped.

### Step E: what the paths guarantee for coordinating-only and `Starting` nodes, then remove the stored field

A coordinating-only or `Starting` node does have an in-memory persisted state (what `loadBestOnDiskState()` loaded). What
the paths guarantee is a different thing: the restart contract only requires the restart's paths to meet the recorded
set, so the guarantee is the minimum over the recorded paths. Because stale copies' value and configuration are irrelevant, the
guarantee need only be the minimum (term, position) pair over the recorded paths (a function on a total order). No greatest lower bound of full
on-disk states, no tie-breaking, no canonical value.

* **E1: non-stale agreement.** Add the invariant that non-stale copies at equal term and position have equal value
  and configurations. Purely additive (in `java_invariants`), from `stale_copy_ok` and the existing facts.
  **Done (E1).** Final form, in `Copies` and as the last conjunct of `java_invariants`: `nonstale_agree_ok state` says that
  for any two copies `a`, `b` on the paths of one node (`java_copies`, `Starting` nodes included), `copies_agree a b`: if
  `on_disk_state_order a = on_disk_state_order b`, `on_disk_term a = on_disk_term b` and `a` is not stale, then value, accepted
  configuration and committed configuration are equal. Equal term and position alone is false: a committed copy and an
  uncommitted copy at one position differ in the committed configuration (the publish request's previous configuration against
  the accepted one), and an empty copy and a bootstrapped copy can share the zero position and a term. So the statement is at
  equal rank (the rank also contains the stale flag, so the copies are both stale or both not). The persisted state against a
  copy needs no invariant: `persisted_state_copy_agree` (`copies_agree` of `java_persisted_state` and any copy of the node)
  follows from `copies_ok` and `wire_unique` alone, exported as `java_persisted_state_copy_agree`. Preservation:
  `nonstale_agree_ok_call` (copies change only in completeCommit steps, `copies_call_frame`; the written copy is `ahead_ok` of the
  persisted state and every other copy is below it or `ahead_any` of it, `legit_copy_agree`; core: `ahead_base_agree`,
  `ahead_any_agree`). `copies_state` has the new assumption `agree`.
* **E2: message bound.** Add the invariant that the stored persisted state's term and position are at least those of every
  message the node emitted under a master role (stated over `java_messages`; no new state). Additive.
  **Done (E2).** Final form, in `Copies` and as the last conjunct of `java_invariants` (exported `java_messages_bounded_ok`):
  `messages_bounded_ok state` says that for every message in `java_messages` with `master_bound_of message = Some (node, t, p)`
  (a `Join_Msg` or a `Response_Msg` sent with the role `Master_Eligible`: for a vote `t` is the joined term and `p` the sender's
  last accepted position, for a response `p` is the accepted position and `t` its term), the node has started or is decommissioned,
  and, while started, `t <= on_disk_term` and `p <= on_disk_position` of `java_persisted_state state node` (the accessor; term and position
  are compared separately, which is stronger than comparing the pair by term first). Deviations from the first statement: only vote and
  response messages are bounded (a `Publish_Msg` carries the position of a state the leader has not accepted, a `Commit_Msg` the position
  of a publication a quorum accepted, which the leader need not hold); only messages sent with the role `Master_Eligible` (a data node's persisted state lags
  its memory); a decommissioned node is exempt (its accessor is the empty state by definition); and the invariant also says that a sender
  has started or is decommissioned, because a node that has never started has sent nothing, which the monotonicity step needs. Proof:
  `lifecycle_mono_call` (the persisted state of a started node never goes down in term or position: plain calls leave it, the last step of a
  write is `ahead_ok` by `write_target_complete`, a start reads a state that is `ahead_ok` of it by `start_target`, a coordinating-only start keeps it),
  `emitted_bound_call` (a master's persisted state is its memory, which has the vote's or response's term and position when the call returns;
  `call_messages_other` says no other call sends such a message), `step_emission` (a write step sends only in its last step), assembled in
  `messages_bounded_ok_call`. No assumption was added to `copies_state`.
* **E3: the pair-valued guarantee.** Define the minimum (term, position) over the recorded paths. Prove that, for started
  coordinating-only and `Starting` nodes, the stored persisted state's term and position are that minimum
  (replaces the full-state `derived_ok`; removes nothing yet).
  **Done (E3).** No new invariant and no change outside `Java/Persisted_State`: everything follows from `recorded_ok`, `derived_ok` and
  `writer_progress_ok`. `guarantee_of_paths store paths = (guarantee_term, guarantee_position)` is the componentwise least term and least position of the
  copies on `paths` (a path with no copy counts as `no_on_disk_state`; no paths gives term 0 and `position_zero`). Componentwise because
  `recorded_holds` bounds the persisted state in each component, and the two least values need not come from one path (`glb_of_paths` asks for one).
  `node_guarantee state node` is it for the recorded paths. For every reachable state and started node (`Started` or `Starting`):
  `java_guarantee_not_below`: term and position of `java_persisted_state` are `<=` those of `node_guarantee`;
  `java_guarantee_running`: for a running node with role not coordinating-only the guarantee is exactly the term and position of the persisted state (from `derived_at`);
  `java_guarantee_holder`: the guarantee has the stored term (resp. position) iff no path is recorded or some recorded path holds that term (resp. position),
  so it is strictly above exactly when every recorded copy is strictly above in that component; by the previous fact this happens only for a `Starting` node
  or a running coordinating-only node (`java_guarantee_gap_node`); `java_guarantee_covered`: in the covered state of `java_derived_covered` it is the target's term and position.
  The guessed form "equal unless covered by the pending write" is false in both directions of the word "only": (a) the guarantee can rise while a recorded path is
  still remaining (a restart's target takes the greatest term of any given path, which can exceed the term of the best recorded copy, so overwriting the one recorded path that held
  the stored term raises the guarantee with another recorded path unwritten); (b) a restart of a coordinating-only node drops the pending write and keeps the stored persisted
  state and the recorded paths (`java_finish_start`), so the gap can persist with nothing pending. For E4: the gap is a property of the copies of the recorded paths, not of the pending write,
  so E4 should set the stored field to the new guarantee at every step that changes the copies of a recorded path of a `Starting` or coordinating-only node (its non-last `Java_Writer_completeCommit` steps), computed from the copies after the step,
  not to the target.
* **E4: update the stored field at covering steps.** A covering `Java_Writer_completeCommit` step, including a non-last
  step, updates the stored persisted state to the new minimum; the simulation moves the abstract term and position by
  a silent catch-up (value and configuration are irrelevant, being stale). Every invariant that mentions the persisted state gets a
  new case, and `complete_commit_more` becomes conditional. This is the risky step and is also the fallback ("E-lite"):
  the stored field is then a function of the copies. If E5 stalls, stop at E4.
  **E4a (done): the state that the stored field takes, and why a pair is not enough.** The first statement of E4 (replace the stored state by a stale state with the guaranteed term and
  position, value and configurations irrelevant) is wrong, and the form that holds is below. The stored persisted state of a node must stay a lower bound of every recorded copy in the full order of
  copies (`recorded_holds`), because the contract of a restart (`restart_paths_ok_read`, `start_target`: the state that a restart reads is `ahead_ok` of the persisted state) is derived from it. That order sees, at
  one position, whether the accepted configuration is non-empty, whether the state is committed and whether it is stale. Recorded copies at the guaranteed position can differ in these (a copy that has the
  commit and one that does not; a stale copy and a publish copy), and a restart given only the lower one reads a state that is strictly below a stale persisted state, so `start_target` would fail; and the
  persisted state is not `ahead_ok` of the old one by any kind of `ahead_base` unless it is the base of one of the copies, so `restart_catch_up_started` (the silent catch-up of the abstract node) would not apply either.
  So the replacement must be a copy of least rank on the recorded paths with the least term of the recorded copies: `guarantee_state store paths` (and `node_guarantee_state`), in `Persisted_State`. Proved for every started node
  of a reachable state (`java_guarantee_state`): it is `ahead_ok` of the persisted state (so the replacement is a `persisted_state_step`, every copy stays legitimate by `ahead_trans`, and the abstract node catches up with it by
  `restart_catch_up_started`, exactly like a restart that reads it), well-formed, a lower bound of the recorded copies in rank and term (`recorded_holds`, so `recorded_ok` and the contract of a restart are kept),
  and its term and position are those of `node_guarantee` (the position is the least position because the rank begins with the position). It uses `Some` copy of least rank and so needs `copies_finite`. No new invariant; no change to the model yet.

  **E4b (not done): the update rule in the model.** What remains, found by the analysis behind E4a: (1) a `java_with_guarantee` step applied after the copies change in the non-last `Java_Writer_completeCommit` step, for a
  `Starting` node and a started coordinating-only node, with the stored field set to `guarantee_state` of the new copies (the last step needs no change: for a coordinating-only node the target is the new guarantee, and a start finishes as a node
  whose persisted state is not stored); `java_set`, `java_start` and `lifecycle_to_starting` keep the stored field, which is then the guarantee; the definitions of `Persisted_State` (`path_term` to `guarantee_position_iff`) have to move to `Data_Paths`
  so that `Model` can use them. (2) New invariants: `stored = guarantee_state` for a started coordinating-only and a `Starting` node (E3's gap exceptions disappear); for a coordinating-only node with `startup_persisted = Some`, every copy on an active path is at most the
  startup term and position (read-time fact from `restart_contract`, kept by the one write, whose target is the startup state) and a recorded path is active (`restart_paths_ok`), so the guarantee is at most the startup state and the in-memory state, which is what
  `persisted_state_link` needs of a raised stored state; for a pending write, the copies on its paths are at most its target and one recorded path is among them, so the guarantee never exceeds the target and `lifecycle_mono_call` holds at the last step. (3) The new case in `copies_ok`
  (from `guarantee_state_props`), `recorded_ok`, `writer_target_ok` (the target does not read the stored field of a coordinating-only or starting node), `stale_copies_ok`, `nonstale_agree_ok`, `completed_ok`, `messages_bounded_ok` (`lifecycle_mono_call`), `values_published` (the value is that of a copy),
  and `complete_commit_more`, whose result gets the extra layer (the sites in `Copies`, `Refinement`, `Caller_Contract`). (4) The simulation: the non-last step is `restart_catch_up_started` with `node_guarantee_state` as the read state, then the frame lemmas of `linked`.

  **E4b1 (done): additive preparation, no change to any definition or semantics.** (0) Commit `MDP E4b1a`: `path_term` to `guarantee_position_iff` (with `position_le_pair`, `position_least_exists`), and the
  definitions `node_guarantee`, `guarantee_state` and `node_guarantee_state` (not their theorems), moved from `Persisted_State` to `Data_Paths`, so `Model` can use them. `position_zero_least` and `on_disk_state_order_position_le` moved to
  `Copies` (before the new block). Final statements, all over reachable states, in `Copies` (preservation, locale `copies_state_bounds = copies_state + meets + bounded`, so the old locale and its proofs are untouched) and
  `Persisted_State` (consequences):
  1. `copies_bounded_ok` (appended conjunct of `java_invariants`, `copies_bounded_ok_call`, `java_copies_bounded_ok`), per node: (i) a pending write is a start iff the node is not running; (ii) `store_bounded` of the copies on `writer_paths` of a pending write by
     its target (term and position); (iii) for a running coordinating-only node with `startup_persisted = Some (t, p)` the copies on its active paths are at most `(t, p)`. **Deviation from the first statement:** the bound is on the active paths and
     the paths of the write, not on every path of the node: a removed path keeps what it held, and a copy can legitimately have any term (`ahead_any`), so it can exceed everything the node has now. Running master-eligible and data nodes with no write pending need no
     new bound: active copies are the persisted state (`derived_ok`) and the guarantee is the persisted state (`java_guarantee_running`; for a master-eligible node that is its in-memory term and position). The target at the last step is the
     replacement for a coordinating-only node (`coord_write_target`: a write of a running coordinating-only node persists its old persisted state or `replaced_on_disk_state` of its startup state; the old one is at most the startup state by
     `persisted_state_link`). Consequences: `java_guarantee_below_target` (guarantee at most the target of a pending write, pairwise `pair_below`) and `java_guarantee_below_startup` (at most the startup term and position).
  2. `recorded_meets_ok` (appended conjunct, `recorded_meets_ok_call`, `java_recorded_meets_ok`): for a started node `java_recorded = {} \<or> java_recorded \<inter> java_active \<noteq> {}`, **and** while a write is pending
     `java_recorded = {} \<or> java_recorded \<inter> writer_paths state action \<noteq> {}` (the second part is needed: for a start the paths of the write are the paths given, which are not the active paths of a `Starting` node, whose active and
     recorded paths are those of the incarnation it replaces; the contract of a restart gives it at the first step, and nothing changes the recorded paths before the last step).
  3. `node_guarantee_mono_call`, exported as `java_node_guarantee_mono`: for every reachable state and every call allowed by the caller contract, a node that is started before and after has `pair_below (node_guarantee state node) (node_guarantee next node)`
     (term and position separately). Steps that are not writes keep copies and recorded paths (a start of a node that has started is a coordinating-only start, which keeps its recorded paths); a non-last step replaces one copy by the target, which is at least the
     guarantee (item 1 and 2); the last step makes every path of the write hold the target and records them, so the guarantee is the target. True uniformly: no per-step-kind exceptions.
  4. `java_restart_reads_guarantee` (`Persisted_State`): for a reachable state, a started node and `restart_contract state node paths read_state`, `ahead_ok init (java_messages state) (node_guarantee_state state node) read_state`. Proof:
     `ahead_trans` from `java_guarantee_state` makes every copy legitimate for the guarantee state, and `restart_paths_ok_read` is applied with the guarantee state as the persisted state.
  The proof shares one dispatcher, `call_shape` (the nine shapes of an allowed call, each with the facts that the invariants need), which the E4b2/E4b3 preservation proofs can reuse.

  **E4b2 (done): the update rule, the invariants, the simulation; E4b3 folded in.** *Rule* (`Model`, `Java_Writer_completeCommit`, not the last step): after the path is written the stored persisted state of a node that reads it
  (`stored_node`: `Starting`, or `Started` as coordinating-only) becomes `node_guarantee_state` of the copies after the write (`java_with_guarantee` in `Data_Paths`, built on `java_with_stored` in `Node_State`); for any other node it is the identity.
  The claims of the plan were checked: the last step needs no change (every path of the write holds the target and the recorded paths become the paths of the write, so for a coordinating-only node the target is the guarantee, and a start
  finishes as a node that stores nothing); `java_set`, `java_start` and `lifecycle_to_starting` keep the stored field. One claim needed care: `lifecycle_to_starting` stores the persisted state of a running master-eligible or data node,
  and that state has the guarantee's term and position (`java_guarantee_running`) but need not be the same state as `guarantee_state` picks (a stale tie), so `stored = guarantee_state` is **false as an equality of states**; it is true as an equality of
  term and position (below), and a non-last step does store `guarantee_state` itself. *Obstacle and the new invariant:* the target of a pending write is recomputed as `java_persisted_state (java_complete state action) node`, which for a call that does not
  change the persisted state reads the stored field. Raising the stored field during the write would then break `writer_target_ok` unless the recomputation is independent of it. New invariant `pending_shape_ok` (`Copies`, conjunct of
  `java_invariants`, assumption `pending_shape` of `copies_state`): a write is pending at a node that is not running iff it is a start; the unfailed write of a running coordinating-only node is a `handleCommit` of that node with `startup_persisted` still
  set and the accepted position (`coord_write_commit`, proved from the guard of the first step; `pending_shape_ok_call` by `call_shape`). *Invariants:* `copies_ok` (`copies_ok_with_stored`, `ahead_trans`), `recorded_ok` (`recorded_ok_with_stored`),
  `values_published` (`values_published_with_stored`, new `held_pair_ahead_ok`), `lifecycle_mono`/`messages_bounded_ok` (`lifecycle_mono_more_guarantee`), `writer_target_ok` (the new case uses `pending_shape_ok`), `derived_ok`
  (`derived_ok_with_guarantee`, vacuous for the nodes that read the stored field); `writer_progress_ok`, `stale_copies_ok`, `nonstale_agree_ok`, `completed_ok`, `copies_finite`, `recorded_meets_ok`, `copies_bounded_ok` and `node_guarantee_mono_call` do not read the stored field. The
  key lemmas are `mid_guarantee` and `more_ahead` (`Copies`): the guarantee state of the copies after a non-last step is `ahead_ok` of the persisted state, a lower bound of the recorded copies, and has the term and position of the guarantee. They needed
  `guarantee_state_props` and its helpers, which moved from `Persisted_State` to `Data_Paths` (with `position_zero_least`, `on_disk_state_order_position_le`), and `call_shape` and the other dispatcher lemmas now have the wrapped `more` shape. `values_published_call` and `simulate_call` take a new
  assumption about the non-last step (`more_rise`, `more_rise_bounds` in `Caller_Contract`, proved by `more_rise_holds`, `more_rise_bounds_holds`, exported for reachable states as `java_rise`, `java_rise_bounds` in `Refinement`; `Client/Service` passes them). *Simulation* (`Disk.simulate_stored_rise`, wired into `Refinement.simulate_call`): the non-last step of a node that reads the stored field is the silent catch-up of the
  abstract node (`restart_catch_up_started` with the guarantee state as the read state), then `link_update`; the plain route worked (no chain, no change to `persisted_state_link`): `ahead_ok persisted guarantee` holds at the intermediate state by `mid_guarantee`, and for a running
  coordinating-only node the guarantee is at most the startup state (`more_rise_bounds_holds`: copies on active paths are at most the startup state and so is the target, and a recorded path is active), which is what `persisted_state_link` needs of the unchanged in-memory state. *E4b3 (done here):*
  `java_stored_guarantee` (`Persisted_State`, by induction over `java_reachable` with `java_stored_guarantee_step`; **not** a conjunct of `java_invariants`): for every reachable state and `stored_node` node, `node_guarantee state node = (on_disk_term, on_disk_position)` of
  `java_persisted_state state node`; with `java_guarantee_running` this covers every started node. Nothing remains of E4b3. For E5: the stored field of a `Starting` or coordinating-only node is a function, in term and position, of the copies; to remove it the link must be restated with `node_guarantee_state` and the simulation of the rise
  re-done for a derived persisted state (the rise would then be the change of the derivation); the in-memory state of a starting node is built from the stored field, so `java_memory` of a `Starting` node moves at every non-last step (frame lemmas of `Disk`/`Refinement` for the memory of a starting node are conditional on `java_starting`).

  **E5a (done): the guarantee definitions move into `Node_State`.** `no_on_disk_state`, `path_on_disk_state`, `position_le_pair`, `position_least_exists`, `path_term`, `path_position`, `guarantee_term`, `guarantee_position`, `guarantee_of_paths`, `node_guarantee`,
  `guarantee_state`, `node_guarantee_state` and their spec lemmas (`guarantee_term_spec`, `guarantee_position_spec`, `guarantee_of_paths_empty`, `guarantee_of_paths_const`, `guarantee_term_iff`, `guarantee_position_iff`) moved from `Data_Paths` to `Node_State`
  (just before the first step of a start), so that `lifecycle_to_starting` can use them. No proof changed. `java_with_guarantee` and the lemmas about it stay in `Data_Paths`.

  **E5b (done): `lifecycle_to_starting` stores the guarantee of its own paths; the stored state of a `Starting` or coordinating-only node equals `node_guarantee_state`.** *Model* (`Node_State`): `lifecycle_to_starting` (Started and Starting cases)
  sets `paths_persisted_state := guarantee_state (paths_copies paths) (paths_recorded paths)`, a function of the paths record; the old function is `lifecycle_to_starting_keep` and `java_to_starting_keep` (the first step that keeps the stored field),
  used by the proofs. `java_to_starting_eq` (`Data_Paths`): `java_to_starting = java_with_guarantee (java_to_starting_keep ...)`. A start that writes nothing (`java_finish_start (java_to_starting ...)`) is the start that keeps the stored field followed by
  `java_with_guarantee` (`java_finish_start_to_starting`; `java_with_guarantee_start_cases`: the update is a no-op unless the node has started and is a coordinating-only start). So the persisted state of a node that is restarted rises, at the first
  step of its start (and at a start that writes nothing, for a coordinating-only start), from what it was (the persisted state of the running master-eligible or data node, or the stored state) to `node_guarantee_state`, which is `ahead_ok` of it: never falls.
  *New facts:* `guarantee_ahead_ok` (`Data_Paths`; proved in `Copies` as `guarantee_ahead_holds` from `guarantee_rise`, exported for reachable states as `java_guarantee_ahead` in `Refinement`): for every started node `node_guarantee_state` is `ahead_ok` of the persisted state, and for every
  `restart_contract` read it is `ahead_ok` of the state read (so at most the startup state of a coordinating-only node). *Invariants:* `copies_ok_rise`, `recorded_ok_rise` (context `copies_state`, from `copies_ok_with_stored`, `recorded_ok_with_stored`), `derived_ok_with_guarantee` and the simp
  lemmas for `completed_ok`, `lifecycle_mono_with_stored`, `values_published_with_stored`; their start and prepare-start cases (`copies_ok_to_starting`, `recorded_ok_to_starting`, `derived_ok_to_starting`, `completed_ok_to_starting`, `values_published_to_starting`, `copies_ok_restart`, `values_published_restart_reads`
  and the cases of `recorded_ok_call`, `derived_ok_call`, `completed_ok_call`, `lifecycle_mono_call`, `call_shape`). The `start` shape of `call_shape` is now `java_with_guarantee (java_start ...)`. *Simulation:* `Disk.simulate_restart_node` takes `restart_contract` and `guarantee_ahead_ok`: the start is the
  stutter of `simulate_restart_reads` followed by `simulate_stored_rise` with `node_guarantee_state` as the new stored state (the bound for a running coordinating-only node is `ahead_ok G read`); the prepare step in `Refinement.simulate_call` is `linked_to_starting_keep` (stutter) followed by `simulate_stored_rise` (the node is not running, so no bound).
  `simulate_call`, `simulate_plain_call`, `values_published_call`, `values_published_plain_call` and the `Client/Service` lemmas take the new assumption `guarantee_ahead_ok` (`start_rise`, passed from `java_guarantee_ahead`).
  *Final statement* (`Persisted_State`): `java_stored_guarantee_state`: for every reachable state and every node with `stored_node state node` (`Starting`, or `Started` and coordinating-only), `java_persisted_state state node = node_guarantee_state state node`; not a conjunct of `java_invariants`, proved by induction over
  `java_reachable` with `java_stored_guarantee_step`. `java_stored_guarantee` (term and position) is now a corollary (with `java_guarantee_state(4)`). Claims of the analysis: all true as stated. Mid steps store `guarantee_state` by definition; the last step of a coordinating-only write has every path of the write holding the target, recorded := writer paths,
  so `guarantee_state` is the target (`guarantee_state_const`); `java_start` keeps copies and recorded; a never-started node has no copies and no recorded paths, so `guarantee_state` gives `no_on_disk_state = unstarted_persisted_state`. Only the first-step rise at `lifecycle_to_starting` (and the one-step coordinating start) needed new proofs.
  *Deviation from the first statement of the task:* none in the claim; the model also stores `guarantee_state` when a `Starting` node starts again (a no-op in the reachable states by the theorem).

  **E5c (done): an explicit write target.** *Model* (`Model`): `java_write_target state result node` (result = the hypothetical call): by the role of `result`, `Master_Eligible` gives `Some (java_persisted_state result node)`; `Data_Only` gives that state if it differs from
  `java_persisted_state state node`, else `None`; `Coordinating_Only` gives `Some (replaced_on_disk_state startup_term startup_position)` iff `startup_persisted` goes from `Some (startup_term, startup_position)` (in `state`) to `None` (in `result`), else `None` (so it reads only
  the memory). `abbreviation java_call_target state action = java_write_target state (java_call state action) (action_node action)`. `Java_Writer_prepareCommit` writes iff `write_action`, started and (start, or nothing pending, `java_call_target state action \<noteq> None` and the call changes
  the state), with target `the (java_call_target ..)`. `caller_contract` (prepare case and the direct-call case) and `prepare_shape` use `java_call_target` in place of the comparison `role = Master_Eligible \<or> persisted state of the call \<noteq> current`. *Final statements*
  (`Caller_Contract`): `writer_target_at state node`: for the pending `action` with target `target`: `write_action action`, `action_node action = node`, and if not failed: `(is_start action \<longrightarrow> target = java_persisted_state (java_complete state action) node)`,
  `(\<not> is_start action \<longrightarrow> java_call_target state action = Some target)`, `(worker_action action \<longrightarrow> target \<noteq> java_persisted_state state node)`. Lemmas: `coord_call_cases` (a write of a node that is running coordinating-only has no target and leaves the persisted state, or is the first
  `handleCommit` with target and returned persisted state `replaced_on_disk_state startup_term startup_position`), `java_call_target_persisted`/`java_call_target_none_persisted` (compatibility: the target is the persisted state of the call; no target leaves the persisted state),
  `writer_target_persisted` (compatibility, used by `complete_commit_more`/`last` and the proofs of `recorded_ok`, `copies_ok`, `lifecycle_mono`, `values_published`, `derived_ok`), `writer_target_call`, `worker_call_target`, `java_call_memory_local`, `java_call_target_local`,
  `java_call_target_local_coord`. `Copies`: `coord_write_target` (restated: no target, or `replaced_on_disk_state` of the startup state), `target_startup_bound` (bounds the target, assumption `java_call_target state inner = Some target`), `coord_write_commit` (from a target), `writer_target_ok_call`
  proved without `pending_shape_ok` for the coordinating-only case (the stored field is raised by `java_with_guarantee` without touching the target; locality of the target for a node that is coordinating-only is `java_call_target_local_coord`). *Divergence from the earlier model, towards Java:* a first commit whose
  replaced state equals the persisted state now writes (before, it was not a write because the persisted states were equal); `CoordinatingOnlyPersistedState` always writes its `stateForPersistence` at the first commit. *Claims of the brief:* all true as stated; `lifecycle_mono` and `messages_bounded_ok` needed no change beyond the compatibility lemmas (they read the persisted state of the call, which equals the target). `pending_shape_ok` is kept: its second clause is now a consequence of `writer_target_ok` (`coord_call_cases`), and
  only the first clause (a write is pending at a node that is not running iff it is a start) is still used. The stored field is still present and read.

  **F (done): a faithful `Starting` memory** (commit subject `MDP F: ...`). *Model* (`Node_State`): `Starting node_paths on_disk_state nat` (the loaded state and the new ephemeral ID, not the memory itself; see the deviation). `starting_memory loaded ephemeral =
  (memory_of_persisted_state Coordinating_Only loaded)\<lparr>ephemeral_id := ephemeral, startup_persisted := None\<rparr>`, `java_memory (Starting _ loaded ephemeral) = starting_memory loaded ephemeral`. `lifecycle_to_starting` and `lifecycle_to_starting_keep` store
  `start_on_disk_state action` (the state the start reads, the target of the pending write) and `Suc (ephemeral_id memory)` (or `Suc ephemeral`, or `Suc 0`), so the memory is fixed for the whole startup and no longer moves with the stored field. `java_with_stored_memory` and
  `java_with_guarantee_memory` are now unconditional simp lemmas; the split lemmas `java_with_stored_memory_starting`, `_running`, `_not_starting`, `_other` and `java_with_guarantee_memory_starting`, `_running`, `_other` are gone. *Final statements:*
  `java_to_starting_keep_same` and `java_to_starting_same`: `java_memory .. node = starting_memory (start_on_disk_state action) (Suc (ephemeral_id (java_memory state node)))`. `persisted_state_link` is unchanged: `startup_persisted = None` makes its startup clause vacuous for a node that is
  starting up (`persisted_state_link_starting_memory`, `Link`). `Link.linked_memory_of_node` (a change to the memory of one non-master node that keeps the link of its persisted state) and `linked_to_starting_keep` (now: `start_on_disk_state action = read_state` and the link of the
  restarted node with `memory_of_persisted_state Coordinating_Only read_state`, from `simulate_restart_reads_coordinating` with `start_target`). `Copies.copies_ok_with_stored` and `copies_ok_to_starting_keep` lose their starting cases (a starting node remembers no startup state).
  `Disk.simulate_stored_rise` takes a new assumption `bounds_starting` (`java_starting state node` implies the new stored state is at most `current_term` and `last_accepted_position` of the memory), proved from `guarantee_ahead_ok` in `Refinement.simulate_call` (first step: `ahead_ok_rank_term` and
  `on_disk_state_order_position_le` of `ahead_ok (node_guarantee_state) read_state`) and from `more_rise_bounds` (later steps). `Caller_Contract.more_rise_bounds` has a third conjunct (starting nodes), proved in `Copies.more_rise_bounds_holds` from `copies_bounded_ok`, `recorded_meets_ok` and the new third clause
  of `pending_shape_at`: a starting node has a pending target whose term and position are those of its memory. `Values.values_published_to_starting(_keep)` take `ahead_ok (persisted) (start_on_disk_state action)`: the memory of the new node holds the state that the start reads, which is a held pair because it is ahead
  of the persisted state (`held_pair_ahead_ok`, `start_target`). *F2 findings:* well-formedness of the read state `position_term (position T) \<le> term T` is established by `simulate_restart_reads_coordinating` (it is `persisted_state_link` of the restarted coordinating-only node, from `ahead_ok_bounds` and the
  wellformedness of the persisted state); the bounds `G \<le> T` at the first step follow from `guarantee_ahead_ok` without a reachable-state theorem (so `java_guarantee_below_target` is not needed there); for later steps the memory must match the target, which is the new clause of `pending_shape_at`.
  *Deviations from the brief:* (1) `Starting` stores the loaded `on_disk_state` and the ephemeral ID, not a `node_memory_state`: with a stored memory the pure lemmas `java_running_of_role` and `java_started_of_role` (role other than coordinating-only implies running) would need an invariant about the stored memory, and a
  pending-shape invariant relating it to the target is needed anyway; with the loaded state the memory is a function of the lifecycle. (2) `startup_persisted := None` for a node that is starting up is bookkeeping of the model only: Java has no such field on the starting node, and nothing observable depends on it. The loaded state is the state the start reads
  (the pending target), not the guarantee. Java is unchanged. The stored field `paths_persisted_state` is still present and read (E5d removes it).

  **E5d (blocked; Cheap variant taken).** Not done: removing the field. An attempt (the argument removal by script; new definitions
  `java_persisted_state` = `node_guarantee_state` for `Starting` and coordinating-only nodes, `running_persisted_state memory` without `stored`
  (a data node with no completed state reads `unstarted_persisted_state`, unreachable by `completed_ok`), `java_with_copies` etc. without the
  persisted-state frame) showed that the E4b2 lemma set cannot just drop its wrapper, because the state `mid` of its proofs (the write done,
  the persisted state still the old one) is no longer a state; the statement in the brief that "the lemma set should survive by dropping the
  wrapper" is false. The details and the plan for doing it are in `PLAN.md`. Done instead: `paths_persisted_state` renamed `paths_guaranteed`,
  `java_stored_persisted_state` renamed `java_stored_guaranteed`, documentation, and `Persisted_State.java_guaranteed_field`
  (`stored_node state node ==> java_stored_guaranteed state node = guarantee_state (java_copies state node) (java_recorded state node)` for every
  reachable state).

  **E5d (done).** The stored field is removed. Definitions: `node_paths` has no persisted-state field; `lifecycle_persisted_state` is `guarantee_state` of the copies and the recorded paths for a
  `Starting` node and a started coordinating-only node, and `running_persisted_state memory` otherwise; `java_persisted_state state node = lifecycle_persisted_state (java_node state node)`;
  `java_persisted_state_stored`: for a `stored_node` it is `node_guarantee_state`; `java_set`, `java_start`, `java_persist` lose the persisted-state argument; `java_to_starting` is the only first step of a start;
  `java_with_stored`, `java_with_persisted_state`, `java_with_guarantee`, `java_to_starting_keep` are gone; the frame lemmas of `java_with_copies` and `java_with_recorded` for the persisted state are conditional on
  `stored_node`. Proof scheme: the `mid` state of E4b2 is not a state of the model any more, so each invariant that reads the persisted state has one fused lemma per kind of step over the state after the step:
  `copies_ok_node_update` and `recorded_ok_node_update` (`Copies`, any step that changes the lifecycle of one node; the new persisted state is the old one or `ahead_ok` of it, every new copy is an old one or
  legitimate relative to the old persisted state, `ahead_trans`), `values_published_node_update` (`Values`); T1 (non-last `completeCommit`): `more_persisted_rise`, `copies_ok_more`, `recorded_ok_more`,
  `lifecycle_mono_more`, `Values.values_published_complete` with `more_rise`; T2 (first step of a start): `copies_ok_to_starting`, `recorded_ok_to_starting`, `values_published_to_starting`, `Link.linked_to_starting`;
  T3 (last step): `last_facts` (the persisted state of the state after the last step is `complete_target`; uses `guarantee_state_const`, `writer_progress_ok` and `completed_persisted_unstored`),
  `last_rise_holds` (`Caller_Contract.last_rise`), `values_published_call` takes `rise_last`; T4 (finish of a start): `java_finish_start_to_starting`, `copies_ok_start`, `copies_ok_restart`, `values_published_start_reads`.
  `complete_target state action` (`Model`) replaces `java_persisted_state (java_complete ..)` as the target of a call (53 places), and `writer_target_at` says that the target of a start is `start_on_disk_state`.
  Link: `Disk.simulate_new_state` (any new state of a node that reads the derived persisted state, given a legitimate rise `ahead_ok` and the memory bounds of `persisted_state_link`) and
  `Disk.simulate_persisted_rise` (the memory unchanged, with the old `bounds` and `bounds_starting`) replace `simulate_stored_rise`; a start of a coordinating-only node that writes nothing is `simulate_restart_reads_coordinating`
  (through `simulate_new_state`, with the rise of `guarantee_ahead_ok`); `simulate_restart_reads_moving` and `simulate_restart_complete` take `new_role \<noteq> Coordinating_Only`. The first commit of a coordinating-only node
  (`handleCommit` with the state that it started with) now changes only the memory of the node (`Caller_Contract.coord_commit_fields`; `simulate_handle_commit` leaves the abstract node); the last step of the write makes the
  replaced state the persisted state and `Refinement.simulate_call` applies `simulate_new_state` there. `Refinement.simulate_call` has a new assumption `rise_last` (`last_rise`); `java_rise_last` exports it.
  `Caller_Contract.java_call_persisted_state_local_noncoord` and `java_call_target_local_noncoord` are the locality lemmas for a node that does not read the paths. `emitted_bound_call` also says that the issuer of a master message
  is the node of the action and master-eligible, and `step_emission` separates the issuer from the other nodes. `Persisted_State` loses `java_stored_guarantee_step` and `java_guaranteed_field` (the persisted state of a stored node
  is the guarantee by definition). Divergences from Java: none (the stored field was model-only bookkeeping, as the doc comments of `Base`, `Node_State` and `Model` say).

* **E5: remove the stored field.** `java_persisted_state` of a coordinating-only node is `persisted_state_of memory`; what the
  paths guarantee is derived from the copies and used only by the link (name still to choose). A `Starting` node's
  memory is built from the pending target. Drop the persisted-state argument of `java_set` and `java_start`.

Stop rule for E4 and E5 as for S3: if after a serious attempt the link cannot be stated without a stored persisted state,
leave the tree green at the last committed step and report precisely what blocks it.
