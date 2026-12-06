# Current plan: the persisted state of the `Java/` model

Read `isabelle/CLAUDE.md` and `AGENT_RULES.md` first. This file is the current state and the remaining steps.
`PLAN_recorded_paths.md` is the history (every step's final statements, and the early stages S1 to S3 in detail); read an entry
there only when you need its detail.

## Goal

The Java-level model of Elasticsearch cluster coordination (`Java/Model.thy` and the theories below it) must follow Java
("fidelity is key"). Startup does not write the loaded state atomically (it can fail part-way, one path at a time, in any
order), and a coordinating-only node does not write the loaded state until its first commit. The proofs are safety-only. The
model should carry no ghost data apart from `paths_recorded`. The last planned step removes the stored persisted state
(`paths_persisted_state`) that is now a function of the copies.

## The model now (all committed, all 27 `ROOT` theories verified)

* Lifecycle (`Node_State`): `Never_Started | Started node_paths node_memory_state | Starting node_paths nat | Decommissioned`.
  A start is two steps: `java_to_starting` (bumps the ephemeral id, node becomes `Starting`, in-memory state dropped) and
  `java_finish_start` (`Starting` to `Started`). A start with nothing to write (coordinating-only, or never started) is both in
  one step. A start that writes goes through `Java_Writer_prepareCommit` (= `java_to_starting`), one
  `Java_Writer_completeCommit` per path, and a last step that finishes the start. A failed write poisons the writer and leaves
  the node `Starting`.
* `java_persisted_state` (the accessor) reads: `persisted_state_of memory` for a running master-eligible node,
  `completed_persisted_state` for a running data node (the `AsyncPersistedState` delegate's in-memory state), and the stored
  field `paths_persisted_state` for `Starting` nodes and started coordinating-only nodes.
* `paths_recorded` (the recorded set): set when a write completes (`recorded := writer_paths`) and by a start that is not
  coordinating-only. The restart contract is `restart_paths_ok` (recorded set empty, or it meets the restart's paths) and
  `restart_contract`/`start_target` (the state a restart reads is `ahead_ok` of the persisted state).
* The stored field follows the guarantee: `lifecycle_to_starting` stores `guarantee_state` of its own copies and recorded
  paths, a non-last `completeCommit` step stores `guarantee_state` of the new copies (`java_with_guarantee`), and
  `java_stored_guarantee_state` proves `java_persisted_state = node_guarantee_state` for every `Starting` node and started
  coordinating-only node. So the field is redundant but still present and still read.
* `guarantee_state store paths` is a copy of least rank on the recorded paths with their least term (not a bare
  (term, position) pair: rank sees non-empty accepted configuration, committed, stale). `node_guarantee` is the componentwise
  least term and position.
* The abstract link: `persisted_state_link` / `linked` (`Link`). Rises of the persisted state of a non-running node are
  simulated as a silent catch-up of the abstract node (`Disk.simulate_stored_rise`, `restart_catch_up_started`).

## Invariants that exist (conjuncts of `java_invariants` in `Refinement`, unless noted)

`recorded_ok` (recorded copies are not below the persisted state); `writer_target_ok` (stored target = recomputed target);
`writer_progress_ok` (written paths hold the target); `derived_ok`; `stale_copies_ok`; `completed_ok`; `nonstale_agree_ok`
(non-stale copies of equal rank and term agree); `messages_bounded_ok` (master votes and publish responses are bounded by
`java_persisted_state` of the sender); `copies_bounded_ok` (copies on the paths of a pending write are at most its target;
copies on the active paths of a running coordinating-only node are at most the startup state); `recorded_meets_ok` (recorded
paths meet the active paths and the paths of a pending write); `pending_shape_ok`; plus `copies_ok` and `values_published`.
Theorems (not conjuncts): `java_guarantee_not_below`, `java_guarantee_running`, `java_guarantee_state`,
`java_node_guarantee_mono`, `java_restart_reads_guarantee`, `java_guarantee_ahead`, `java_stored_guarantee_state`.
Dispatcher: `call_shape` (the nine shapes of an allowed call), `copies_state` and `copies_state_bounds` locales in `Copies`.

Facts about the order of copies: `on_disk_state_order` ranks by raw position, `accepted /= {}`, `committed = accepted`, stale flag;
`ahead_ok` is one `ahead_base` step plus a term raise and is not transitive (`ahead_trans` composes with a legitimacy
side condition). Term-zero positions are always (0,0) in Java, so the model uses the raw position (no `normalized`).

## Done, in order (see the history for each step's final statements)

S1.1 `205f915`; S2.1 `03b2821`, S2.2 `68f8f68`; S3.0 `5097dd8`; S3.1a/b/c `4e5ec15`, `9e73d02`, `05f375c`; S3.2a `f325c02`;
S3.3a/b `f60fae5`, `82ff90d`; S3.4a (rename `disk` to `persisted_state`) `04d48b4`; field grouping `38c1f10`; speed-ups
`84b8b68`, `7baedf9`; S3.5a masters read memory `ceb3afc`; S3.5b data-node memory field `21b133b`; S3.5c data nodes read
memory `9a95fa7`; S3.5d `java_start` stores the persisted state only for coordinating-only `76d50d6`; term-zero cleanup TZ1 `fc37478`,
TZ2 `9abdb01`; E1 non-stale agreement `3400149`; E2 message bound `96c79c2`; E3 pair guarantee `acefe10`; E4a `guarantee_state`
`7d3dca5`; E4b1 additive invariants `ddb445f`, `bdc276c`; E4b2 update rule and rise simulation `33d64b7`; E5a move
definitions `59cd9bf`; E5b stored field equals `node_guarantee_state` `30a9e57`.

## Remaining

### E5c: an explicit write target

`Java_Writer_prepareCommit` (`Model.thy`, around the lines that compare `java_persisted_state (java_call state action) node`
with the current one) decides "is this a write?" and takes the target from the persisted state of the hypothetical call. For a
coordinating-only node that only changes because `java_set` stores the `persisted_state` argument; the one real write is the
first-commit `replaced_on_disk_state startup_term startup_position`. Once `java_persisted_state` is derived from the copies
(E5d), `java_call` cannot carry the target. So: introduce an explicit function for the target of a call (for a master or data node, the persisted state of the
hypothetical call as today; for a coordinating-only node `replaced_on_disk_state t p` iff `startup_persisted` goes from `Some (t, p)` to
`None`, else no write; `coord_write_target` in `Copies` proves these are the only two outcomes) and switch `prepareCommit`,
`writer_target_ok`, `coord_write_target`, `lifecycle_mono`, `messages_bounded_ok`, `copies_bounded_ok` and `pending_shape_ok`
(it may become redundant) to it. The field is still present and still read, so this step is green on its own. Stop rule: if it
needs more than about two new invariants, or the restated `writer_target_ok` cannot be proved from `coord_write_target` without
the stored field, stop and take the cheap variant below.

### E5d: remove the field (one flag day)

`java_persisted_state` of `Starting` and started coordinating-only nodes becomes `node_guarantee_state` of the paths record; remove
`paths_persisted_state` from `node_paths` (`Base`), `java_with_stored`, `java_with_guarantee`, `java_with_persisted_state`, and the
persisted-state arguments of `java_set` (about 90 call sites) and `java_start` (about 90); `running_persisted_state` loses
its `stored` argument (its fallback for a data node with `completed_persisted_state = None` is unreachable by `completed_ok`).
`java_put` loses its if-expression and `java_persist` its on-disk argument. The E4b2 lemma set (`copies_ok_with_stored`,
`recorded_ok_with_stored`, `values_published_with_stored`, `lifecycle_mono_more_guarantee`, `derived_ok_with_guarantee`,
`mid_guarantee`, `more_ahead`, `simulate_stored_rise`, `more_rise*`) should survive by dropping the wrapper. The argument removal
can be a separate prior green step once the arguments are unused. Most `java_persisted_state` occurrences are untouched because
the definition changes under them; proofs break where they unfold `java_persisted_state_def`, `running_persisted_state_def` or
a `java_set`/`java_start`/`java_with_*` simp lemma (Node_State, Copies call dispatchers and frame lemmas, Disk, Values).

### Cheap variant (if E5c or E5d stalls)

Keep the field and rename it for what it is (what the recorded paths guarantee a restart, for example `paths_guaranteed`),
document it, and state `java_stored_guarantee_state` as the theorem that it is a function of the copies and `paths_recorded`.
What is lost: model state that is not Java state, and `java_with_guarantee` in `Model` still computing it.

## Open decisions

* **A `Starting` node's memory.** `java_memory` of a `Starting` node is `memory_of_persisted_state Coordinating_Only` of the
  stored (so, after E5d, derived) persisted state, so it moves with every non-last write step. In Java the loaded state a
  starting node holds in memory does not change as the writes progress. Nothing observable depends on it (a `Starting` node
  emits nothing). The faithful alternative is to build the memory from the loaded state (the pending write's target); that needs
  `persisted_state_link` reworked, because `position_term startup_position <= on_disk_term persisted` can fail for the target.
  A placeholder memory (ephemeral id only) is the other option. Current decision: keep the derived memory through E5d, consider
  the faithful version as a cleanup afterwards. (The user has not yet confirmed this.) Nothing in E5c or E5d depends on the choice.
  The faithful memory is fixed for the whole startup, so it would remove the `java_starting` splits that the derived memory forces
  in the frame lemmas for `java_with_copies`; it might therefore be easier to do it before E5d. Plan: after E5c, a short read-only
  analysis of the `Starting` link rework decides before or after E5d. Check the case of a one-step start with nothing to write
  separately: it has no pending write, and the loaded state is the one carried in the restart action.
* Naming of the derived quantity ("what the paths guarantee"): `node_guarantee_state` for now.
* Possible renames: the lemma `persisted_link_depends_on_disk` and the theory `Simulation/Disk` (suggested
  `Simulation/Persistence`); the `linked` clause that a running master's persisted state equals `persisted_state_of memory` is
  trivially true since step B but still used (`linkedD(5)`) in about seven theories; removing it is a separate cleanup.
* Possible split of `Copies.thy` (about 400 KB, 7,000 commands) into several theories by invariant family: a mechanical refactor
  that lowers recheck cost and the reading cost of every new agent.

## Facts about the process

* Statements given to agents were wrong about half the time (stale ties, equal term and position, covering states, all-copies
  bound, pair-only guarantee); each time the agent found the true form. No agent has found a statement unprovable.
* jEdit's heap (`-Xmx4g`, ZGC) filled once when the prover saturated the CPU and many theories were required at once; one
  restart with fewer threads fixed it. Ideas for fewer tokens per verification are in
  `isabelle/tools/jedit-mcp/TOKEN_EFFICIENCY.md` (untracked; for a separate agent).
