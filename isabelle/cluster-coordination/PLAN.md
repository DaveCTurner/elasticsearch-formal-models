# Current plan: the persisted state of the `Java/` model

Read `isabelle/CLAUDE.md` and `AGENT_RULES.md` first. This file is the current state and the remaining steps.
`PLAN_recorded_paths.md` is the history (every step's final statements, and the early stages S1 to S3 in detail); read an entry
there only when you need its detail.

## Goal

The Java-level model of Elasticsearch cluster coordination (`Java/Model.thy` and the theories below it) must follow Java
("fidelity is key"). Startup does not write the loaded state atomically (it can fail part-way, one path at a time, in any
order), and a coordinating-only node does not write the loaded state until its first commit. The proofs are safety-only. The
model should carry no ghost data apart from `paths_recorded`. The last planned step removes the stored persisted state
(`paths_guaranteed`) that is now a function of the copies.

## The model now (all committed, all 27 `ROOT` theories verified)

* Lifecycle (`Node_State`): `Never_Started | Started node_paths node_memory_state | Starting node_paths on_disk_state nat | Decommissioned` (the loaded state and the ephemeral ID; the memory of a `Starting` node is `starting_memory`, fixed for the whole startup).
  A start is two steps: `java_to_starting` (bumps the ephemeral id, node becomes `Starting`, in-memory state dropped) and
  `java_finish_start` (`Starting` to `Started`). A start with nothing to write (coordinating-only, or never started) is both in
  one step. A start that writes goes through `Java_Writer_prepareCommit` (= `java_to_starting`), one
  `Java_Writer_completeCommit` per path, and a last step that finishes the start. A failed write poisons the writer and leaves
  the node `Starting`.
* `java_persisted_state` (the accessor) reads: `persisted_state_of memory` for a running master-eligible node,
  `completed_persisted_state` for a running data node (the `AsyncPersistedState` delegate's in-memory state), and
  `node_guarantee_state` (the guarantee state of the copies on the recorded paths) for `Starting` nodes and started
  coordinating-only nodes. There is no stored field (E5d).
* `paths_recorded` (the recorded set): set when a write completes (`recorded := writer_paths`) and by a start that is not
  coordinating-only. The restart contract is `restart_paths_ok` (recorded set empty, or it meets the restart's paths) and
  `restart_contract`/`start_target` (the state a restart reads is `ahead_ok` of the persisted state).
* The persisted state of a node that reads the paths is derived, so every step that changes its copies or recorded paths changes it
  in the same step: one fused lemma per kind of step (T1 a non-last `completeCommit`, T2 the first step of a start, T3 the last step
  of a write, T4 a start that writes nothing and the finish of a start) in `Copies`, `Values` and `Disk` (`simulate_new_state`,
  `simulate_persisted_rise`); `complete_target` (`Model`) is the persisted state that a call's write makes.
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
definitions `59cd9bf`; E5b stored field equals `node_guarantee_state` `30a9e57`; E5c explicit write target `java_write_target` `056651ea`; F faithful `Starting` memory (`Starting node_paths on_disk_state nat`, `starting_memory`).

## Remaining

### E5c: an explicit write target (done)

Done: `java_write_target` and `java_call_target` (`Model`); `prepareCommit`, `caller_contract`, `writer_target_at` and `prepare_shape` use it (`Caller_Contract`); `coord_call_cases`, `coord_write_target`, `coord_write_commit`, `target_startup_bound` read it
(`Copies`). Left for E5d: `writer_target_persisted` and `java_call_target_persisted` still derive the persisted state of the call from the target (many proofs use `java_persisted_state (java_complete ..)` as the target; for a coordinating-only node this is
the stored field and must go), and `pending_shape_ok` is kept (only its first clause is still used; it can be folded into `writer_target_at` and removed). See `PLAN_recorded_paths.md`.

### E5d: remove the field (DONE)

`paths_persisted_state` is gone from `node_paths`; `java_persisted_state` of a `Starting` node or a started coordinating-only node is `node_guarantee_state` (`lifecycle_persisted_state`), and
`java_with_stored`, `java_with_guarantee`, `java_with_persisted_state`, `java_to_starting_keep` and the persisted-state arguments of `java_set`, `java_start` and `java_persist` are removed. The E4b2
proof scheme (the state `mid` after the step with the persisted state unchanged, then the rise) is not available, because for a stored node `mid` is not a state of the model, so the invariants that
read the persisted state are proved by fused lemmas over the state after the step: `copies_ok_node_update` and `recorded_ok_node_update` (any step that changes the lifecycle of one node: every new
copy is an old copy or legitimate relative to the old persisted state, and the new persisted state is the old one or `ahead_ok` of it), with `copies_ok_more`, `recorded_ok_more`,
`lifecycle_mono_more`, `more_persisted_rise` (T1), `copies_ok_to_starting`, `recorded_ok_to_starting`, `values_published_to_starting` (T2), `last_facts` (the state after the last step has the target as its
persisted state: every path of the write holds it and is recorded; `guarantee_state_const`) with `last_rise_holds` (T3), and `java_finish_start_to_starting`, `copies_ok_start`, `values_published_start_reads` (T4).
`complete_target state action` (`Model`) replaces `java_persisted_state (java_complete ..)` as the target of a call, and `writer_target_at` says a start's target is `start_on_disk_state`. The link: `simulate_new_state`
(any new state of a node that reads the derived persisted state, given a legitimate rise and the memory bounds) and `simulate_persisted_rise` (the case in which the memory does not change) in `Disk` replace
`simulate_stored_rise`; the first step of a start goes through `Link.linked_to_starting`; the first commit of a coordinating-only node changes the memory only (`coord_commit_fields`) and the last step of its write
persists the replaced state. `Persisted_State` loses `java_stored_guarantee_step` and `java_guaranteed_field`. New assumption `rise_last` (`last_rise`) of `simulate_call` and `values_published_call`;
new `java_rise_last`. See `PLAN_recorded_paths.md`.

## Open decisions

* **A `Starting` node's memory.** Done (step F): `java_memory` of a `Starting` node is `starting_memory loaded ephemeral`, built once from the state the start reads and fixed for the whole startup; it has `startup_persisted = None` (model-only bookkeeping). `Starting` carries the loaded state and the ephemeral ID rather than the memory. See `PLAN_recorded_paths.md`.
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
