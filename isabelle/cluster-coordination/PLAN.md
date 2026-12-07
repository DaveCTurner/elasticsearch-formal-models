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
  `completed_persisted_state` for a running data node (the `AsyncPersistedState` delegate's in-memory state), and the stored
  field `paths_guaranteed` for `Starting` nodes and started coordinating-only nodes.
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
definitions `59cd9bf`; E5b stored field equals `node_guarantee_state` `30a9e57`; E5c explicit write target `java_write_target` `056651ea`; F faithful `Starting` memory (`Starting node_paths on_disk_state nat`, `starting_memory`).

## Remaining

### E5c: an explicit write target (done)

Done: `java_write_target` and `java_call_target` (`Model`); `prepareCommit`, `caller_contract`, `writer_target_at` and `prepare_shape` use it (`Caller_Contract`); `coord_call_cases`, `coord_write_target`, `coord_write_commit`, `target_startup_bound` read it
(`Copies`). Left for E5d: `writer_target_persisted` and `java_call_target_persisted` still derive the persisted state of the call from the target (many proofs use `java_persisted_state (java_complete ..)` as the target; for a coordinating-only node this is
the stored field and must go), and `pending_shape_ok` is kept (only its first clause is still used; it can be folded into `writer_target_at` and removed). See `PLAN_recorded_paths.md`.

### E5d: remove the field (NOT DONE: blocked, see below; the Cheap variant was taken)

Goal as planned: `java_persisted_state` of `Starting` and started coordinating-only nodes becomes `node_guarantee_state`; remove
`paths_persisted_state` from `node_paths`, `java_with_stored`, `java_with_guarantee`, `java_with_persisted_state` and the
persisted-state arguments of `java_set` (about 90 call sites) and `java_start` (about 90); `running_persisted_state` loses its `stored`
argument; `java_put` loses its if-expression and `java_persist` its on-disk argument.

**Why it is blocked (found by an attempt; the diff is not committed, see the agent report for its place).** The argument removal
itself is mechanical (a script removes the argument from every call site) and so are the definitions. What is not mechanical is that
the E4b2 lemma set cannot "survive by dropping the wrapper". Every call proof of a step that changes what the recorded paths
guarantee is split into two states: `mid`, the state after the step with the persisted state *unchanged* (copies written,
`java_persisted_state mid = java_persisted_state state`, by frame lemmas), and then the rise (`java_with_guarantee mid`; `copies_ok_more_guarantee`,
`recorded_ok_more_guarantee`, `lifecycle_mono_more_guarantee`, `values_published_with_stored`, `simulate_stored_rise`). With the field
gone the persisted state of a stored node is `guarantee_state (java_copies ..) (java_recorded ..)`, so `mid` is not a state of the model:
every frame lemma `java_persisted_state (java_with_copies ..) = java_persisted_state ..` (and the same for `java_with_recorded`,
`java_to_starting_keep`, `java_set`, `java_start`) becomes false for a stored node, and `java_to_starting_keep` (the first step of a start
with the persisted state kept) has no meaning. Also false in the brief: `java_with_stored_persisted_state`, `java_with_persisted_state_same`
and `java_set_nonmaster_same` change statement, not just shape.

**What it takes (estimate, not done).** Restate each invariant's rise lemma as one fused lemma per transition type, over the state
after the step, with the old persisted state and the new copies as hypotheses (for example `copies_ok_with_copies_and_rise`: `copies_ok state`,
`java_started state node`, `stored_node state node`, every new copy is an old copy, below the persisted state or `ahead_any` it, and
`ahead_ok` of the persisted state and `guarantee_state` of the new copies, gives `copies_ok (java_with_copies state node new_copies)`; the proof is the
sum of `copies_ok_set_copies` and `copies_ok_with_stored`, the fusion being that new copies pass through `ahead_trans` like old ones).
The transitions are: (T1) a non-last `Java_Writer_completeCommit` step (copies change, the guarantee rises); (T2) the first step of a start
of a node that is running as a master-eligible or data node (the memory changes to `starting_memory` and the persisted state goes from
`persisted_state_of memory` or `completed_persisted_state` to the guarantee); (T3) the last step of a write of a stored node (copies and recorded set
change, the persisted state goes to the target); (T4) `java_finish_start` of a non-coordinating node (the persisted state goes from the guarantee to `persisted_state_of`
the read state, which is the target). The invariants that read the persisted state of a node are `copies_ok`, `recorded_ok`,
`values_published`, `messages_bounded_ok` (monotone, so easy), `lifecycle_mono` (monotone) and `linked` (`simulate_stored_rise`, about 190 lines,
restated for any state that agrees with the old one except for copies and the persisted state of the node); `derived_ok`, `completed_ok`,
`stale_copies_ok`, `nonstale_agree_ok`, `recorded_meets_ok`, `copies_bounded_ok` and `pending_shape_ok` do not read it and only need their frame
proofs. That is about twenty fused lemmas and the rewriting of the roughly twenty call sites of `java_with_guarantee` in `Copies`, `Values` and
`Refinement`, then `writer_target_persisted` and `java_call_target_persisted` as the E5c report says; each recheck of `Copies` (500 KB) is long.
An alternative that keeps the old proofs: parametrise the five invariants that read the persisted state by a function `pf :: node => on_disk_state`
(`copies_ok_with pf`, defined so that `copies_ok state = copies_ok_with (java_persisted_state state) state`), prove the `mid` lemmas for `pf`, and
discharge the call sites with a rise lemma from `pf` to `pf'`. Either way it needs a session of its own, with the E5d definitions
changed last.

### Cheap variant (taken)

The field is renamed for what it is: `paths_persisted_state` is now `paths_guaranteed` (what the recorded paths guarantee a restart) and
`java_stored_persisted_state` is `java_stored_guaranteed`, documented in `Base`, `Node_State`, `Model` and the README as bookkeeping that is
a function of the copies and the recorded set, and `Persisted_State.java_guaranteed_field` states it: for every reachable state and every
node that reads it (`stored_node`), `java_stored_guaranteed state node = guarantee_state (java_copies state node) (java_recorded state node)`
(together with `java_stored_guarantee_state`, `java_persisted_state = node_guarantee_state`). What is lost: the model state that is not Java state
stays, and `java_with_guarantee` in `Model` still computes it.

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
