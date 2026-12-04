# The contract framework

How a subsystem step is set up in Isabelle. The theories are `Rely_Guarantee.thy` and `Contract_Events.thy`. They
import `Transition_System` only and hold no snapshot content. Local state (`'local`), shared state (`'shared`) and
events (`'event`) are type parameters.

## The statement

A subsystem step says: the implementation model satisfies this guarantee, under this rely, in this environment. The
composite state is the pair `(local, shared)`. A composite step is a local step, or an environment step that
satisfies the rely and leaves `local` alone. The rely may depend on the current local state. The frame comes from the pair.

## Steps, in the order to follow

1. **Local state and local step.** Define the local state (the in-flight records) and the labelled step
   `labelled_step local shared event local' shared'`, where `event :: 'event option` is `None` for an internal step
   and `Some e` for a step that emits an event of the contract. One shared-object effect per step (DESIGN.md
   section 3.1). Define `initial local shared`.
2. **Rely.** Define `rely :: 'local => 'shared => 'shared => bool`: what the environment may do to the blob container and the
   cluster-state register, written from the rely conditions `XX-R<n>` of the contract. Cite their ids. The local state is the first argument so that a condition about the subsystem's own
   records (SH-R1: the blobs this shard snapshot's history lists stay) can be stated. A rely that does not care about
   the local state ignores its first argument.
3. **Instantiate the locale.** `interpretation labelled_rely_guarantee initial labelled_step rely` (the
   unlabelled form is `rely_guarantee initial local_step rely` if the subsystem has no events. The SIP machine uses
   the labelled form with `'shared = unit`, a trivial rely, and no separate contract machine). It provides `composite_step`, `system.reachable` and `reachable_state local shared`.
4. **Guarantee as local and shared parts.** State the guarantee `guarantee local shared` as a conjunction of
   named clauses, each marked: only local, only shared, or mixed. Show `rely_preserves shared_part` (preserved by the rely for every local state) for each shared
   part. The environment obligation is then one of the lemmas `environment_step_local_only`,
   `environment_step_shared_only`, `environment_step_local_and_shared`, `environment_step_with_mixed_part`.
5. **Three obligations.** Prove `guarantee_initial guarantee`, `guarantee_local_step guarantee` and
   `guarantee_environment_step guarantee` separately. Each may assume `reachable_state local shared` and the
   guarantee in the pre-state. (The components never use the `reachable_state` premise in the environment obligation: they prove it for any step that
   satisfies the rely, `*_guarantee_after_rely`.) Conclude with `guarantee_holds`.
6. **Refinement of the contract.** (Not done by the SH, RP and FN components: they prove the guarantee over their own machine and state each contract
   guarantee as a lemma, `sh_g1_...`, `rp_g5_...`, `fn_g2_...`, with no separate contract machine and no `contract_refinement` interpretation. Whether the system layer needs
   one is a question for M5.4.) Interpret `contract_refinement` with the contract's `contract_initial`,
   `contract_step` (the contract's events, with the guarantee as the effect) and the refinement relation
   `abstraction local shared contract_state`. Prove `refines_initial`, `refines_internal`, `refines_visible` and
   `refines_environment` (the relation survives every rely step). `refinement_holds` gives, for every reachable
   state, a reachable contract state related to it. Use the guarantee from step 5.

## A subsystem with no shared state

A contract that is its own machine and shares nothing with the others (the SIP machine) needs no shared state and no
refinement proof. Take `'shared = unit` and a trivial rely (an environment step then changes nothing the machine can see). The
other subsystems only *choose the next event*, so their good behaviour is a hypothesis of each rule that consumes an event
(`sip_rely_input` for SIP-R1 to R3), and every step is a local step. Steps 1 to 5 above apply unchanged
(`labelled_rely_guarantee`, then `guarantee_holds`, with the environment obligation trivial). Step 6 is omitted because there is
no separate contract machine: the guarantee is stated on the machine itself. A refinement proof is needed only when a contract
abstracts a larger implementation (a subsystem that runs over shared blobs).

## Events of two subsystems

A shared event such as `report_shard_generation` is a labelled step with that event in each subsystem, with its own
side of the effect. `joint_event_step first_side second_side` says both sides happen at once with the same shared
effect, and `joint_event_step_first_side` and `joint_event_step_second_side` give each side back. Only the system
layer needs it. Each subsystem is proved on its own side.

## Left out

- Taking a fault outcome: the boundary types in `Boundary_Events.thy` carry the failure constructors, and no step produces one.
- Refinement in the other direction, liveness and fairness: this is a forward simulation for safety only.
- A composite of more than two sides, and the environment's own state (the rely is a relation on `'shared`, indexed by the local state, which it never changes).
- Several instances of one subsystem: use one local state that holds the records, keyed as the model keys them.

## The recipe as the components apply it

The shard snapshotter, the root protocol and the finalizer (`Shard_Snapshotter_*`, `Root_Protocol_*`, `Finalizer_*`) are built alike. A
component imports only data-level theories (`Contract_Events`, `Boundary_Events`, `Repository_Data*`, `Cluster_State`) and no monolithic
theory (`doc/decisions.md` D1, D2). Its five theories, in dependency order:

1. `<Component>_Contract.thy`: the footprint, then the machine. The overview at the head lists the local state, the shared state read
   and written (the footprint), the boundary events, and what is not modelled (failure outcomes, the contract ids left out). Positions of one Java
   call are a datatype with one constructor per effect on a shared object (`Read_history`, `Claim_generation`, `Await_publication`); the
   constructors are named so that they do not clash with the monolith's. The local state and the shared state are records whose fields
   carry the component prefix (`root_store`, `shard_store`, `finalize_store`). One definition per rule, `<verb>_<what>` with the component prefix
   where the Java name would clash (`root_get_repository_data`), each commented with the Java method, lines and the reason for its atomicity.
   Then the labelled step (`*_step`, event `None` for an internal step), `*_initial`, the rely, the guarantee, and
   `interpretation <component> labelled_rely_guarantee`.
2. The rely: one definition per condition named `rely_<component>_<what>` (`rely_shard_confined`, `rely_root_roots_stay`,
   `rely_finalize_expected_stays`), the comment citing the contract ids (`XX-R<n>`) and the component that discharges it, and the conjunction
   `*_rely`. The rely takes the local state first.
3. The guarantee: one definition per clause, marked local, shared or mixed in its comment, and the conjunction `*_guarantee`. A clause about
   a record in flight is a `*_ok` or `*_sound` predicate on the record and the shared state.
4. `<Component>_Rely.thy`: `*_guarantee_after_rely`, the environment obligation for any step that satisfies the rely, reachable or not,
   proved before the rules so that it fixes what the rely must say. `<Component>_Steps.thy` (and `_Writes.thy` when long): a generic lemma
   for "one record changes and the store extends" or "the position changes and the store does not", then one `<rule>_guarantee` lemma per rule
   and `*_step_guarantee`.
5. `<Component>_Guarantees.thy`: the three obligations, `*_guarantee_holds`, and the named guarantees of the contract (`sh_g1_...`,
   `rp_g5_...`, `fn_g2_...`) as consequences, each citing its id. A guarantee that is not modelled is named in the overview.

Lemmas that several components need go in a basics theory named for what it holds (`Repository_Data_References`). Split a theory at
about 700 lines. Avoid the keywords `record` and `write` as variables and fact names.

## What M5.4 needs from the framework, as seen from the contracts

Three components exist and none imports another, so every contract boundary is still an unconnected pair of events and a rely table. The composition has to supply:

- **Joint events.** `Root_requested` / `Root_write_sent` (RP in, FN out) and `Root_answered (Published)` / `Root_published` (RP out, FN in) are different constructors
  of different types; the commit is also SIP's `Receive_finalize_response` side. `Shard_snapshot_result` joins SH and SIP. `joint_event_step` has two sides, and the commit has three
  (RP, FN, SIP): a composite of more than two sides is in "Left out" and is now needed.
- **Environment events as labelled steps.** The `INIT` shard snapshot status (SH in) and the statuses, the `Published` answer and the cleanup list (all events in) are rely steps or state
  copies in the components. To state a rely condition as "the other component does X" the composition needs them as labelled environment steps, with a sum event type (the M4.1 proposal, D5).
- **Discharging a rely.** Each rely conjunct is a relation on the shared state for every environment step. The composition must show that every step of every *other* component satisfies it.
  The generic form is one lemma per component: its step preserves each other component's rely, for the record it does not own. The tables in the M4 reports list which conjunct each other component must
  satisfy; no framework lemma yet turns a table row into a proof obligation.
- **Shared basics.** The write-once rely, the used-UUID and overwrite ghosts, and the step lemmas "one record changes and the store extends" are copied in SH, RP and FN (M4-R report):
  put them in a library locale before DC and RS.
- **No contract machine.** The components' guarantees are over their own state. If a system-level statement quantifies over contract events only, step 6 (refinement) has to be done then.
