# Decision log (unsupervised phase)

From the close of M3 (tag `m3`) the user asked me to carry on without input and review the decisions at the end,
accepting that some rework may be needed. Every decision I make in that period that the user would otherwise have been
asked about is recorded here, newest last. Each entry says what was decided, why, what it cost or risks, and how to reverse
it. Decisions made before that point are in the contract documents, `JAVA_ISSUES.md` and `DESIGN.md` section 18.

Entry format:

- **D<n>: title** (step or milestone, commit)
  - Decision:
  - Why:
  - Risk and how to reverse:

## Entries

- **D1: No monolith in the final model; no decision gate** (user direction, M4.1)
  - Decision: the monolithic model (one global state record, one global invariant) is unacceptable in the final model
    whatever its size. The model must be built from components and their interfaces. The M4.1 decision gate and its
    fallback (factoring the monolith's proofs by effect class) are dropped.
  - Why: the user's direction: the model must match how people reason about the system.
  - Risk and how to reverse: more lines than the monolith, and porting work. Reversal is not intended.
- **D2: Components are built clean-sheet and coexist with the monolith until M6.6** (my decision)
  - Decision: each component gets its own state types and rules in new theories importing only data-level theories. The
    monolith theories are not modified and are not imported by components. They are deleted at M6.6, once the system layer
    proves the headline theorems. Proofs are ported by copying and adapting.
  - Why: the alternative, lifting the monolith's rules through a projection, keeps the monolith primary and puts the effort
    into proofs that are discarded at retirement. Clean-sheet duplicates some proof text but yields the structure wanted.
  - Risk and how to reverse: a component's rules could drift from the monolith's (which M1 and M2 validated against the
    Java). The traceability table is the check. Reversal: keep the monolith and derive components by projection (the
    approach started in M4.1, commits `f0e3d1d`, `8c25226`).
- **D3: Added step M5.4, the system composition** (my decision)
  - Decision: a step at the end of phase S that provides the product of components, shared objects, joint events and the
    assume-guarantee theorem, so the use cases (M6) can cite guarantees without opening any component.
  - Why: the framework of M3.2 describes one component and its environment, and the plan had no step that composes them.
  - Risk and how to reverse: it may need rework once M4.1 to M5.3 show what a component looks like. It is scheduled after them
    for that reason.
- **D4: The session build timeout is 1000 s** (my decision, from the M4.1 report)
  - Decision: `CLAUDE.md` gives `-o timeout=1000` for the full build. The `timeout` option bounds the whole session, and the
    session needs about 65 s and is growing. The per-command timeout for `process_theories` (5 s) is unchanged.
  - Why: the old 60 s would kill a healthy build. A generous bound still catches a hang.
  - Risk and how to reverse: a looping proof is caught later. Lower the number in `CLAUDE.md`.
- **D5: Framework changes are deferred to M5.4** (my decision, from the M4.1 report)
  - Decision: the M4.1 proposals (environment events as labelled steps with a sum event type, dropping the unused
    `reachable_state` premise, a library locale for "one keyed record changes" components) are not made now. M4.1 fitted
    without change. They are reconsidered at M5.4, when the composition needs labelled environment events for joint events.
  - Why: changing the framework while components are being written would force reworking them. The need is concrete only at
    composition time.
  - Risk and how to reverse: components may need a small adaptation at M5.4.
- **D6: The finalize cleanup list is a boundary event emitted by the finalizer** (my decision, M4.3)
  - Decision: the finalizer component fixes the cleanup list at its commit step and *emits* it (a new `Boundary_Events` type,
    added in M4.3); the cleanup tail's records belong to the removal component (M5.1). The contract already had
    `cleanup_list(blobs)` in DC's events in. The finalizer does not own the tail.
  - Why: the tail outlives the finalize and overlaps later operations (SIP-G10), so it is a separate activity, and its
    safety (DC-G2, DC-G3) is DC's.
  - Risk and how to reverse: the event type may need adjusting when DC is built. It is a types-only theory change.
- **D7: The history half of SH-G1 becomes a new guarantee SH-G6** (my decision, M4 contract review)
  - Decision: SH-G6 says the new generation blob is the history it read plus one entry for the snapshot. It is added to the SH
    contract and the status table, not modelled yet, and scheduled with the create use case (M6.1), where the SH record gets a
    history ghost. The system-level sound shard generation clause then cites SH-G6 and FN-G1.
  - Why: the M4.1 component could not state it, it belongs to no other contract, and the delete (M5.1) and the sound shard
    generation invariant both need it.
  - Risk and how to reverse: the M5.1 delete may need it earlier. If so, M5.1 adds the ghost. Drop SH-G6 and state the half in FN if
    that is a better home.
- **D8: Composition needs n-ary joint events and shared views** (my decision, M4 contract review)
  - Decision: M5.4 generalises the joint step to any number of participants (the RP commit has three sides: RP, FN and SIP), unifies
    the root events of RP and FN in one `Boundary_Events` type, and models FN's shard-result view as shared state owned by SIP and read
    by FN. FN-G2's text on the protected set defers to DC-G2, which owns it (fixed at the M5 contract review).
  - Why: the M4 review found each of these as a mismatch between the components and the framework.
  - Risk and how to reverse: M5.4 is the right place because the composition is where they become concrete.
- **D9: Shared ghosts move into a basics theory when the delete needs them** (my decision, M4 contract review)
  - Decision: the UUID supply and overwrite flag, duplicated as ghosts in the components, are extracted into one basics theory by
    the first component that would otherwise add a third copy (M5.1), which migrates the existing components in a
    meaning-preserving commit.
  - Why: the M4-R report found them as the next duplication and proposed one ghost record.
  - Risk and how to reverse: a meaning-preserving refactor of finished components. Revert the commits.
- **D10: Components do not prove a refinement to a separate contract machine** (my decision, M4 contract review)
  - Decision: for SH, RP and FN the guarantees plus the boundary events are the contract. Step 6 of the framework guide
    (contract refinement) is skipped, as it was for SIP. M5.4 reconsiders if the composition needs an abstract machine.
  - Why: no component needed it, and a second abstract copy of each would be pure duplication.
  - Risk and how to reverse: the system layer may want a smaller model of a component. Add the machine then.
- **D11: The delete is split in two steps, and the M5 steps are renumbered** (my decision, before M5.1)
  - Decision: M5.1 is the delete up to `Delete_done` (plus the SIP no-op branch for a covered delete), M5.2 the removal tails (finalize
    tail and delete tail, the protected set, shared blobs), M5.3 restore, M5.4 the system composition (it was M5.3, and restore was
    M5.2). Living documents are renumbered. Closed reports and briefs keep the old numbers.
  - Why: one step for the delete, its protected set, the shared blobs and both tails is too large for one agent.
  - Risk and how to reverse: reports of closed steps cite the old numbers (the mapping is in `steps/README.md`).
- **D12: The delete's soundness hypothesis becomes a rely condition DC-R7** (my decision, M5.1 report)
  - Decision: the delete's guard "the data it reads has a sound shard history" is stated in the DC contract as DC-R7, discharged at the
    system layer by SH-G6 with FN-G1 and, for earlier deletes, DC-G5. It is added to the status table as stated and undischarged.
  - Why: the M5.1 component needs it, no contract stated it, and a rely condition with no named discharger is exactly what the
    contract review is meant to prevent.
  - Risk and how to reverse: if the system layer cannot discharge it, the delete's start rule is too strong. Weaken the guard and the
    delete's proof of the rewritten blob.
- **D13: Index ids are generated fresh, as part of A3** (my decision, M5.1 report; to be confirmed against the Java in M5.2)
  - Decision: the removal of a whole shard or index container (the delete drops them whole) needs index ids not to be reused. A3 is
    extended to say that an index id is a fresh random UUID when an index first enters the repository data, if the Java confirms it
    (M5.2 reads it and records the result in its report).
  - Why: M5.1 found that nothing states it, and dropping a container that a later index of the same id would use is the same shape
    as the stale create retry of JAVA-8.
  - Risk and how to reverse: if the Java reuses an index id, this is a Java issue and a JAVA_ISSUES entry is added.
- **D14: Each component publishes a `protects` footprint, and the system's protected set is their union** (my decision, from the complexity assessment after M5.1)
  - Decision: for M5.4, every component (SH, FN, RP, the delete, the restore component) defines, as part of its contract, a small
    `protects` function from its local state to the blobs it currently relies on, and proves that it is stable under its own steps and
    under any step satisfying its rely. The removal component's abstract protected parameter (M5.2) is then instantiated by the union of
    the footprints plus the blobs the safe data reaches. M5.4 states, as the composition's one cross-cutting clause, that no listed blob
    is in that union. The component briefs for M5.3 (restore) and the composition (M5.4) say so, and M5.4 names the missing footprints in
    the finished components.
  - Why: the protected set is the one fact that every component's rely cites (DC-G2). Left as a clause that reads every component's local
    state it would rebuild the monolith's global protection invariant. With footprints it becomes a union and each component proves
    only its own part.
  - Risk and how to reverse: it adds a definition and a stability lemma per component. If a footprint cannot be stated without the other
    components' state, that component's boundary is wrong and the contract review should say so.
- **Assessment note (after M5.1):** 31,200 lines in 81 theories, of which 15,900 are the monolith to be deleted. Components are 25 to 36
  definitions and 3 to 7 types each, 50 to 65 lines per lemma. No component imports another. Coupling is 22 rely conjuncts, concentrated on
  the protected set. The real test of the architecture is M5.4 and M6, which have not been built.
- **D15: A fixed-but-unemitted removal list is a virtual record at the composition** (my decision, M5.2 report)
  - Decision: the removal component's receive rules require a list to be outside the protected set when it arrives, but the finalizer
    and the delete fix the list at their commit step and emit it as a later step, so another operation can start in between. M5.4 closes
    this by treating a fixed-but-unemitted list as a virtual record in the removal component's rely (the rely conjuncts already forbid a
    listed name from becoming protected), not by changing the components. No component is changed now.
  - Why: the model reflects the Java, where the list is computed after the response and before the removal task starts. The interval is real,
    and the second rely conjunct (a listed name never becomes protected) covers it once the list is counted from the moment it is fixed.
  - Risk and how to reverse: if M5.4 cannot state it that way, merge the emission into the commit step in the finalizer and delete, which
    removes the interval at the cost of a coarser step.
- **D16: The composition is three steps: footprints, system, discharge** (my decision, after M5.3)
  - Decision: M5.4 adds the missing `protects` footprints (SH, FN, RP, delete) as additive theories, M5.5 defines the system, views, step relation, frame
    lemma and the closure theorem with the rely obligations as explicit hypotheses, M5.6 proves those obligations and instantiates the protected set.
  - Why: the components each have their own shared-state record, so the system needs explicit views, and the discharge is a proof effort of its own
    (every pair of components, plus the protection clause). One step would be too large for one agent, and the split puts the cross-cutting proof
    where it can be measured.
  - Risk and how to reverse: M5.5 delivers a theorem with unproved hypotheses, which is acceptable only because M5.6 follows immediately. Merge them if M5.5 shows the
    obligations are few.
- **D17: A restore can fail when a delete races its reads; recorded as a benign observation** (my decision, M5.3 report)
  - Decision: the Java sets `RestoreInProgress` after the master's reads, so a delete started in between can remove blobs the restore is about to read; the restore then
    fails and nothing is corrupted. The model sets the marker at the start (as the contract says). A `JAVA_ISSUES.md` entry JAVA-9 records it as a safety non-issue with
    a usability effect, and the contract RS-G2 is read as "while in use".
  - Why: it is a real difference between the model and the Java, found by reading, and it is benign for safety.
  - Risk and how to reverse: if the maintainers consider it a bug (a restore that fails spuriously), the status of JAVA-9 changes.
- **D18: M5.4 findings are carried to M5.5 and M5.6, no component is changed** (my decision, M5.4 report)
  - Decision: footprints for SH, RP, FN and the delete are built. Three findings stay open for the composition: shard marker blobs are in no stay conjunct (M5.6 adds them to the
    protected union); FN and delete footprints are empty at the emit positions (M5.6 treats a fixed list as a virtual removal record, D15); stability of the RP, FN and delete footprints
    takes the component's guarantee as a hypothesis (fine at the system layer, where each guarantee is proved by the closure theorem first).
  - Why: each is a composition fact, and changing finished components now would force reproofs.
  - Risk and how to reverse: if M5.6 cannot discharge the marker blobs, add a stay conjunct for markers to the SH rely and reprove.
- **D19: The SH confinement rely is weakened to fit the delete; M5.6 starts there** (my decision, M5.5 report)
  - Decision: `rely_shard_confined` forbade any new blob in a shard container, which the delete's shard generation write breaks, so `obligation_shard_confined` was false and the system
    locale unsatisfiable. M5.6 weakens it to confine only the snapshot, data and recorded generation blobs of the shard snapshotter's records and markers, reproves `shard_guarantee_after_rely`,
    and then discharges the obligations. Also recorded: the RP commit is two joint events (Published; later the finalizer report), with the write slot held between them.
  - Why: the conjunct was stronger than the Java needs (the delete legitimately writes fresh-UUID generation blobs), found only at composition.
  - Risk and how to reverse: the weakened conjunct must still support the SH guarantees; if it does not, the SH-R3 text changes in the contract review.
- **D20: The SH confinement rely, as weakened, and what M5.6 left open** (my decision, M5.6)
  - Decision: `rely_shard_confined records shared shared'` now allows, for a blob in a shard container, besides "unchanged" and "removed", one more case: the blob was absent and is a shard generation
    blob whose UUID is used after the step and that no record reads (`record_read_blobs`). Before: `blob_shard blob_name \<noteq> None \<longrightarrow> store' blob_name = store blob_name \<or> store' blob_name = None`.
    The brief's wording (confine only the snapshot, data and recorded generation blobs) was met with a smaller change: existing blobs are still never written, snapshot and data blobs are never new, and only a
    fresh generation blob (the delete's rewrite of a shard) may appear. `record_read_blobs` moved to the contract theory. `shard_guarantee_after_rely` (statement unchanged) now gets the used UUID of a new
    generation blob from the conjunct, and `rely_kept` needs the blob to have been present; the footprint stability lemma uses the new clause (a read blob is never new).
  - Why: the delete writes a generation blob with a fresh UUID in the container of a shard, which the old conjunct forbade, and the proof of `obligation_shard_confined` needs the fresh UUID to be outside the
    records' read blobs (a read generation blob has a used UUID, the delete chose an unused one).
  - Risk and how to reverse: none known; the SH guarantee is reproved. Left open by M5.6, with the hypotheses that stay in `system_obligations`: `obligation_marker_published` (the master's publication
    names a snapshot id with no shard-level blob and an intact generation blob), and the three removal tail conjuncts (`obligation_removal_listed_blobs_unprotected`, `_container_blobs_unprotected`,
    `_containers_unwritten`), with the two list-emission facts. All of them are one invariant: what is on a removal list, or in a dropped container, is dead (never referenced again), and what an entry of the
    master names is live. It needs a live-set invariant across SIP, the data and the lists (A3 for snapshot ids and index ids, JAVA-8), which the monolith had as the protection invariant.

- **D21: A step M5.7 proves the live-set invariant that closes the system** (my decision, M5.6 report)
  - Decision: 21 of 27 obligations are theorems; the other six are one invariant (what is on a removal list or in a dropped container is dead and never referenced again). It gets its own
    step, M5.7, in a new theory (the old `System_Invariant` is the monolith's). If it cannot be proved without an assumption about snapshot-id reuse during a running removal, the step
    reports it as a possible safety bug (JAVA-8 shape) and stops with a precise statement.
  - Why: it is the one place the model's safety argument crosses A3, and one agent should concentrate on it.
  - Risk and how to reverse: may expose a real bug or need a new assumption; either is a result, not a failure.

- **D22: M5.7 encodes A3 for snapshot ids, finds JAVA-10, and stops before the live-set proof** (my decision, M5.7)
  - Decision: the system gets a ghost `system_created` and the create rule of the master takes an id outside it (A3, JAVA-8's fix). The six obligations are not yet discharged, and
    `system_obligations` still assumes them. Reading the Java for the index containers found a second race of the JAVA-8 shape (a create resolves an index id against the safe data
    while a delete is dropping it, JAVA-10). It is assumed fixed as A11 (`README.md`) and is not yet a guard of the create rule.
  - Why: without the A3 guard a reused snapshot id puts a removed blob's derived name (`snap-S`, `meta-S`) back into a shard record's footprint, so
    `obligation_removal_listed_blobs_unprotected` is false in the model, not just unproved. Without the A11 guard `obligation_removal_containers_unwritten` is false in the same way. The proof of the invariant
    is more than one step: it needs also the links from the master's entries and markers to the store (see the report), which the components' guarantees do not give.
  - Risk and how to reverse: the guard of A3 only removes steps, so the closure is unaffected; remove the ghost if the Java keeps the request's UUID (then JAVA-8 is a real bug the theorems cannot cover).

- **D23: The live-set invariant is split into M5.8 (guard, structure, clauses L1, L3, L4) and M5.9 (clause L2, the master-named links, unconditional closure)** (my decision, M5.7 report)
  - Decision: M5.7 estimated 2000 to 3000 lines. M5.8 encodes the A11 guard, restructures the locale so the guarantees and the live set are one induction (`System_Live_Set` before
    `System_Obligations`, the obligations take `live_set sys` as a premise), and proves the clauses that do not need the master's links. M5.9 adds L2 and finishes the closure.
  - Why: L2 needs the monolith's `shard_generation_invariant` argument rebuilt from components, which is the hardest part and deserves its own step; the earlier clauses can be checked first.
  - Risk and how to reverse: the clauses may interlock so that L2 is needed for L1/L3; then M5.8 stops with those clauses as explicit premises and says so.

- **D24: A11 is a guard of the create rule over the containers the delete in flight may drop; preservation of the live set is deferred** (my decision, M5.8)
  - Decision: `sip_alone` requires the indices of a create's shards to avoid `delete_dropped_indices` (by position of the delete: before it has listed the containers, the present
    containers without the indices of the data without the targets; after, the run's listing or fixed list) and `removal_dropped_indices` (the containers left of every record). `System_Live_Set`
    defines `live_set` (L1, L3, L4), the obligations take it as a premise and `system_guarantee_and_live_set` proves it with the guarantees in one induction. Preservation of `live_set` is
    the locale hypothesis `obligation_live_set_preserved`, not proved.
  - Why: the guard before the listing must cover containers that are not yet in the run; the proof of preservation needs links (listed roots below the safe generation at an emission, snapshot-id
    freshness of the lists, the data at the safe generation) that belong with M5.9's links from the master to the store.
  - Risk and how to reverse: the early guard is conservative (more than the Java needs); L3 may need a clause about the data of the safe generation (see the report).
- **D25: JAVA-10's fix is on the create side only** (user direction)
  - Decision: the delete's drop cannot check for conflicting creates, so the alternative fix of excluding in-flight containers at the drop is removed; A11 is a guard on the create rule.
  - Why: user: the drop process has no way to validate the absence of conflicting create-snapshot operations.
  - Risk and how to reverse: none for the model, which already encodes the guard on the create.

- **D26: L4 is proved with a link clause `live_publications`, and Delete's guarantee records that its rewrite blobs are shard-level** (my decision, M5.9)
  - Decision: `live_set` gains a fourth conjunct `live_publications` (a finalize or delete at the position that emits its list has `published <= safe_generation`), proved by `live_publications_step` from
    the monotonicity of `safe_generation` (`sip_step_safe_generation`, using SIP-G5 and the guard of the cleanup rule). `delete_position_ok` gains `rewrite_blobs_in_shards rewrite_map` at the three positions after the
    build of the new data, so that the root blobs of the removal list are exactly the stale roots below the published generation (`delete_removals_root_below`).
  - Why: the list a delete emits was fixed from the shards' listings, but `delete_position_ok` forgot after the build that those blobs are shard-level, so no root-blob bound followed. Strengthening the guarantee is the
    cheapest sound way, and the three rules that re-establish the positions needed one extra conjunct.
  - Risk and how to reverse: none for the model; the strengthening is a consequence of the rules that was already true.

- **D27: L1 is split into L1a (used UUIDs) and L1b (fresh snapshot ids); the UUIDs of a list are made guarantees of the finalizer and the delete** (my decision, M5.9)
  - Decision: `live_used_identifiers` becomes `live_used_uuids` and `live_fresh_snapshots`. L1a is proved (`live_used_uuids_step`). The facts it needs are added to the components, not derived from a store-level
    invariant: `finalize_position_ok` at `Await_publication`, `Report_finalized`, `Emit_cleanup_list` says `shard_generations_used` (the shard generations of the existing data have used UUIDs), established
    when the new data is built from the references of the existing data; `delete_position_ok` at the same three positions says `delete_list_uuids_used` (the index metadata blobs of the old data that the delete drops and
    the listed rewrite blobs have used UUIDs), established at the build from `references_present` of the old data and `listing_ok`.
  - Why: the option "derive from RP-R3" needs a store-wide invariant on every stored root data blob, which in turn needs the writers' guarantees about data written; the components already hold the evidence at the
    position where the data is read or built, and only forgot it afterwards, so carrying it is a conjunct per position (the same shape as `rewrite_blobs_in_shards`, D26).
  - Risk and how to reverse: none for the model (consequences of the rules).
- **D28: Unfinished steps are continued, not split into new step ids** (user direction)
  - Decision: M5.7 to M5.9 were not meaningful subdivisions; they were continuations of M5.6 with an unchanged goal. The step index shows one row, M5.6, in progress, with the three briefs as attempts. COMMON.md now says: continue an unfinished step under the same id, and split only for a real subdivision of the work with its own deliverable.
  - Why: user: it is hard to keep track if each milestone keeps adding more.
  - Risk and how to reverse: the briefs and reports keep their M5-7/8/9 names, which are now attempt names; the mapping is in the M5.6 row.

- **D29: The identifier supplies are not split further** (my decision, M5.9, on the coordinator's design input)
  - Decision: snapshot ids keep `system_created`, blob UUIDs keep `chosen_uuids`; L1 is already per kind (L1a, L1b, D27). No ghost for index ids.
  - Why: the UUID obstacle was a missing carried fact in the components (D27), which a per-kind supply would not have supplied; index ids are reused (A11/JAVA-10), so the L3 clauses are about where an id is named, not whether it was minted.
  - Risk and how to reverse: none; a per-kind index ghost can be added later as an extra conjunct if L3's proof shows a use.
- **D30: "Large" is not a reason to stop** (user direction)
  - Decision: a proof of a couple of thousand lines with a 30-way case split is normal in this model. Agents must not stop, split a step or defer a clause because it is large. The only
    acceptable stops are a genuine blocker (a false statement, a missing fact that needs a design decision, a Java question) reported as such, or the step being finished.
  - Why: user: that is expected here and is not a reason to stop.
  - Risk and how to reverse: a very long single session; agents commit after every build, so nothing is lost.

- **D31: The SIP guarantee gains `executing_queued`: while a delete executes, every shard of every entry is queued** (my decision, M5.6)
  - Decision: `sip_guarantee` has a fourth conjunct `executing_queued`, proved preserved by every rule (`executing_queued_preserved`) from the queueing and exclusion clauses. The delete starts only when no entry
    is writing, which with `queued_shards_follow_active` means there is no entry, and the entries created during the delete are queued until it ends.
  - Why: L1b and L3 need that while a delete runs no shard snapshot of an entry has written a blob, so a blob a delete lists is not that of an entry.
  - Risk and how to reverse: none, a consequence of the rules.

- **D32: The links between entries, markers, the finalize and the store are system-level clauses in `System_Snapshot_Links`, apart from what a component already states** (my decision, M5.6)
  - Decision: `snapshot_links` (a conjunct of `live_set`) holds `live_entries_created`, `link_finalize_created`, `link_finalize_slot`, `link_delete_slot`, `link_markers` and `link_store`, proved preserved by every step
    (`snapshot_links_step`). The data node's side needed no new clause: every position of a shard snapshot already says `shard_assigned` (a marker names it), so `shard_record_marker` reads it from the guarantee.
  - Why: each link relates the master's entries (no component state of its own beyond SIP's guarantee) to the finalize, the markers and the store; none belongs to one component's guarantee. The M5-9 design note on L2 asks for the
    components to state what they can, and these are the ones that remain.
  - Risk and how to reverse: none, consequences of the rules.

- **D33: L1b is proved from the links, the delete's listed blobs (`live_delete_listed`) and L3** (my decision, M5.6)
  - Decision: `live_delete_listed` (a conjunct of `live_set`) says the blobs a delete has listed (root listing and shard listings, by position) are named after snapshots that are minted and have no entry. It is
    established at the listing from `present_blob_dead` (while a delete holds the write slot, a present blob named after a snapshot is the blob of a snapshot with no entry: the finalize does not hold the slot, and
    `executing_queued` keeps every shard of an entry queued) and carried because entries gain only fresh ids. `live_fresh_snapshots_step` uses it for the delete's list, the container clause L3 for the blobs a tail finds
    in a dropped container, and nothing for the finalize's list (it names no snapshot).
  - Why: this is the argument that a listed blob stays unreachable: its snapshot id was minted once and no later create mints it again (A3).
  - Risk and how to reverse: none; the clause is a consequence of the rules. L3 is still a locale hypothesis, so L1b is proved under it.

- **D34: A finalize or delete that has reported names no index in L3** (my decision, M5.6, a false statement corrected)
  - Decision: `finalize_indices` and `delete_indices` are empty at `Emit_cleanup_list` and `Emit_removal_list`.
  - Why: the clause was false. A finalize F reports, the master frees the write slot, a delete D of the snapshots that hold index X runs to its end while F's list is still to be handed over, and D's list names the
    container of X; F's new data still names X. F at that position writes nothing and protects nothing (`finalizer_emit_protects`), so nothing is lost: the clause only has to cover the positions that write or protect.
    The same holds for a delete that has reported and a later delete.
  - Risk and how to reverse: none; the obligations of the tails read the footprints, which are empty at those positions.

- **D35: The A11 guard covers the interval in which the master has started a delete that has no request yet** (my decision, M5.6, a gap in the guard found while proving L3)
  - Decision: the create rule's guard uses `delete_guard_indices`: with no delete in flight (`system_delete = None`) it is `started_delete_dropped_indices`, the containers that the delete with a `Delete_started` entry will drop from
    the data of the safe generation, which is the expression the delete's guard has at its start. With a delete in flight it is `delete_dropped_indices` as before.
  - Why: between the master's start of the delete (SIP `Delete_started`) and its request to the delete (`begin_delete_snapshots`) a create can resolve an index id against the safe data and reuse an id that the delete then drops,
    which is the trace of JAVA-10 (the model had the guard only from the delete's position on). The guard only removes steps. The proof that every entry avoids the containers a record takes needs it.
  - Risk and how to reverse: none (more guard only), and it is the same assumption as A11, now for the whole executing interval.

- **D36: The start of a delete and its request are one step for creates; the D35 guard extension is removed** (user direction, an Elasticsearch maintainer; supersedes D35)
  - Decision: the start of a delete runs on the master-service thread at the end of the cluster-state update that starts it, and a create needs the master-service thread to compute its ids, so no create runs between the
    master starting a delete and the delete receiving its request. In the model the two are separate steps (`sip_alone` for the request that starts the delete, the joint `delete_request` for its request), so the rule
    `sip_alone` has the guard `sip_create_ready`: a create is not taken while a delete is started and the slot is not yet the delete's. `started_delete_dropped_indices` and `delete_guard_indices` (D35) are removed and the guard on
    the index ids is `delete_dropped_indices` as before D35. The delete's data read happens later, asynchronously, and the window from that read to its commit is the confirmed JAVA-10 bug (issue 167974).
  - Why: the interval D35 guarded does not exist in the Java as far as a create is concerned. The guard removes steps only.
  - Risk and how to reverse: none (D35 was more guard than needed). The JAVA-10 note of D35 is corrected in `JAVA_ISSUES.md`, not rewritten.
- **D37: JAVA-10's alternative fix (delete-side, at the commit) is recorded; the model keeps the create-side guard for now** (my decision, user's alternative fix)
  - Decision: the maintainer proposed re-checking the cluster state at the RepositoryData write and removing from the drop set any index id in `SnapshotsInProgress`. It is recorded in JAVA-10
    as an alternative fix. The model keeps A11 as the create-side guard until the maintainers choose a fix.
  - Why: the live-set proof (L3) is built on the create-side guard. Modelling the delete-side fix needs a create rule that resolves index ids against the safe data and a decision on the
    interval between the register commit and the safe-generation update. Both are real work, and the choice of fix is the maintainers'.
  - Risk and how to reverse: if upstream adopts the delete-side fix, the traces differ (creates may reuse the id, the container is kept), so L3 and the A11 guard are reworked: the guard becomes a
    filter on the delete's dropped containers at the commit, and the create rule gains `resolve_new_indices`. Reverse by rewriting A11 and the guard.
- **D38: The model assumes the delete-side fix for JAVA-10; supersedes D37** (user direction, an Elasticsearch maintainer)
  - Decision: the maintainer prefers the delete-side fix (re-check the cluster state at the `RepositoryData` write and preserve index ids mentioned in `SnapshotsInProgress`) and sees problems with doing
    the check at create time. A11 in README is rewritten. The model drops the create-side guard (M5.8), filters the delete's dropped containers at the commit, and gives creates the Java's
    resolution of index ids (an existing id from the safe data, else fresh, A3 for index ids).
  - Why: user direction. It is also a fix that does not depend on the create's view being current.
  - Addendum (user): the create is assumed to resolve against the safe `RepositoryData` current when its cluster-state task runs. If the Java does not guarantee that, it is a separate bug.
  - Risk and how to reverse: rework of what L3 was built on (it was proved partly on the guard). The new L3 should be easier: a dropped container is named by no entry at the commit, and a later create cannot name it.

- **D39: The create-side A11 guard is removed; the delete's commit preserves the index ids of the entries; creates resolve index ids as the Java does** (user direction, D38; encoding)
  - Decision: `delete_dropped_indices`, `removal_dropped_indices`, `present_indices`, `remaining_indices` (System_Steps) and the guard conjunct of `sip_alone` are removed, with D36's `sip_create_ready` (it only existed
    for the interval the guard had to cover). The delete's event `Delete_published result preserved` carries the index ids that `SnapshotsInProgress` mentions at the commit; `delete_removals` excludes them from the
    containers to drop (`removed_containers .. - preserved`), and the rule `root_publish_delete` fixes `preserved = entry_indices (system_sip sys)`. The delete does not import SIP: the set is an event parameter.
    `delete_position_ok` says `exists preserved. removals = delete_removals ... preserved` after the commit, and the unreferenced property `forall published preserved` before it.
    A create takes index ids by `create_indices_ok`: each is an id of the safe data (the data at the master's safe generation, read at the step), an id of an entry, or an id outside the new ghost
    `system_minted_indices` (A3 for index ids, A11), which the create extends.
  - Why: the maintainer's chosen fix (D38). The create reads the safe data current at its step (maintainer's answer to the question whether it can read the old data after the commit).
  - Risk and how to reverse: L3 is restated (below); the earlier proofs that did not use the guard were unaffected (L4, L1a, L1b built unchanged apart from the arity of `delete_removals`).

- **D40: A create does not run between the commit in the register and the master's update of its safe generation** (user direction, maintainer's answer, encoding)
  - Decision: `create_indices_ok` also requires `generation (system_metadata ..) = safe_generation (system_sip ..)` for a create that takes index ids. In the model the commit in the register (`root_publish_*`) and the master's update of
    the safe generation (`finalize_report`, `delete_report`) are separate steps; between them the safe data the master holds is the old data while the register has the new generation, and a create there would read stale data.
  - Why: the Java commits the root generation in one cluster-state task and a create is a cluster-state task that reads the safe data current at that time (maintainer), so the interval is not visible to a create. The guard removes steps only.
  - Risk and how to reverse: none. If the Java reads the data before the task (the cached `RepositoryData` captured at submission, `SnapshotsService.java:372-390`, with a resubmission when the repository metadata changed,
    lines 2073-2093), a create can in principle resolve against data that is one commit behind; that is not part of JAVA-10 and is a candidate separate issue (reported in the M5-9 report, not added to `JAVA_ISSUES.md`).
- **D41: The repository's local view of the repository data (cache, `metadata`, `latestKnownRepoGen`) is a later milestone, M17** (user direction)
  - Decision: the model keeps treating "the safe data now" as atomic and current (A11, D40). Modelling the in-memory `BlobStoreRepository` state (the non-atomic `updateState`, the cached
    `RepositoryData`, best-effort mode, the create's capture and read) is its own milestone M17, after the takeover milestone M11. It is numbered after M16 to avoid renumbering and may run before M15.
  - Why: user: it probably deserves its own milestone, later on.
  - Risk and how to reverse: until M17 the theorems depend on JAVA-12's fix and JAVA-6's baseline (both recorded).

- **D42: A restore that starts resolves its snapshot in the data of the master's safe generation** (my decision, M5.6; RS-R5 encoded)
  - Decision: the rule `restore_marker` has the guard `restore_starts_safe`: a restore record that is new in the step holds `repository_data_at store (safe_generation sip)`. The component `restore_start` takes the generation as a free parameter
    (RS-R5 says the composition fixes it to the safe generation); without the guard a restore could resolve a snapshot in an old generation whose root blob a delete's tail has not yet removed, and its footprint would then protect blobs on
    a removal list, so the removal obligations would be false in the model, not only unproved.
  - Why: the footprint of a run is a function of the data it holds, so the proof that a dropped container is unprotected (L3) needs the data to be the current one. SIP's `start_restore` (a snapshot of a started or waiting delete is refused)
    and `delete_request_allowed` (a snapshot with a restore is not a target) then keep the snapshot in every later data while the restore runs.
  - Risk and how to reverse: the guard removes steps only. In the Java the restore reads the repository data before the cluster-state task that sets the marker (D17, JAVA-9), so a restore can run on data one commit behind; that is the
    same window as the create's (the candidate separate issue in the M5-9 report) and only makes the restore fail, since its reads find removed blobs. The guard hides that failure from the model; reverse by dropping the guard and
    restating the restore clause of L3 as a rely on the data of the run.
  - Addendum (M5.6, second session): the guard also requires `generation register = safe_generation`, as the create's guard does (D40): the restore start is a cluster-state task, so it never sees the interval between the commit and the master's update.
- **D43: L3 is proved from the monotonicity of the set of live indices; the obligations follow from L3 at the after-state** (my decision, M5.6)
  - Decision: see the M5-9 report. `live_indices` collects every index id a component names; one lemma says a step adds only the indices of a create; a dropped container is outside it and minted, and a create may not take such an id (`create_indices_ok`).
    Links (`System_Container_Links`) say where a component first gets an id. The container obligations use L3 at `sys'` (the tails do not move) and a state lemma that a footprint blob in a container has the container's index in `live_indices`.
  - Why: it replaces a per-component, per-clause case analysis of L3 by six small set inclusions, and the obligations need no step induction.
  - Risk and how to reverse: none for the model; it is a proof structure. The links must each be preserved by the 20 rules.
- **D44: Restores that never fail for missing objects in the owning cluster are a later milestone, M18** (user direction)
  - Decision: a running restore in the cluster that owns (has write access to) the repository should not fail because objects are missing, and a restore that cannot be served should fail before shards are
    created (JAVA-9: failed recoveries leave the cluster `red`). This is not repository corruption, so it is deferred to M18, after the takeover milestone M11. Until then the model assumes JAVA-9's fix
    (`restore_starts_safe`, D42) and RS-G2 is read as "while in use".
  - Why: user: model it eventually, defer it.
  - Risk and how to reverse: until M18 the theorems depend on JAVA-9's fix.
- **D45: Agents work in the shared tree and leave unfinished proofs there** (user direction)
  - Decision: no scratch directories or sessions. An unfinished proof is committed as a WIP theory not yet in `ROOT`, with a message saying what fails, so another agent can complete it. Written into `steps/COMMON.md`.
  - Why: user: if an agent gets stuck with an incomplete build, another agent can bring it to completion if it is in the shared path.
  - Risk and how to reverse: WIP files can accumulate; the review step lists any theory that is not in `ROOT`.
- **D46: The M5 reorganisation runs early, between M5.6 agents** (user direction)
  - Decision: when the running M5.6 agent stops, a fresh agent does the reorganisation part of M5-R (split the 800-plus-line theories by topic, write `doc/system-digest.md`, no change of any statement)
    before M5.6 resumes. M5-R then reviews the rest briefly at the end of M5.
  - Why: agents on M5.6 run out of context reading very large theories (`System_Snapshot_Links` is about 2,500 lines).
  - Risk and how to reverse: the split moves lemmas the M5.6 report names; the M5-R agent updates that report. Reverse by reverting the split commits.
- **D47: A generated theory index from Isabelle's theory export, regenerated at the end of each agent run** (user direction)
  - Decision: `scripts/make_theory_index.py` builds the session with `-o export_theory` (removing this session's heap and database only) and writes `doc/theory-index.md` and `doc/index/<Theory>.txt`
    (kind, name, line range). Agents grep it instead of reading whole theory files. A little drift is accepted; agents regenerate it at the end of their run (`steps/COMMON.md`, `CLAUDE.md`).
  - Why: user: agents run out of context reading large theories; Isabelle already has the entities and source positions in its session database.
  - Risk and how to reverse: tested only on a toy session so far (143 generated entities for one datatype, reduced to 12 by a filter); the cost and output size for the full session are unknown. The
    M5-R reorganisation agent runs it first and reports the time and size. Remove the instruction from `COMMON.md` if it is too slow.
- **D48: The growth lemmas live in a second session over `growth/`; `finalize_indices` carries the existing data from its read** (my decision, M5.6)
  - Decision: `System_Index_Growth` is developed in session `Snapshots_Growth` (parent `Snapshots`, directory `growth`), because two sessions cannot share a directory and rebuilding `Snapshots` takes two minutes; it is merged into `Snapshots` when the L3 chain is complete.
    `finalize_indices` at `Write_snapshot_metadata` is the results' indices, the metadata's indices and the indices of the existing data, so the growth of the finalize needs no link from the position's `existing` to the store.
  - Why: the growth lemmas become component-level facts about one read, and the system level needs only that the read happens at the register's generation.
  - Risk and how to reverse: none for the model; a proof structure. If the session split is unwanted, move the theory and list it in the `Snapshots` session.


- **D49: The growth theory is merged into `Snapshots`; the System_* theories are split by topic into import chains** (my decision, M5-R)
  - Decision: `System_Snapshot_Links`, `System_Live_Set` and `System_Writers` are split into theories of under 800 lines named for what they hold, and `growth/System_Index_Growth` becomes three theories of the `Snapshots` session; the session `Snapshots_Growth` is deleted (supersedes D48's session split).
  - Why: agents ran out of context reading 1,400 to 2,500 line theories, and two sessions made the M5.6 loop more complicated. A chain of imports keeps the dependency order trivially correct; no statement changed (`scripts/compare_statements.py`).
  - Risk and how to reverse: none for the model; imports are wider than needed, so a late edit rechecks all later theories of the chain.

- **D50: The register's generation and the operations' expected generation are two links, not one; LIM is proved as `live_indices_step`** (my decision, M5.6)
  - Decision: link B is `link_results` (results of a snapshot name keys of its entry and only created snapshots; uses a new `entry_keeps` relation, because `entry_grows` does not say that an entry's key set stays the same). Link C is two links: `link_register_safe` (a finalize at its report or a delete at its report holds the register's generation; otherwise the register equals the safe generation) and `link_expected_safe` (a finalize or delete that has not sent its write expects the safe generation). Their consequence is `expected_is_register_generation`. The finalize and delete shapes are `finalizer_step_*` and `delete_step_*` lemmas in `System_Generation_Links`; `live_indices_step` (System_Live_Indices) says an index of `live_indices sys'` is in `live_indices sys` or is not minted.
  - Why: a link about `expected` alone cannot be preserved at a report (the safe generation moves while another operation could still hold an expected generation); the write-slot exclusion (`slots_exclusive`) closes that.
  - Risk and how to reverse: none for the model; the links are proof aids with no Java counterpart. `link_results` needs `live_entries_created` and `system_guarantee` (distinct snapshots) as hypotheses of its step lemma.

- **D51: `link_restore_data` is a lemma from four links, not a link; the rows of the running restores are tracked in the register data** (my decision, M5.6)
  - Decision: the restore rows are kept by four links in `System_Restore_Links`: `link_restores` (the restores of the restore component are counted in the master's restores, one marker per run), `link_delete_targets` (a delete that has not reported holds the started entry of its targets), `link_old_data` (a finalize or delete that has sent its write holds the register's data as its old data), and `link_restore_rows` (every index of a running restore has a row of the restore's snapshot in the register's data). `link_restore_data` is then the lemma `link_restore_data_holds` (new data of a delete = old data minus targets, and the snapshot of a running restore is not a target). All four go into `live_set`.
  - Why: the alternative (state the row on the delete's run only) needs the register data as well, at the creation of the run, and needs K at every restore start. With `link_restore_rows` a restore start needs only `restore_starts_safe` (the run data is the register data), and the commit of a finalize or delete needs only the old data link; the delete-specific part becomes one lemma with no step analysis. The old-data link cannot be read off `delete_position_ok` (the rely no longer keeps the old generation blob once the request is sent), so it is a system link, kept by "the register generation changes only at a publication" (`system_step_register_cases`) and by `register_data_kept`.
  - Risk and how to reverse: none for the model; proof aids with no Java counterpart.

- **D52: part 1 of `obligation_marker_published` is a lemma from `link_shard_blobs` and `link_marker_unique`; the locale keeps `obligation_marker_previous`** (my decision, M5.6)
  - Decision: `System_Settled_Links` adds `link_shard_blobs` (a shard snapshot blob in the store implies a marker for it, or every entry of the snapshot has the shard absent or `Shard_success`) and `link_marker_unique` (a marker of a shard agrees with the generation the entry holds as `Shard_init`). Both are in `live_set` (appended last) and preserved in `system_guarantee_and_live_set`. The false link of the seventh session (a blob implies a marker) is replaced by `link_shard_blobs`, because the shard's report removes the marker. The SIP facts are `sip_step_entries_settled` (a settled shard never returns to queued or init) and `sip_step_entries_started` (an init shard was init with the same generation or queued). `live_set` moved from `System_Dropping_Containers` to the end of `System_Settled_Links`. The locale hypothesis `obligation_marker_published` is replaced by `obligation_marker_previous` (the second conjunct only) and `obligation_marker_published` is a lemma in the locale context.
  - Why: the marker with a different `previous` for the same shard would otherwise break the argument, so uniqueness is a link; the move of `live_set` lets the clause be in the live set that the obligations take as a premise.
  - Risk and how to reverse: none for the model; proof aids with no Java counterpart.
- **D53: The finalizer takes its shard generations from the entry's statuses at finalization, as the Java does** (my decision, from the tenth-session finding, checked against the Java)
  - Decision: the Java finalization reads the current entry from the cluster state (`SnapshotsService.java:2383`, `SnapshotsInProgress.get(clusterService.state()).snapshot(snapshot)`) and builds its
    shard generations from that entry's `ShardSnapshotStatus` values (`SnapshotsServiceUtils.buildGenerations`, lines 284-305). Those statuses include the rewrite that a finished snapshot applies
    to the earlier entries' statuses (`rewrite_generations` in the model). The model's finalizer takes its results from `system_results`, written once when a shard reports, so an interleaving
    exists (S2 `Shard_success g2`, later S1 builds on `g2` and finishes first with `g1'`, S1's finalize rewrites S2's entry to `g1'`, S2 finalizes with the stale `g2` from `system_results`)
    in which the model's finalizer overwrites the data's `g1'` with `g2`. The Java does not. The model is changed: the finalizer's results at `finalize_request` are the entry's `Shard_success`
    generations at that step, not `system_results`. The consequent link B and the `system_results` ghost are reviewed; drop or keep them only as far as still needed.
  - Why: fidelity to the Java. The natural link 'an entry with `Shard_success g` implies `system_results .. = Some g`' is false in the model because of this difference, not in the Java.
  - Risk and how to reverse: some downstream proofs (FN guarantees about the results, link B, the result record) change. Reverse by restoring `system_results` as the source, which reintroduces the regression interleaving.
- **D54: D53 implemented: `Finalize_start` carries the entry's shard results; the finalizer view has no results field** (my decision, M5.6)
  - Decision: `Boundary_Events` now holds `shard_results` and `finalize_request = Finalize_start snapshot_id generation shard_results`. The SIP rule `begin_finalize_snapshot` sends `entry_shard_results entry` (new, in `Snapshots_In_Progress`: the `Shard_success` generations of the entry at that step). `finalize_start` takes those results as a parameter (guard `finalize_results_ok` unchanged). The field `finalize_results` of `finalize_shared` and its view value, `finalizer_step_results` and the hypothesis of `finalize_view_inject` are gone. `finalizer_step_shape`, `finalizer_step_indices`, `sip_step_send_finalize_entry` (now also gives `request_results = entry_shard_results entry`) and the live-indices proofs use the request's results; `finalizer_step_live` no longer needs `link_results`. The ghost `system_results` and `link_results` (link B) remain in the model and the live set; nothing in the finalizer reads them.
  - Why: D53 (fidelity to `SnapshotsService.java:2383` and `buildGenerations`).
  - Risk and how to reverse: statements changed only where `Finalize_start`, `finalize_start` and `finalizer_step` occur (compare_statements). Everything else builds unchanged.
- **D55: A plain-language invariants document is part of the M5 review and is kept current by later reviews** (user direction)
  - Decision: `doc/invariants.md` presents the safety argument as invariants with their meaning, what they tie together, why they are needed, the assumption that makes them true, a breaking interleaving and where they are likely
    to change. It is written in M5-R after M5.6 finishes (brief in `steps/M5-R.md`) and updated by each later milestone review (`steps/REVIEW.md`).
  - Why: user: invariants are implicit in the Java, extremely hard to design, and likely to change as use cases and failures are added, so they need to be explained once and tracked.
  - Risk and how to reverse: it can drift from the theories; the review step is the check. Drop the review requirement if it proves too costly.
- **D56: The held-generations invariant is one mutual induction, not three links; lemma P goes first** (my decision, twelfth-session reassessment)
  - Decision: marker part 2 (`obligation_marker_previous`) and the list obligations (`listed_blobs_unprotected`, `finalize_list_unprotected`, the list half of `delete_list_unprotected`) are one invariant: a
    shard-generation blob that an entry, a marker, a shard record, or an in-flight finalize or delete holds is never named by a removal record (the cleanup lists avoid the generations other entries hold
    only because `rewrite_generations` re-bases their `Shard_init g1` to the finalized snapshot's `g'`, and the delete's case works the same way through `rewrite_updates`). It is proved as one clause in one
    induction over `system_step`, of the shape: every generation held by an entry, a marker, a shard record, or an in-flight finalize or delete is the generation of the data at the safe generation, of the data in
    flight, or of a reported shard blob write; plus persistence of the corresponding blobs. The agent's estimate is about six new links and 2,500 to 3,500 lines, comparable to all of M5.6 so far. The
    alternative offered (accept the list obligations as the declared rely of the removal tails) is not taken: it would leave `system_guarantee_holds` conditional, and this invariant is the real safety
    argument for shard generation blobs (the monolith's `shard_generation_invariant`, about 4,000 lines).
    Lemma P and the container obligations are independent of it and go first.
  - Why: size is not a reason to stop (D30), and the unconditional closure is the goal of M5.6.
  - Risk and how to reverse: a long run of work; if the clause turns out false in some case, restate it where the evidence says. Fall back to the declared-rely alternative only if the user agrees.
- **D57: `wellformed` is spelled out, never `wf`** (user direction)
  - Decision: `wf` also means well-founded in Isabelle, so names such as `data_wf`, `link_data_wf`, `finalize_data_wf`, `delete_data_wf`, `store_wf`, `delete_wf` and the theory `System_Data_Wf` are renamed to use `wellformed`. The rule is in CONVENTIONS.md section 1.
  - Why: user: `wf` is ambiguous between well-formed and well-founded.
  - Risk and how to reverse: a meaning-preserving rename touching theories, ROOT, the digest and the theory index; do it as one commit at a clean point, with a statement comparison (renaming only).
- **D58: Lemma P is proved from `link_data_wellformed`; the container obligations are theorems** (my decision, M5.6)
  - Decision: `link_data_wellformed` (in `live_set`) says root blobs hold data whose shard generations are for indices of the data, and that the positions holding data hold such data. With it lemma P (`protected_blob_index_live`) gives that a protected blob in an index container has a live index. `live_set_step` (the live set is preserved without the removal obligations; three restore links now assume only `root_guarantee` at the new state) lets the removal environment use the live set after the step, so `obligation_removal_container_blobs_unprotected` is a theorem, and the container half of the delete list obligation is `obligation_removal_delete_list_containers`.
  - Why: the container obligations are independent of the held-generations invariant (D56).
  - Risk and how to reverse: none for the model; proof aids.

- **D59: the two emission obligations are removed from the locale, not proved** (my decision, M5.6; coordinator to confirm)
  - Decision: `obligation_removal_finalize_list_unprotected` and `obligation_removal_delete_list_unprotected` said that the list a finalize or a delete emits avoids the protected set, so the guard of `removal_create_record` does not block the emission. No proof used them. A blocked step is not a step, so the safety result does not need them; that the emission is never blocked is a progress property, outside the scope (feedback: safety, not liveness). They are deleted from `system_obligations`, which keeps `obligation_marker_previous` and `obligation_removal_listed_blobs_unprotected`.
  - Why: unused hypotheses; discharging them is the same work as P1 for the lists, which is needed anyway for the two that remain.
  - Risk and how to reverse: if the coordinator wants the non-blocking statement, restate it as a theorem once P1 for the lists is proved (it is the list-shape lemma applied to the emission).
  - Coordinator confirmation: accepted, under the safety-only policy (no liveness, no non-vacuity demonstrations). The M5.5 report already noted the closure does not use them. Caveat recorded: these two were the only formal evidence that the emission step is not blocked by the removal tails' receive guard; if the guard never held, the removal tails would never run and their results would be vacuous. Fidelity to the Java (D15, D18) is the argument that the emission happens. Reinstate them via P1 for the lists if that ever matters.
- **D60: Making the SIP commit atomic with the register's safe-generation update is deferred until M5.6 is done** (my decision, invariant review)
  - Decision: in the Java the commit is one cluster-state task (`BlobStoreRepository.java` L3221-3262: set `generation` and `pendingGeneration`, apply the state filter, re-base the entries via
    `updateRepositoryGenerationsIfNecessary`, L3395-3425). The model splits it into `root_publish_finalize` / `root_publish_delete` followed later by `finalize_report` / `delete_report`, and
    the window between them produces `link_register_safe`, `link_expected_safe` and the D40 and D42 guards. Making the SIP commit a participant of the root-publish step (one joint step; for the
    delete, split `finish_delete_state` into the commit part at the register step and the removal part at the report) would drop those, for an estimated 300 to 600 lines. It is a large refactor
    of the finalizer and delete positions, so it is not done in the middle of M5.6. To decide after M5.6, ideally before the fault milestones, which would otherwise carry the window.
  - Why: the review of the invariants against the Java found it; the cost is the interruption.
  - Risk and how to reverse: none now. The guards D40 and D42 stay and model the atomicity until then.
- **D61: Faster builds: `threads=8 -o parallel_proofs=1` and a `process_theories` loop for new theories** (my decision, from the user's request for a faster feedback loop)
  - Decision: measured on the 12-core development machine in M5.6, a full clean rebuild of `Snapshots` takes 47 s with `threads=4 -o parallel_proofs=1` and 37 s with `threads=8 -o parallel_proofs=1`, against about 2.5
    minutes with `threads=1`. A new theory in `wip/` (not in `ROOT`) importing `Snapshots.<Theory>` is checked in about 8 s (heap load about 7 s, theory about 1 s) by
    `process_theories -d . -D wip -l Snapshots` with the same `-o` options as the build. `CLAUDE.md` and `steps/COMMON.md` are updated.
  - Why: agents were spending about 40 minutes before their first commit, mostly in 2.5-minute full builds (a transcript trace of one agent: 10 builds, 6 failed).
  - Risk and how to reverse: more threads use more memory (not observed to matter on this machine) and may change timings; revert to `threads=1` in `CLAUDE.md`. A previous report that `process_theories` does not work for a new theory
    was an option mismatch or the wrong logic: with `-l Snapshots` and identical options it works.
- **D62: `process_theories` uses one thread; the build needs `-b`; the build timeout is 300** (user direction, then measured)
  - Decision: the user explained that `threads=1` was there so that, in `process_theories`, a looping command is the last line of the log; it does not belong in `build`. Measured in M5.6: plain `isabelle build -D .`
    writes NO heap image for `Snapshots` (nothing depends on it), so the next `process_theories -l Snapshots` builds one itself, at its own thread count (2.5 minutes at one thread); that was the 'rebuild' seen in earlier tests, which I had
    wrongly put down to option mismatches. With `isabelle build -b` the heap (about 78 MB) is written and `process_theories` at `threads=1 -o parallel_proofs=0` takes 8 seconds with no rebuild; `threads`, `parallel_proofs`
    and `timeout` may differ between the tools. So the fast loop uses `threads=1 -o parallel_proofs=0` and the build uses `-b -o threads=8 -o parallel_proofs=1`. The session timeout is lowered from 1000 to 300 (a build takes about
    40 s; D4 set 1000 for a 65 s build). `scripts/make_theory_index.py --build` builds with `-b` and `threads=8` and restores a clean heap afterwards. `CLAUDE.md` and `steps/COMMON.md` are updated; a loop in the full build is
    located by rerunning the theory in the fast loop.
  - Why: user correction; the measurements remove the 2.5-minute rebuild.
  - Risk and how to reverse: none known; a timeout of 300 may need raising if the session grows. D61's statement that the options must be identical was wrong in its reason: the missing `-b` was the cause.
- **D63: The order after M5.6 is M5-AC, M5-R (rest), M5-C, tag `m5`, then M6** (my decision; user direction to keep going through the later milestones)
  - Decision: after M5.6 closes (no locale hypotheses, `system_guarantee_holds_unconditional`), the work runs in this order, one fresh agent per step with the same brief each time it must be continued: (1) M5-AC, the atomic SIP commit (D60), because the
    invariants document and the contract review should describe the final clause set; (2) the rest of M5-R (`steps/M5-R.md`: duplication, timings, oversized theories, the invariants document); (3) M5-C, the contract review (`steps/M5-C.md`); (4) tag `m5`;
    (5) M6.1 to M6.6 (use cases as system-layer theorems, retiring the monolith at M6.6), each followed by M6-R and M6-C; (6) the fault milestones M7 onward, in the order of `DESIGN.md` section 18. Briefs for M5-AC, M5-C and M6.1 are written; the others are
    written when the step before them has closed.
  - Why: the user asked to continue through the later milestones unsupervised; this order puts each document after the thing it describes.
  - Risk and how to reverse: the M6 steps may turn out small (the system closure is already unconditional) and can then be merged into fewer runs, with the subdivision stated.
- **D64: Markers are renamed to the shard snapshot status, with a common base type (part of M5-R)** (user direction)
  - Decision: the model's `Init_marker` is the Java's `ShardSnapshotStatus` in state `INIT` as seen by the data node, so it is renamed accordingly, and the status type is shared: SIP's per-shard status and the shard snapshotter's handed-over status become one
    datatype in a common base theory. Components still never import components, but they may import common base types (CONVENTIONS.md, 'Shared types between components'). It is done in M5-R as a meaning-preserving rename with a statement comparison, after M5-AC.
  - Why: user: 'marker' is not a term in the code; the user would call it `ShardSnapshotStatus`.
  - Risk and how to reverse: a wide rename (`Init_marker`, `shard_markers`, `publish_markers`, the `link_marker*` links and their theories); if unifying the datatypes changes a statement, the agent does the rename and proposes the rest.
- **D65: `finalize_start` has a guard `finalize_results_covered`: the shard-level snapshot blob of each result lists only data blobs of the shard generation blob the result names (M5.6)** (my decision; needs the coordinator's confirmation)
  - Decision: `Finalizer_Contract.finalize_start` takes the guard `finalize_results_covered store snapshot results`: every result names a generation `Shard_generation uuid`, and `blob_children store (Shard_snapshot_blob index shard snapshot)` is a subset of `blob_children store (Shard_generation_blob index shard uuid)`.
  - Why: the footprint of a finalize that has started includes the closure of its results, hence the data blobs the shard-level `snap-` blob lists. The proof that a listed blob never becomes protected (`obligation_removal_listed_blobs_unprotected`) needs those blobs to be among the blobs of a generation the master holds, where the held-generation clause (K2, `link_held_unlisted`) says no tail lists them. In the model the two blobs are written from one set of files (`write_generation_blob`, then `write_shard_level_snapshot_blob`), so the guard excludes no behaviour of the model. The alternative was an invariant of the system (the snapshot blob of a success entry lists only files of a held generation), which has to follow the rewriting of the entries' successes (`rewrite_generations`) through the finalizations of later entries: a chain of containments over the master's entries and the shard generation blobs, estimated at several hundred lines. A guard is the same kind of precondition as `finalize_results_ok` (SH-G1).
  - Risk and how to reverse: it is an assumption in the shape of a guard, not a theorem. If the coordinator prefers the invariant, replace the guard by a clause of `live_set` (`link_success_files`: for an entry that holds `Shard_success (Shard_generation uuid)` for a shard, the children of the shard-level blob of the entry's snapshot are among the children of a held generation of the shard) and prove its step lemma; `System_Listed_Steps.finalize_results_gap` then takes the clause in place of the guard. Nothing else uses the guard.
- **D66: M5.6 is finished; the final clause set of `live_set` and the system theorem (M5.6)** (my decision)
  - Decision: `system_obligations` is removed; every rely obligation is a theorem. `live_set` is `live_set_base` (L1a `live_used_uuids`, L1b `live_fresh_snapshots`, L3 `dropping_containers`, L4 `live_root_blobs`, `live_publications`, `snapshot_links`, `live_delete_listed`, `container_links`, `link_records_active`, `live_minted`, `link_store_minted`, `link_runs_minted`, `link_restores`, `link_delete_targets`, `link_old_data`, `link_restore_rows`, `link_shard_blobs`, `link_marker_unique`, `link_finalize_results`, `link_finalize_data`, `link_shard_copy`, `link_data_wellformed`, `link_generations_chosen`, `link_store_typed`) and the twelve clauses of `System_Flight_Removals` (L_fc `link_finalize_copy`, L_fd `link_delete_copy`, L_rw `link_rewrites_fresh`, `link_markers_exact`, `link_records_init`, K1 `link_held_ok`, K2 `link_held_unlisted`, K2c `link_held_containers`, K3a `link_held_cleanup`, K3 `link_held_pending_blobs`, K3c `link_held_pending_containers`, `link_flight_removals`). `System_Unconditional.system_guarantee_holds_unconditional` states that every component's guarantee holds in every reachable state; `system_guarantee_holds` is the same theorem.
  - Why: the last obligation, `obligation_removal_listed_blobs_unprotected`, is proved in `System_Listed_Footprints`, `System_Listed_Steps` and `System_Listed_Blobs` by a two-state argument over the footprints (D65 for one guard). No clause was added to `live_set` for it.
  - Risk and how to reverse: none beyond D65.
- **D67: D65 (the guard `finalize_results_covered`) is accepted as a recorded debt** (my decision, coordinator review of the M5.6 hand-back)
  - Decision: the guard stands as a stand-in for the invariant `link_success_files` (for an entry holding `Shard_success (Shard_generation uuid)`, the children of the entry's shard-level snapshot blob are among the children of a held generation of that shard).
    It excludes nothing in the model (both blobs are written from one set of files, SH-G1), but it is a guard in the shape of an assumption. It is listed as an open debt: the contract review (M5-C) must either accept it explicitly as an assumption of the finalizer's contract
    (with a statement in `doc/contracts/finalizer.md`) or schedule the proof of `link_success_files`, and `doc/invariants.md` lists it among the assumptions. If a fault milestone makes shard-level blobs differ from the generation blob's files, the guard must go and the clause must be proved.
  - Why: it closes M5.6 now; the alternative is several hundred lines for a fact that the Java makes true by construction.
  - Risk and how to reverse: a hidden assumption could mask a Java behaviour; reverse by the recipe in D65 (replace the guard by the clause).
- **D68: the commits of a finalize and of a delete are one step with the master's update; `Report_finalized` and `finalize_report` are removed (M5-AC)** (my decision, user-confirmed D60)
  - Decision: `root_publish_finalize` has participants Root, Finalize and SIP (the master's `Finalize_done` task: remove the entry, re-base, safe generation); `root_publish_delete` has participants Root, Delete and SIP with the new event
    `Receive_delete_published generation shard_generations` (re-base the entries and deletes, set the repository's shard generations, the safe generation and `Write_deleting generation`; the delete entry stays). `delete_report` is the master's later task
    (`RemoveSnapshotDeletionAndContinueTask`): `Receive_delete_done generation` removes the entry, starts the first queued entry of each shard from the repository's shard generations and a ready delete. `link_register_safe` is now the equality of the
    register's generation and the safe generation in every state; the equality conjuncts of `create_indices_ok` (D40) and `restore_starts_safe` (D42) are dropped (the lemmas that used them take the equality as a hypothesis). `delete_position_old` of `Report_deleted`
    is `None` (the copy moves at the commit). New link `link_report_copy` (appended to `live_set`): a delete at `Report_deleted` has the master's copy equal to the shard generations of its new data (the held generations of the report step). The delete's `preserved = entry_indices`
    is read from the SIP state before the commit step; the commit re-bases without changing any entry's shards (`sip_step_publish_entry_indices`), so the argument of `dropping_commit` is unchanged.
  - Why: the Java commits in one cluster-state task (`BlobStoreRepository.java:3221-3262`); the window between the register and the safe generation was an abstraction that cost two links and two guard conjuncts.
  - Lines: `System_Generation_Links` -36, `System_Generation_Step` -65 (link and step proofs). The delete side added about 340 lines net elsewhere (the second case of the SIP invariants, `link_report_copy`, the re-stated step lemmas); the two commits are one step each in
    the closure. `link_expected_safe` stays (an operation that has not sent its write expects the safe generation). No clause of `live_set` changed meaning; `system_guarantee_holds_unconditional` is unchanged; no locale hypothesis.
  - Risk and how to reverse: none beyond the fidelity of the delete's two tasks (checked against `SnapshotsService.java:1115-1160` and `BlobStoreRepository.java:3395-3425`).
- **D69: M5-R is closed with the remaining oversized theories accepted and the optional work dropped** (my decision)
  - Decision: M5-R delivered the early reorganisation, the marker rename with the common base type (D64: `Init_shard_snapshot_status`, `data_node_status`, `Shard_Snapshot_Status.thy`, statement comparison `unchanged` over 2,246 declarations), the split of `System_Restore_Links`, and
    `doc/invariants.md` (D55). Ten theories remain over the 800-line target (largest `System_Dropping_Containers` 1,168, then `System_Shard_Generation_Links` 1,006, `System_Chosen_Generations` 965, `Snapshots_In_Progress_Generations` 961, `Restore_Snapshot_Steps` 918, `System_Held_Containers` 909,
    `System_Copy_Links` 885, `Delete_Snapshots_Contract` 814, `System_Listed_Steps` 808, `Shard_Generation_Preservation` 805, the last a monolith theory deleted at M6.6). They are accepted: the theory index lets agents read line ranges, so size costs little; `scripts/split_theory.py` exists for later.
    Duplication extraction and per-theory timings are dropped (the full build is about 47 s). The proposal to unify the shard snapshotter's status set with the common status type (it has an abort constructor and changes statements) is kept in `steps/M5-R-report.md` for the fault milestone that adds shard failure (M9).
  - Why: the remaining work has little value against its cost; M6 and the fault milestones matter more.
  - Risk and how to reverse: none; run `scripts/split_theory.py` on any theory that becomes a problem.
- **D70: `system_guarantee_holds_unconditional` is qualified by three start guards until they are proved; the guard audit is the first part of M6.1** (my decision, M5-C hand-back)
  - Decision: the theorem has no locale hypotheses, but three guards on component start rules are not implied by any system invariant, so they restrict which executions the model has: `finalize_results_covered` (D65, D67, accepted as an explicit assumption in FN-R1 (c) and README A12),
    `finalize_results_ok` (the start part of FN-R1) and `delete_data_sound` (DC-R7, D12: the data the delete reads has a sound shard history; undischarged because it needs SH-G6, the history half of SH-G1, which is not modelled). Wherever the theorem is cited (README section 4, the M6 theorems) it must say
    'for every execution of the model, in which the three start guards hold', and a guard that is not an invariant is a gap in the safety claim: if the real system could reach a state where the guard fails, the model would not show it. Each is to be PROVED as an invariant (guard removed from the start rule, proved as a `live_set` link or a component
    guarantee), or explicitly accepted with a reason. This audit, plus an audit of every other start guard, is made the first part of M6.1 (Part 0 of `steps/M6-1.md`), with SH-G6 (a history ghost in the SH record) built there. M5-C's proposal to make data wellformedness a guarantee of FN and DC is accepted as the means (link_data_wellformed already
    proves it at the system level).
  - Why: a guard that is true in every real execution but not provable from the model is an assumption in disguise; D12's own reasoning was that a rely condition without a discharger is what the review must prevent.
  - Risk and how to reverse: SH-G6 and the history ghost add proof work to M6.1; if a guard cannot be proved, either it exposes a real gap (a Java issue) or it stays as a stated assumption with its reason.
- **D71: SH-G6 is a history ghost in the positions `Upload_data` and `Report_result`; the shard snapshot aborts on a duplicate name (M6.1, Part 0)** (my decision)
  - Decision: `Upload_data` and `Report_result` carry the history (the entries of the previous generation blob) that the shard snapshot read. `record_entries_agree` states SH-G6: the generation blob written is exactly `with_added_snapshot history name files`, and the history had no entry of the name.
    `write_generation_blob` has the guard `history (snapshot_name_of snapshot) = None` (the Java aborts on a duplicate name, which the model did not do before; the abort is a failure, not modelled). `System_Snapshot_Status_Records.history_follows` and `record_history` extend `record_previous_ok` to the two positions, so the history of every
    record of an entry with `Shard_init p` is the content of the generation blob `p` (empty for `New_shard_generation`). The chain clause (`wip/System_Shard_History.thy`: `shard_chain_ok`, `link_shard_chain`) is the proposed system clause for `link_success_files`; its step for a shard result is proved (`shard_chain_ok_report`).
  - Why: the proof that an earlier shard snapshot's entry survives in the generation blob of a later one needs the history in the record, and needs the new entry not to replace an old one (the replacing `with_added_snapshot` would lose the history).
  - Risk and how to reverse: the guard removes the executions in which a duplicate name reaches a shard, which the Java refuses too. Reverse by deleting the guard and the conjunct `history (snapshot_name_of snapshot) = None`.
- **D72: the shard chain is a clause of `live_set`; a create checks the name against the repository data (M6.1, Part 0)** (my decision, coordinator's decision on the second part)
  - Decision: `link_shard_chain` (`System_Shard_History`: `shard_chain_ok`, `success_files`, `generation_extends`) is the last conjunct of `live_set`; the former `live_set` is `live_set_held` (`System_Flight_Removals`). Its step lemma `link_shard_chain_step` covers every step through `system_step_shard_sip` (shard result: `shard_chain_ok_report`; any other step of the master: `sip_step_chain`: create, finalize commit, delete commit and end, all others leave entries and copy alone) and the store (`chain_transfer`, `generation_stays_present`, `system_step_snapshot_blob_stays`).
    `System_Steps.create_name_ok` is a premise of `sip_alone`: the name of a create is not the name of a snapshot of the data at the safe generation (Java: `SnapshotsServiceUtils.ensureSnapshotNameAvailableInRepo`, called from the create task at `SnapshotsService.java:2132` with the data the task was created with; the model reads the safe data at the step, the JAVA-12 assumption). It only removes steps.
  - Why: the proof of `delete_data_sound` (injective names in the data, sound history) needs both; the name check is a faithful Java condition the model lacked, not a Java issue.
  - Risk and how to reverse: the three guards `delete_data_sound`, `finalize_results_ok`, `finalize_results_covered` are NOT yet removed (the commit step of `link_history_sound` and the presence of `snap-S` between a report and the finalize start are open: see `steps/M6-1-report.md`). Reverse the name check by deleting the premise and the definition.
- **D73: the guard `finalize_results_covered` is removed; the other two guards are kept, with a statement of what remains (M6.1, Part 0)** (my decision)
  - Decision: `finalize_start` no longer has `finalize_results_covered`. `System_Shard_History.chain_covered` proves it for the results of any entry of the master from `link_shard_chain` (`success_files` now also says the success generation is `Shard_generation uuid`) and K1 (`link_held_ok`); `System_Listed_Steps` takes it from there. `finalize_results_covered` stays as a definition (a statement, not a guard).
    `finalize_results_ok` and `delete_data_sound` stay as guards of the start rules (they are conjuncts of the position invariants `finalize_position_ok`, `delete_position_ok`, which the component establishes at the start from the guard, so removing them from the start rule needs the component guarantee to take them as a rely about the event instead). What proves them away at the system layer: `finalize_results_ok` needs one more link, that the shard-level `snap-` blob of an entry's success is present (it follows from the report, `record_entries_agree`, and from `live_fresh_snapshots` L1b, which keeps a snapshot with an entry out of every removal list; K1 and `chain_covered` give the rest); `delete_data_sound` needs `link_history_sound` (the data at the safe generation is sound), whose finalize commit step needs the finalizer's position `Await_publication` to say `new_data = finalize_add_snapshot snapshot results metas existing` (a component conjunct that is not there) and whose delete commit step is the delete's own `delete_position_ok`.
  - Why: the covered guard was unused by any position invariant, so removing it was local; the other two are not local.
  - Risk and how to reverse: the headline theorem is still over executions in which the two guards hold; D70 stands for them. The audit rows `intact expected` and the root-blob absence are still unproved (the first follows from `System_Create_Safety.repository_never_corrupted`: the SIP event expects the safe generation).
  - Addendum (same step): `link_success_blobs` (`System_Success_Blobs`) is the last conjunct of `live_set`; `chain_results_ok` proves `finalize_results_ok` for the results of any entry, and `System_Create_Safety.finalize_start_guards_implied` shows the start guards `expected = safe`, `intact`, `finalize_results_ok`, `finalize_results_covered` are implied by every request the master can send. `finalize_results_ok` is kept in `finalize_start` only because `finalize_position_ok` is stated from it; it excludes no execution.
- **D74: A start guard that is proved implied by an invariant is kept in the rule ('proved redundant'), no contract change** (my decision, M6.1 hand-back)
  - Decision: the purpose of D70 is that no start guard restricts which executions exist. A theorem of the form `finalize_start_guards_implied` (the guard holds for every request the master can send) achieves that; the guard may stay in the start rule and the component contract unchanged (it is a conjunct of
    `finalize_position_ok`, so removing it would need a rely-form conjunct in the finalizer contract, D73). The same form is used for `delete_data_sound`: prove `delete_start_guards_implied` (needs `link_history_sound`), do not change the delete's contract. A guard that is neither a faithful Java condition nor proved implied remains a recorded assumption.
  - Why: it closes the gap in the safety claim at much lower cost than moving guards between contracts.
  - Risk and how to reverse: a reader of the start rule sees a guard; the status table and doc/invariants.md say which guards are proved redundant and by which theorem.

- **D75: `link_history_sound` is proved over the reachable states, not as a `live_set` clause; the delete's guards are proved implied; the use-case theorems are stated from the state (M6.1)** (my decision)
  - Decision: `System_Sound_History.link_history_sound` (the data at the safe generation has a sound shard history and its snapshot names, with those of the master's entries, are injective) is proved by induction over `system_reachable` (`history_sound_at_safe_generation`), not as a conjunct of `live_set`: its step needs `repository_never_corrupted` and the guarantees of the state after the step, which `live_set_step` cannot use (circular with `system_closure`).
    The finalize commit uses `history_sound_finalize` (the chain `link_shard_chain`, K1, `link_success_blobs`/`chain_results_ok`, `link_finalize_copy`); `finalize_data_from_entry` now also says that the snapshot is not in the existing data and how the built data is made from the entry's results (no change to the finalizer's contract: the position facts come from the link). `delete_start_guards_implied` proves `expected` = safe, `intact`, `delete_data_sound`; `finalize_start_blobs_absent` proves the root-blob absence from `link_store`. `System_Snapshot_Safety` defines `finalized` (in the data at the safe generation) and `delete_started` (a `Delete_started` deletion entry names it) from the state, with no ghost.
  - Why: no contract change was needed (D74), and a ghost in `system` would touch every rule.
  - Risk and how to reverse: the delete's `targets <> {}` and `targets <= snapshots old` are not proved (the master's `Delete_snapshots` input is unconstrained, the Java resolves the names against the repository data); they stay a recorded assumption (doc/contracts/status.md). Reverse by moving the clause into `live_set` once `live_set_step` can use the guarantees after the step.
- **D76: M6.2 to M6.5 are run as one brief with four deliverables** (my decision, D63 allowed it)
  - Decision: after M6.1, the use cases delete, concurrent snapshots, snapshot and delete together, and restore are statements over `system_reachable` proved from the unconditional closure and the live set. Most of their content is already proved as guarantees, so the four steps are written as one brief (`steps/M6-2.md`) with four named deliverables,
    committed and reported in order, in one report `steps/M6-2-report.md`; a fresh agent continues from the report if context runs out. M6.6 (headline theorems and retiring the monolith) follows as its own step, then M6-R and M6-C.
  - Why: D63 anticipated that the M6 steps might be small; one brief avoids four agents re-reading the same material.
  - Risk and how to reverse: a long run; the four deliverables are independent, so it can be split by deliverable at any point.
- **D77: the scheduling predicates and the delete's all-or-nothing are defined over the system state; no new links (M6.2 to M6.5)** (my decision)
  - Decision: `no_delete_overlap`, `cleanup_exclusive` and `at_most_one_root_writer` (`System_Scheduling_Safety`) are defined over `system`, not only over the master's entries: they also say that no shard snapshotter has a record, no finalize that has not reported and no delete that has not reported is in flight when the master's clauses forbid it (from `link_records_active`, `link_finalize_slot`, `link_delete_slot`). `delete_is_all_or_nothing` is stated for the one readable generation (the safe generation, as `readable_generations` is in the monolith) and follows from `created_snapshot_restorable`; the content of the delete's atomicity is in `snapshot_leaves_only_by_delete` and `delete_leaves_others`. Every statement was provable from the existing links; no rule, guard or `live_set` clause was added.
  - Why: the system layer is where the other components exist, so the predicates can be about them.
  - Risk and how to reverse: when a pending generation is readable (M8) `delete_is_all_or_nothing` must be restated over both generations.
- **D78: the monolith is deleted; the shard-soundness and data-consistency theorems of `Safety.thy` are superseded, not re-proved (M6.6)** (my decision)
  - Decision: the 39 monolithic theories (15244 lines, `Blob_Store_Repository*` to `Safety`, `System_Invariant`) are deleted; nothing outside them imported them. Of the 17 theorems of `Safety.thy`, 5 are the same statement at the system layer, 1 is stronger (`created_snapshot_restorable`), 1 is reformulated (`no_lost_updates`, per write, with `finalized_stays`), 6 are proved new in `System_Generation_Safety`, and four are internal lemmas of the monolith's argument, marked superseded: `written_data_internally_consistent` (by `link_data_wellformed` and `created_snapshot_restorable`), `shard_generation_blobs_sound`, `shard_statuses_name_sound_generations`, `shard_records_name_sound_generations` (by `link_shard_chain`, `link_success_blobs`, `link_held_ok`, `chain_covered`). The second conjunct of `finalized_snapshot_blobs_present` (`restore_read_blob`, the premise of the monolith's cleanup argument) is replaced by `removal_keeps_safe_data_blobs`.
  - Why: those four are steps of the restorability proof, which the system layer proves directly from `intact` and the live set; re-proving them would restate a clause in a weaker form. The one-step forms of `finalized_snapshot_shards_immutable` and `finalized_snapshot_blobs_never_change` are the right forms once deletes exist (the monolith had `delete_started = {}`).
  - Risk and how to reverse: `repository_data_consistent` (every shard generation is recorded by a snapshot; distinct names) is not stated at the system layer in full; the delete-compatible part is `data_wellformed`. Restore the monolith from tag `m3` if a statement of that form is wanted.
- **D79: the ambiguous write is a response of the blob store; the happy-path rules take only success, and the fault rules are separate (M7.1)** (my decision)
  - Decision: `write_blob` has three further outcomes, `(Write_failed, store)` (no effect) and `(Write_failed, effect)` (the ambiguous write: the caller learns only failure). The rules of SH, FN, DC and RP name `Write_succeeded` in the membership, so the system layer is the happy path unchanged. The failure rules of a component are further rules of a separate relation (`root_fault_step`, `Root_Protocol_Faults`) with a layered guarantee (`root_fault_guarantee`), not yet part of `system_step`.
  - Why: adding a labelled or internal rule to a component ripples into every `system_step.cases` proof (about 45 link theories) and into the footprint (the unresolved roots), so the fault rules are proved at the component first, one component at a time, and joined to `system_step` in one piece.
  - Risk and how to reverse: the system layer does not yet reach a failed write; the headline theorems are the happy-path ones. M7.2 joins the rules (the list is in `steps/M7-1-report.md`).
- **D80: RP-G7 as built: after a failed write the waiting write always fails, and the unresolved roots are a footprint (M7.1)** (my decision)
  - Decision: when `pending > generation` a request does not claim: it lists the roots, takes the greatest `latest` in `[generation, pending]`, reads it, makes it the safe generation by a task (event `Root_resolved`), copies it forward with create-if-absent writes (each copy made safe in turn) until `generation = pending`, and then the request answers `Publish_failed`. The request's data was built on the old safe generation, so it cannot be written. The roots in `(generation, pending]` are intact (`unresolved_intact`) and a footprint (`unresolved_blobs`), since the resolution can make one the safe data. Theorems: `rp_g7_latest_is_greatest`, `rp_g7_resolution`, `rp_g4_failed_write_leaves_orphan`.
  - Why: this is the fix of upstream issue 165731 read literally (the proposed fix says other failures abort the waiting write, and the caller's data is stale once the generation moved). The consequence is a Java behaviour to confirm: every write after an indeterminate failure fails once.
  - Risk and how to reverse: the Java may re-read the data and retry instead; then the final step of the resolution would restart the write at `Claim_generation` with the resolved data. Not a safety difference.
- **D81: orphans are leaked, and the Java's cleanup of root orphans is the next write's range (M7.1)** (my decision, from the Java at the pinned commit)
  - Decision: a blob written by a failed or ambiguous write that no data references is an orphan and no removal list names it (the model's removals list blobs from data differences only). Java: `finalizeSnapshot` cleans nothing on failure (TODO, `BlobStoreRepository` about 2105); a failed shard snapshot deletes the data blobs it chose (ignoring failure) and leaves the new shard `index-<uuid>` blob; `cleanupOldMetadata` deletes the root generations from `max(safe - 1, ...)` to `new - 1`, which includes an orphan root between the safe and the new generation, but only after a successful write (and under JAVA-6's fix such a root is adopted, not deleted).
  - Why: it keeps the removal tails unchanged. The repository cleanup operation (SIP-G4, M10) is what collects the rest.
  - Risk and how to reverse: the invariants that say a present blob is referenced or minted need an orphan class when the rules are joined to `system_step`; see the report.
- **D82: FN-G3 and DC-G3 as built: the failed write ends the position, remaining writes are dropped, and the SIP side is the hand-over at the safe generation (M7.1)** (my decision, from the Java at the pinned commit)
  - Decision: `Finalizer_Faults` and `Delete_Snapshots_Faults` (component level, layered as D79) add, for the finalizer, the failure of a metadata blob write (position to `None`, event `Finalize_failure_reported`, the store changes at most at that blob) and the root protocol's `Publish_failed` (`Await_publication` to `None`, event `Root_published Publish_failed`), and for the delete the failure of a shard generation blob write (event `Delete_reported Delete_failed`) and `Delete_published Publish_failed`. Both keep `finalizer_guarantee` and `delete_guarantee` (`finalizer_fault_step_guarantee`, `delete_fault_step_guarantee`). The writes still outstanding when one fails are not modelled: each would only add an orphan of the same kind, and orphans are leaked (D81). The failure is answered at once (the Java's grouped listener fails on the first failure).
    SIP side, designed and not yet built: a failed finalize is `finalize_snapshot_state` with the new generation equal to the safe generation (the rebase is then the identity), because `removeFailedSnapshotFromClusterState` passes the failed snapshot's shard generations to `stateWithoutSnapshot` (non-empty `UpdatedShardGenerations` whenever the failure follows the shard generation writes, which every failure the model takes does) and then `startReadyDeletions`; the master's copy of the shard generations takes them too, so `generation_hand_over` keeps its shape. A failed delete removes the delete entry and starts the queued shards from the unchanged repository data (`RemoveSnapshotDeletionAndContinueTask` with the identity `filterDeletions`: the other deletes keep their ids), slot to `Write_choosing`. The resolution rebases entries and deletes onto the resolved generation and takes the resolved data's shard generations.
  - Why: the component rules are the Java's; the SIP rules reuse `finalize_snapshot_state` so that the existing proofs (the case bodies are 2 to 18 lines) carry over.
  - Risk and how to reverse: three invariants must be restated for the resolution and a failed finalize, see `doc/invariants.md` section 11 (`write_slot_exclusion` states `generation = safe_generation` of the slot, which a resolution breaks: the waiting write holds a stale expected generation; `link_shard_generations` ties the master's copy to the data at the safe generation, which a failed finalize breaks until the next commit; `link_finalize_slot` and `link_delete_slot` follow). A delete that fails ambiguously leaves a root above the safe generation that a resolution adopts while snapshots queued behind the delete have started from the old shard generations: their finalizes fail once (Q1), so no committed data names the deleted snapshot, and this needs the fault pass to confirm.

- **D83: the failed finalize needs an orphan class before it joins `system_step` (M7.1)** (my decision)
  - Decision: the SIP failure rules are in the tree; the failed finalize as a system rule is not, it is `wip/failed_finalize_in_system_step.patch`. The system layer's live-set clauses say a present metadata or container blob belongs to a live position or data; after a failed write the position is gone and the blob may remain, so the system record gets a ghost set of orphans that each presence clause admits (D81: nothing lists an orphan).
  - Why: found by joining the rule; the first false clause is `finalizer_step_new_index_blob` in `System_Dropping_Containers`.
  - Risk and how to reverse: the ghost set touches every presence clause; alternatively orphans could be the blobs of a failed position kept in a field of the finalizer, but then a position that ended is not `None`.
- **D84: D83's ghost `system_orphans` is accepted; the fault steps are folded in one rule at a time** (my decision, M7.1 third-run hand-back)
  - Decision: a ghost field `system_orphans :: blob_name set` on the system record holds the blobs that a failed or ambiguous write may have created and that nothing references; every 'a present blob is referenced or minted' clause admits an orphan (`live_indices`, `live_minted`, the container and uuid classes, `link_store_typed`), and the removal lists never name one (an invariant to be proved: lists are derived from data, an orphan is in no data; its uuid or snapshot id is
    already used, so A3 keeps it from being re-minted). This matches D81 (orphans are leaked; the model does not clean them). The failed-finalize joint rule is applied from `wip/failed_finalize_in_system_step.patch` once `system_orphans` exists; the failed delete, `Publish_failed`, the root fault rules and the resolution follow one at a time, each followed by a full build.
  - Why: without an orphan class the clause `finalizer_step_new_index_blob` is false after a failed write (the blob may remain, no data references it); the ghost is the minimal way to say 'leaked' in the state.
  - Risk and how to reverse: the orphan set grows without bound in the model and could hide a real leak that matters (e.g. an orphan that a later name collision makes referenced): the invariant that removal lists never name an orphan, plus A3, is the check; revisit if the fault pass finds a collision.

- **D85: after a failed finalize the master's copy of the shard generations may differ from the data; ghost `system_handed` (M7.1, fourth run)** (my decision)
  - Decision: the SIP failure rule keeps D82 (the copy takes the failed snapshot's generations, since queued entries start from them and `generation_hand_over` needs it). `link_shard_copy` is restated as 'the data's generation or a handed-over one', the second ghost `system_handed` collecting the pairs, and a finalize's existing data is tied to the copy through `finalize_copy_agrees`. A non-success shard of a finalize keeps the existing data's generation. Built in `wip/failed_finalize_stage2.patch`, not yet in the tree.
  - Why: found when joining the failed finalize; the old links equate the copy with the data at the safe generation.
  - Risk and how to reverse: the same restatement is needed for `link_finalize_copy` and `link_delete_copy`; alternative, not taken: leave the copy unchanged on failure and let queued entries hold the handed generations, which breaks `generation_hand_over` (the first entry's started generation would no longer be the copy).

- **D86: the handed copy needs two more facts, "extends" and "unheld" (M7.1, fifth run)** (my decision)
  - Decision: when the copy of a shard's generation differs from the data's (after a failed finalize), `link_shard_copy` says more than "the pair is in `system_handed`": the copy generation extends the data's generation (`generation_extends` in the store) and no entry names the data's generation (`not shard_held` for it). `link_finalize_copy` and `link_delete_copy` become `finalize_copy_agrees sys data` (done in the stage 3 patch).
  - Why: the full build of the patch stops at `link_held_cleanup_report` (a commit that replaces the data's generation `uuid` by a new one must show `uuid` is not held, which was `uuid = copy` before) and at `System_Sound_History` (the new generation extends the copy, and history soundness needs it to extend the data's generation too, through the failed snapshot's generation).
  - How to prove: `sip_step_held` already says a generation held after a step was held before, or is the new success of a shard result, or a delete's news; `link_generations_chosen` (data generations are used, a reported success is not used) excludes the collision; the failed finalize's SIP step is `finalize_snapshot_state` as the commit, so the commit lemma `sip_commit_no_old_generation` is reused for the key whose copy was the data's. `link_shard_copy_step` takes `link_generations_chosen`; `system_step_copy_cases` needs a sip-event summary for the "same copy" case (`system_step_sip_events` has it).
  - Risk: none for the Java; the facts are true by the queueing invariants. Reverse: none cheaper (the alternative of leaving the copy unchanged on failure breaks `generation_hand_over`).

- **D87: the handed-copy facts cannot live inside `finalize_copy_agrees`; they need a link after the chosen-generation theories (M7.1, sixth run)** (my decision)
  - Decision: D86's two facts (the copy generation extends the data's generation; no entry names the data's generation) stay required, but they are NOT put into `link_shard_copy` or `finalize_copy_agrees`. Reason found while building: `generation_extends` and `generation_entries` are defined in `System_Shard_History`, after `System_Shard_Generation_Links`; `finalize_copy_agrees_frame` is called in about eight places of `System_Shard_Generation_Links` and `System_Copy_Links` with only 'copy function unchanged, handed grows', which is not enough to preserve the two facts (they need the store and the `shard_held` of the new SIP state). Plan: (1) move the two definitions to `System_Shard_Generation_Links`; (2) a new link `link_handed_copy sys` (data at the safe generation, every key whose copy differs from the data's generation: `generation_extends` and `not shard_held`) appended at the END of `live_set_base`, with its step lemma after `System_Shard_History` and before `System_Closure`; (3) a link tying a non-emitting finalize's or delete's `existing`/`old` to the data at the safe generation (while the slot is held the safe generation is unchanged), so the four consumers (`link_held_cleanup_report`, `System_Cleanup_Links` about 547 and 588, `history_sound_finalize` and its delete twin in `System_Sound_History` about 156 and 516) take the facts from the data-at-safe link.
  - Proof ingredients: for a used generation (`used_generations`: chosen uuid, not a record's new uuid) no step creates its blob (the shard step writes only the record's new uuid blob: a lemma to write next to `shard_step_news`; the delete writes only unchosen uuids; finalize and root write other names), so `generation_stays` holds without a presence fact; for the held copy `shard_held_present` gives presence. `not shard_held` after a step: `sip_step_held` leaves a reported success or a delete's new generation, both excluded by 'used'; at a commit or a failed finalize use `sip_commit_no_old_generation` (its proof only uses the shape of `finalize_snapshot_state`, so a twin for `Finalize_failed` is a copy with `published = safe_generation`); the failed finalize's extends fact is the `final_key` argument of `history_sound_finalize` plus `generation_extends_trans` with the old extends fact.
  - Risk: none for the Java; the facts are true by the queueing invariants. Reverse: none cheaper.
- **D88: Changes that cannot be built in small green steps are carried on a WIP branch, not as patches** (my decision, M7.1 runs 2 to 6)
  - Decision: M7.1's runs ended with 1,400 to 1,900-line patch files re-applied by each successor, which cost each run its first calls and hid the failing sites. A WIP branch (`m7-1-wip`) holds the unfinished change with red-build commits allowed; main stays green; the merge is fast-forward when green (steps/COMMON.md, 'A WIP branch').
  - Why: the work is the same as before; the carrier is better. Successors see the exact failing build. It also keeps the shared-tree principle (D45).
  - Risk and how to reverse: a forgotten checkout of the WIP branch; every hand-back must say which branch is checked out.

- **D89: the handed-copy facts are a live-set link, and a pending cleanup list needs its own 'unused' link (M7.1, seventh run)** (my decision)
  - Decision: D87 as planned. `link_handed_copy` is the last clause of `live_set_base` (proved in `System_Handed_Copy`), and the finalize and delete consumers take the facts from it together with `link_old_data` and `link_register_safe` (the existing data is the data at the safe generation). The delete case of `link_held_cleanup_step` cannot use 'copy = data generation' any more, so `link_cleanup_unused` (the data at the safe generation holds no generation named by a pending cleanup list) is the last clause of `live_set_held`.
  - Why: the generations of a used blob are never created by a step (`used_generation_stays`), which makes the extends fact survive every step without a presence side condition.
  - Risk: none for the Java. Reverse: none cheaper.

- **D90: the failed delete is a system rule on its own; the `Publish_failed` joints wait for the root fault rules (M7.1, eighth run)** (my decision)
  - Decision: `delete_write_failed` joins `system_step` (participants Delete and SIP): the delete's failed shard generation write (`delete_write_shard_generation_failed`, which ends the position) with SIP's `Receive_delete_failed` (`finish_delete_failed`, `fail_delete_state`). Orphans: `failed_delete_orphans` (the blobs written so far, read from the rewrite map, and the blob of the failing write: the blobs the step added). `delete_writes` now speaks of `delete_fault_step`. The `Publish_failed` answers cannot be joined before the root fault rules: they need the root at `Fail_publish`, which only the failed root write reaches, and that needs `root_fault_guarantee` in `system_guarantee`, hence the root's rely and footprint for the unresolved blobs (D80, D81).
  - Why: the failed delete is the same shape as the failed finalize and costs about 15 case additions; the root group changes the guarantee, the rely, the footprint and the removal obligation, which is a separate cycle.
  - Risk and how to reverse: none for the Java. The failure case is a stutter for every link that reads only the delete position; where a lemma classified delete moves, the failure is a separate disjunct or the lemma assumes the position afterwards is not empty.

- **D91: the unresolved roots are part of the root footprint, the fault clauses are part of `system_guarantee`, and their indices are live (M7.1, ninth run)** (my decision)
  - Decision: `root_protects` gains `unresolved_blobs` (the blobs the data of every root blob in `(generation, pending]` reaches); the root's rely gains `rely_root_unresolved_stay` (so `root_rely_stays_iff_protects` has a fourth conjunct); `system_guarantee` gains the last conjunct `root_fault_clauses` (`unresolved_intact`, `written_roots_present`, `root_resolution_ok`; `root_fault_guarantee_after_rely` is the environment obligation, `root_fault_moved` and `root_fault_closure` the closure). `live_indices` gains `unresolved_data_indices` (the indices of the data of those roots), and lemma P (`protected_blob_index_live`) uses `link_data_wellformed`, which already says every root blob of the store holds wellformed data. `unresolved_data_indices_step` is the growth lemma (a root blob that appears holds the data of the write in flight, or data the safe generation holds).
  - Why: after a failed root write the operation is gone but the root blob may stay, and the resolution can make it the safe generation, so what it references must stay present and its indices live. The removal obligation needed no new argument: no step grows the root footprint (`root_protects_*`, `root_protects_fault_alone`), so a blob that a removal list names was not protected before and is not newly protected. Interleaving checked: a removal list computed at generation N while an unresolved root above N references the same blobs. It cannot arise: a removal list exists only after a successful commit, and the unresolved roots above a commit are built from the data of that commit, which the list does not reference.
  - Risk and how to reverse: `root_resolution_ok` for `Resolve_adopt` and `Resolve_copy` speaks only of generations from the safe generation up, since the environment may remove roots below it (cleanup of an earlier commit); `rp_g7_resolution` says the data at the new safe generation is the data read.
- **D92: the root's own fault steps are one system rule, `root_fault_alone` (M7.1, ninth run)** (my decision)
  - Decision: `root_fault_alone_step` (failed root write, start of the resolution, listing, read, copy; none emits an event) is the premise of the new rule `root_fault_alone` (participant Root). `root_writes` and the store lemmas speak of it (`root_step_store_all`, `root_step_typed_all`, `root_fault_alone_step_store`, `_metadata`, `_no_data`, `_blob_data`). The positions it moves to hold no data (`root_write_data = None`), so `link_root_data` is unchanged; a root blob that appears is either the data of the write in flight or (the copy) data the safe generation holds: `system_step_root_blob_written` has two disjuncts, and `no_lost_updates` takes the second (the copy holds the data at the safe generation, which contains the finalized snapshot). Orphans: a failed root write leaves a root blob above the safe generation, which is an unresolved root, not an orphan.
  - Done in the tenth run (D93): the joints (the text below is the plan as written). Not done: the adoption rule. Plan for the joints: `root_fail_answer_finalize` and `root_fail_answer_delete` (the root's `Publish_failed` answer with the finalizer's `Root_published Publish_failed` or the delete's, and SIP's failure event: each needs a case in about 20 link theories, as the failed finalize had), and the adoption rule `Root_resolved` with SIP's resolution (safe generation, `write_slot_exclusion` to `generation <= safe_generation`, the master's copy of the shard generations).
- **D93: the `Publish_failed` answers are joints; two statements were weakened to what the users read (M7.1, tenth run)** (my decision)
  - Decision: `system_step` has `root_fail_answer_finalize` (participants Root, Finalize, SIP: the root's `Root_answered Publish_failed` from `Fail_publish`, the finalizer's `Root_published Publish_failed` from `Await_publication`, SIP's `Receive_finalize_response (Finalize_failed _)`, i.e. `finalize_snapshot_failed` at the safe generation) and `root_fail_answer_delete` (Root, Delete, SIP: `Delete_published Publish_failed`, `Receive_delete_failed`). Neither changes the store or the register, so most link theories needed only a case that says the position afterwards is `None` (`finalizer_fault_step_publish_failed`, `delete_fault_step_publish_failed`, `root_fault_step_answer_failed`: the operation goes, nothing else moves; `root_protects_answer_failed`). Ghosts: `failed_publish_orphans` (the blobs the new data reaches that the old data did not) and `failed_delete_publish_orphans` (the shard generation blobs the rewrite wrote) join `system_orphans`; `system_handed` takes the failed snapshot's shard generations as in `finalize_write_failed`.
  - Statements changed: the failure disjunct of `system_step_finalizer`, `system_step_finalize_move` is now just `system_finalize sys' = None` (the users read nothing else); `system_step_copy_cases` and the three lemmas that restate its last disjunct no longer name the position but say it is `Some position` with `finalize_position_emitting position` false (the joint's position is `Await_publication`, the old one `Write_snapshot_metadata`); `system_step_root_cases`, `system_step_finalize_cases` and `system_step_delete_cases` gain one disjunct for the joint (common state unchanged).
  - Why: the answer is the first place where the root's failed write meets its caller; the root's footprint can only shrink (the write in flight is gone), so the removal obligation needed one lemma.
  - Risk and how to reverse: none for the Java (the answer is the Java's `onFailure` of the write listener). Where the failure left blobs behind they are orphans (leaked, D81).
- **D94: the adoption of a resolved root generation is a SIP rule and a joint, and the write slot may be stale (M7.1, eleventh run, on branch `m7-1-wip`)** (my decision)
  - Decision: SIP has the event `Receive_root_resolved generation` (non-local) and the rule `resolve_safe_generation` (safe generation := generation, `rebase_entries` and `rebase_deletions` from the old safe generation, nothing else moves, in particular `repository_shard_generations` is left alone). Its rely: a write holds the slot and `safe_generation <= generation`. `write_slot_exclusion` says the write in the slot expects a generation at most the safe generation (the resolution moves the safe generation under a waiting write). The rely of `Receive_finalize_response (Finalize_done ..)` and `Receive_delete_published` now says the reported generation is above (not below) the safe generation, and that of `Receive_delete_done` says it names the safe generation (before: `expected < generation`, `expected <= generation`, `= expected`, which were equal to these by the old slot clause). `system_step` has the joint `root_resolve_adopt` (Root, SIP: `root_fault_step` with `Root_resolved candidate data`, `Receive_root_resolved candidate`); `root_writes` has the third disjunct `root_adopt_step`.
  - Restated statements: `sip_g5_one_root_writer`, `at_most_one_root_writer` (System_Scheduling_Safety), the third conjunct of `finalizes_serialised`, `sip_guarantee_write_task`: `expected <= safe_generation` instead of `=`. `sip_step_finalizing_keeps_entry` says a completed entry has a re-based copy with the same snapshot and shards (the entry itself changes its expected generation).
  - Known consequence still to prove: `link_expected_safe` (a finalize or delete position expects the safe generation) is false for a position in `Await_publication` after the adoption. Plan: non-awaiting positions expect the safe generation, awaiting ones expect at most the safe generation, plus a link that a root in `Fail_publish` or `Resolve_*` has an awaiting finalize or delete.
  - Risk and how to reverse: the rely is a statement about the environment, not a proved fact; it holds in the joint rules because the root's commit generation is its pending generation, above the register (the safe generation). Reverse: drop the rule and the joint (the SIP layer is green without the joint).
- **D95: JAVA-13 is recorded as a candidate; the model assumes A13 (a restore starts only when `pending = generation`)** (my decision, M7.1 thirteenth-run finding)
  - Decision: the restore-versus-ambiguous-delete interleaving (JAVA-13, Q4) is a candidate Java issue. The model adds the named assumption A13 as a guard of `restore_starts_safe` (`pending = generation`), and gives `link_restore_rows` and the restore headline their statement for executions where it holds. The cheaper alternative (weakening the restore rows) is not taken. A new link on the unresolved root blobs is needed either way: the data above the safe generation is the safe data, a finalize result, or a delete result.
  - Why: the model found a trace where a running restore loses blobs; the assumption keeps the proof going and the issue is on file for the maintainer (Q4).
  - Risk and how to reverse: a hidden assumption in guard form; the maintainers may say the Java already prevents it, or that it is a bug with a different fix; restate then.
- **D96: the adoption's candidates are tracked by a ghost set `system_unresolved`, and the invariant over its members is the Q3 core** (my decision, M7.1 fourteenth run)
  - Decision: `system_unresolved` (System_State) holds the new data of a finalize or a delete whose publish failed (`root_fail_answer_finalize`, `root_fail_answer_delete` insert it) and is emptied by `root_resolve_adopt`. At most one root blob lies above the safe generation (a write after a failure resolves first, so `pending = generation + 1`), so an adoption adopts the safe data (a resolution copy) or a member. The links the adoption can break (the copy against the data, the handed copy, the cleanup lists, the restore rows, the shape of the safe data) are restated as clauses on the members (see `steps/M7-1-report.md`), proved in the frozen state (while the set is nonempty no write is in flight and the copy, the handed set and the safe generation stay).
  - Why: the data of a failed publish is no position's data any more and no link names it; a ghost is the smallest state that lets the links say what the adoption makes safe.
  - Risk and how to reverse: the ghost keeps the data of an abandoned write that never landed (harmless: a superset of the candidates); a clause that cannot be proved for a member means the adoption is unsafe in the Java too (Q3), and the model then restates the headline theorems for ambiguous deletes.
- **D97: the answer joints insert only while the pending generation is above the safe one, the adoption hands the copy over, and a restore starts only when nothing is unresolved (M7.1, fifteenth run, branch `m7-1-wip`)** (my decision)
  - Decision: `root_fail_answer_finalize` and `root_fail_answer_delete` insert the new data into `system_unresolved` only if `generation < pending` (after a resolution that adopted the pending blob the answer of the stale write inserts nothing, and the set stays empty while no blob lies above the safe generation). `root_resolve_adopt` adds `adopted_handed` to `system_handed` and empties the set, so the master's copy clause for the adopted data (`link_shard_copy`) is immediate; the extension clause (`link_unresolved_copy`) is an invariant over the members. `restore_starts_safe` requires `pending = generation` (A13, JAVA-13). `delete_started` also holds when a member of the set lacks the snapshot (Q3: the failed delete applies later). The members are described by one conjunction `link_unresolved` in `live_set` (roots above the safe generation, shape, restore rows, cleanup lists, copy).
  - Why: D96's plan inserted at the answer unconditionally, which breaks `generation < pending` for a stale answer (a member that no blob holds and that was built on data the resolution replaced); the handed-over trick removes one of the five member clauses; the broadened `delete_started` keeps `finalized_stays` and `delete_leaves_others` true for a delete adopted after its failure answer.
  - Risk and how to reverse: the ghost set is not Java state; `adopted_handed` only enlarges a ghost. If a member clause turns out unprovable the Java adoption is unsafe in that respect (Q3) and the headline restates for it. Open: the name-injectivity clause of `link_history_sound` is false after an adoption (see the report).
- **D98: the weakening of the name-injectivity conjunct of `link_history_sound` is not enough; propose assumption A14 (M7.1, sixteenth run, NOT yet applied)** (my finding, needs the coordinator)
  - Finding: a create whose name equals that of a snapshot whose finalize failed ambiguously (root blob landed) is admitted (`create_name_ok` looks only at the safe data). The adoption re-bases the entries (`resolve_safe_generation`, D94), the second snapshot then finalizes at the new safe generation, and the data holds two snapshots of one name: the finalize guard checks the id only. `delete_data_sound` (inj on the names of the data) then fails, so the weakening that leaves the second create out of the injective set cannot be carried through the finalize.
  - Proposal: A14: `create_name_ok` also refuses a name that a member of `system_unresolved` carries (Java: the name check at create time is not repeated at finalize; a Java issue candidate to confirm with the maintainer, JAVA-14 if accepted). With it the clause stays as it is, plus: for every member the names of the member and of the entries are injective, and the member is `history_sound` (its generations are used and the chain holds, as at the failed finalize).
  - Risk: a guard that the Java does not have; reverse by restating `delete_data_sound` over a name-aware delete (the delete resolves a name to the set of snapshots).
- **D99: A14 is adopted (D98 accepted): `create_name_ok` also refuses the name of a snapshot in `system_unresolved`; JAVA-14 is recorded as a candidate** (my decision; the Java was checked by reading: the name is checked only at create, `RepositoryData.addSnapshot` dedups by UUID)
  - Decision: the weakening of the name-injectivity conjunct decided earlier does not suffice (D98): after an adoption the second create of the same name can finalize and leave two snapshots with one name in the data. The model adopts A14 as a guard of `create_name_ok`, keeps `link_history_sound` as it stands, and the member clauses of `link_unresolved` need `history_sound` plus injective names over the member and the entries. The earlier decision to weaken the conjunct is superseded.
  - Why: the model shows a trace; the Java check agrees with the model's guards; the assumption keeps the proof going and the issue is on file for the maintainer (Q5).
  - Risk and how to reverse: a hidden assumption in guard form; if the maintainers say the Java prevents it, remove A14 and the guard.
- **D100: the master's copy may differ from a delete's `New_shard_generation`; the not-held conjunct of the copy links is weakened (M7.1, nineteenth run)** (my decision)
  - Decision: `unheld_generation sip key g` is `g = New_shard_generation \<or> \<not> shard_held sip key g`; the not-held conjunct of `link_handed_copy` and `link_unresolved_copy` is stated with it (`unheld_generation_step` keeps it for used generations). `New_shard_generation` has no blob, so no removal list names it.
  - Why: a delete that empties a shard or drops an index writes no generation blob (the new data's generation at that key is `New`); an entry can hold `Shard_init New`, so `shard_held` is true of `New` and no invariant could say the copy differs. The relation is only used to say that a generation can be removed without hurting an entry or the copy, which `New` never needs.
  - Risk and how to reverse: none for the Java (`New` is not a blob). Restating the clause costs nothing for the consumers (they apply it to `Shard_generation uuid`, where it is the old conjunct).
- **D101: the delete's fresh generation is kept apart from the entries, and M7.1 is closed (nineteenth run)** (my decision)
  - Decision: the member clauses of the adoption (`link_unresolved`) gain `link_delete_retained` (for a delete at `Await_publication`, per rewritten shard: old and new generation used, the new listing is the retained map and the old listing includes it) and `link_delete_unheld` (the delete's fresh generation, at `Rewrite_shards` or `Await_publication`, is held by no entry: `unheld_step_general` keeps it, because the only step that can make it the copy is the delete's own publication, `system_step_sip_generations` says that step leaves the delete in `Report_deleted`). The history side of the adoption is `link_unresolved_sound` (System_Sound_History, proved with `link_history_sound` by induction, not a `live_set` conjunct: the data of a member that is the data of a root blob above the safe generation is history sound and its names are distinct from the entries', A14).
  - Why: the delete joint of `link_unresolved_copy_step` (`Receive_delete_failed`) needs the delete's new generation to extend into the master's copy and not to be named by an entry; neither follows from the used set, which lumps the uuids a shard chose and the ones the delete chose. The history clause cannot be a `live_set` conjunct because `history_sound_finalize` is defined after the closure.
  - Risk and how to reverse: each clause is a statement about the model's states proved by the step lemmas; none is an assumption. A missing clause shows as a failing joint, not as a hidden premise.
- **D102: the partial bulk delete is `removal_abandon`, and a leaked blob is never named again (M7.2)** (my decision, from the Java at the pinned commit)
  - Decision: `Blob_Container.delete_response` gains `Delete_failed`; `delete_blobs_ignoring_if_not_exists` is the success (every named blob removed) or a failure with any subset of the named blobs removed (BC-G1 frame, BC-G4 for every outcome). The Java tails (`cleanupUnlinkedShardLevelBlobs`, `cleanupUnlinkedRootAndIndicesBlobs`) catch the failure of `deleteBlobsIgnoringIfNotExists` or of a container `delete`, log it and do not retry, so the model has the rule `removal_abandon key blobs containers`: the record forgets those blobs (any subset of which the call removed) and containers (the drop removed nothing here: a drop that failed after removing some blobs is the listing, single removals and then the abandonment). `removal_remove_blob` takes only a success. The record's other work goes on (the Java's tasks of one list run apart). Component: `removal_abandon_guarantee`, `dc_g3_abandon_leaves_orphans`. System: no new rule (`removal_alone` takes every `removal_step`); `system_step_store_removed`, `removal_step_store`, `generation_ok_removed` speak of a set of removed blobs.
  - Why: this is the Java's failure outcome of the tails (D81: leaked). A removal step, whatever its outcome, removes only listed, unprotected blobs, so the live-set clauses hold as they were.
  - Fault pass: nothing in `System_Headline` or the use-case theorems changed; each statement is over `system_step`, which contains `removal_abandon`. A leaked blob is named again only by data-derived references: the removal lists come from differences of data, leaked blobs are unreferenced by any data (they were removed from the data before the list was made, and the protection clauses keep every referenced blob off every list), new names are fresh (A3), and an abandoned container's index id is not live and cannot be named (L3). So no later operation reads, lists or rewrites a leaked blob.
  - Risk and how to reverse: the abandoned blobs are not collected by the next delete either (the Java's repository cleanup, M10, is the only collector); this is accepted (D81). No Java issue found.
