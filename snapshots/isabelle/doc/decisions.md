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
- **D3: Added step M5.3, the system composition** (my decision)
  - Decision: a step at the end of phase S that provides the product of components, shared objects, joint events and the
    assume-guarantee theorem, so the use cases (M6) can cite guarantees without opening any component.
  - Why: the framework of M3.2 describes one component and its environment, and the plan had no step that composes them.
  - Risk and how to reverse: it may need rework once M4.1 to M5.2 show what a component looks like. It is scheduled after them
    for that reason.
- **D4: The session build timeout is 1000 s** (my decision, from the M4.1 report)
  - Decision: `CLAUDE.md` gives `-o timeout=1000` for the full build. The `timeout` option bounds the whole session, and the
    session needs about 65 s and is growing. The per-command timeout for `process_theories` (5 s) is unchanged.
  - Why: the old 60 s would kill a healthy build. A generous bound still catches a hang.
  - Risk and how to reverse: a looping proof is caught later. Lower the number in `CLAUDE.md`.
- **D5: Framework changes are deferred to M5.3** (my decision, from the M4.1 report)
  - Decision: the M4.1 proposals (environment events as labelled steps with a sum event type, dropping the unused
    `reachable_state` premise, a library locale for "one keyed record changes" components) are not made now. M4.1 fitted
    without change. They are reconsidered at M5.3, when the composition needs labelled environment events for joint events.
  - Why: changing the framework while components are being written would force reworking them. The need is concrete only at
    composition time.
  - Risk and how to reverse: components may need a small adaptation at M5.3.
- **D6: The finalize cleanup list is a boundary event emitted by the finalizer** (my decision, M4.3)
  - Decision: the finalizer component fixes the cleanup list at its commit step and *emits* it (a new `Boundary_Events` type,
    added in M4.3); the cleanup tail's records belong to the removal component (M5.1). The contract already had
    `cleanup_list(blobs)` in DC's events in. The finalizer does not own the tail.
  - Why: the tail outlives the finalize and overlaps later operations (SIP-G10), so it is a separate activity, and its
    safety (DC-G2, DC-G3) is DC's.
  - Risk and how to reverse: the event type may need adjusting when DC is built. It is a types-only theory change.
