# M3-R: review and refactor M3

Read [COMMON.md](COMMON.md) and then [REVIEW.md](REVIEW.md). Together they are your briefing. This brief adds what is
specific to M3. Do this step after M3.4 is done and committed. You did not write this code: read it as a newcomer.
Current rules apply: commit after every successful build, titles start `M3-R:` with no `Co-Authored-By` line, **no
smoke tests, no scratch demonstrations, no liveness**.

## What M3 consists of

`steps/M3-1-report.md` to `steps/M3-4-report.md` and `steps/M3-4-java-notes.md`, then the theories. Since M2 the model
gained:

- **M3.1** snapshot names and the shard generation blob as a map from snapshot name to data files (changed
  `Repository_Data`, `Shard_Generation_*`, `Repository_Data_Consistency` and the data-node rules);
- **M3.2 and M3.3** the contract framework, in `Rely_Guarantee.thy` and `Contract_Events.thy`, and the boundary event
  types in `Boundary_Events.thy`, none of which any model theory used until M3.4;
- **M3.4** the blob-free SIP machine in six `Snapshots_In_Progress*` theories, the first use of the framework.

## Hints for this review

- **The framework against its first use.** M3.4 used `rely_guarantee` with no shared state and no separate contract machine,
  so nothing yet uses `contract_refinement`, `joint_event_step` or most of the frame lemmas of `Contract_Events` and
  `Rely_Guarantee`. M4.1 (the shard snapshotter) and M4.2 (the root protocol) are expected to use refinement and the
  joint event. **Do not delete** anything the guide says M4.1 and M4.2 need; do report, in a list, exactly which
  definitions and lemmas of the two framework theories no theory uses, and which of those the plan expects to use
  (`steps/M3-2-report.md`, DESIGN.md section 18).
- **The SIP theories.** Six theories, about 3000 lines. Look for duplication between `Queueing`, `Exclusion`,
  `Write_Slot` and `Commit` (the preservation lemmas of one machine over thirteen rules) and for a lemma that could be
  shared. The M2 reviews found that the shared structure is usually the effect of a step on one component of the state.
  Keep one preservation lemma per rule per clause family, but let them be short.
- **`Boundary_Events` against the machine.** M3.4 reports that `Receive_delete_done` carries the new safe generation and
  the shard generations because `delete_response` has no fields for them, and that the machine reads shard results from
  its own state rather than from `finalize_start`. These are mismatches between an interface type and its use. Report
  them with a proposal. **Do not change** the event types or the machine's meaning in this step.
- **Naming and documentation.** Check that each new theory opens with an overview, that rules name the Java method and
  phase and the reason for their atomicity (DESIGN.md section 3.1), and that no comment mentions how the model was
  built up. The theories named `Snapshots_In_Progress_*` are one component; check CONVENTIONS.md section 2 describes the
  split.
- **Traceability.** `TRACEABILITY.md` has no rows for the SIP machine. Add one per rule from
  `steps/M3-4-java-notes.md` (Java method and line range at the pinned commit, atomicity reason, abstraction, name
  deviation), and a note under "Excluded" for what the machine leaves out (SIP-G6, SIP-G8, abort, node events).
- **M3.1.** The M3.1 report says one transient intermediate commit had a guard that was later removed. Check that no trace
  of it remains, and that `shard_names_recorded` and the name-uniqueness clause are documented where they are defined.
- **Plan documents.** Where README.md or DESIGN.md say something about SIP or the framework that the model no longer
  matches, bring them up to date, and list what you changed. Do not change the plan's design decisions.
- **Sizes and speed.** Report the largest theories and the slowest commands before and after. A full build is about a
  minute.
- **Theorems and definitions to protect.** All the theorems of `Safety.thy` and the guarantees proved in
  `Snapshots_In_Progress_Guarantees.thy`, the definitions `intact`, `restorable`, `system_step`, `initial_state`,
  `system_invariant`, and the SIP machine's step relation and its invariant. Use the same kind of before-and-after
  comparison of statements that the M2-R report describes, and say how.

## Acceptance

As in REVIEW.md. The full build passes with no `sorry`, the statements and key definitions are unchanged in meaning, every
change is its own commit with a build before it, and `steps/M3-R-report.md` is committed. Update M3-R in
`steps/README.md` to done with the work commit hash.
