# M4-R: review and refactor M4

Read [COMMON.md](COMMON.md) and then [REVIEW.md](REVIEW.md). Together they are your briefing. This brief adds what is
specific to M4. Do this step after M4.3 is done and committed. You did not write this code: read it as a newcomer. Current rules
apply: commit after every successful build, titles start `M4-R:` with no `Co-Authored-By` line, **no smoke tests, no scratch
demonstrations, no liveness**. The full build command is in `isabelle/CLAUDE.md`.

## What M4 consists of

Three primary components, built to the recipe of `steps/M4-1-report.md`, each its own state types, rules, named rely conjuncts and
named guarantee clauses, importing only data-level theories and the framework (`doc/decisions.md` D1 and D2):

- **M4.1** `Shard_Snapshotter_*` (about 2100 lines),
- **M4.2** `Root_Protocol_*` (about 1450 lines),
- **M4.3** `Finalizer_*` (about 1900 lines), and `Boundary_Events.thy` gained the cleanup-list type.

Read `steps/M4-1-report.md`, `steps/M4-2-report.md`, `steps/M4-3-report.md`, then the theories.

## Hints for this review

- **Three components against one recipe.** They share a shape (Contract, Rely, Steps, Writes, Guarantees) and probably repeat
  small generic lemmas: "one keyed record changes and the store extends", frame lemmas for a rule that writes one blob, facts about
  `reachable_blobs` under a store that only loses unreferenced blobs, UUID-supply lemmas. List every lemma that appears in two or
  more components with the same statement. **Extract only exact duplicates**, into one basics theory named for what it holds
  (CONVENTIONS.md section 2: basics theories are few and created on need), and import it from the components. Do **not** change the
  framework locales (`Rely_Guarantee`, `Contract_Events`): `doc/decisions.md` D5 defers that to M5.3. Propose, in the report, any
  further common library the next components (delete, restore) would use.
- **The recipe itself.** Check that the three components follow it consistently: the footprint recorded at the head of each
  `*_Contract.thy`, rely conjuncts named `rely_*` with their contract ids in the comment, clauses marked local, shared or mixed,
  position constructors named so they do not clash with the monolith (M4.2 renamed them for that reason). Make the names
  consistent across the components, without changing meaning. Record the final recipe, as it now stands, in a short
  section of `doc/contracts/framework.md` (under 40 added lines).
- **Independence from the monolith.** Check by script that no component theory imports (directly or transitively) any of the
  monolithic state or step theories (`Blob_Store_Repository*`, `Snapshot_Shards_Service`, `Snapshots_Service`, `Restore_Service`, `System*`,
  `Integrity_*`, `Generation_*`, `Protection_*`, `Restore_*`, `Shard_Generation_*`), and report the import graph of the components. This
  is the property that lets the monolith be deleted at M6.6.
- **Traceability.** `TRACEABILITY.md` has rows for the monolith's rules. The components duplicate those rules. Add rows for the
  components' rules (Java method and line range at the pinned commit, atomicity reason, abstraction), and a column or a section
  mapping each component rule to the monolith rule it was ported from, so that the monolith's rows can be retired with it.
  List the rules that exist only in a component (for example index-metadata deduplication and the cleanup-list emission).
- **Sizes and speed.** Report the largest theories and the slowest commands before and after. A full build is about 70 s.
- **Documentation.** Each theory has an overview, each rule names the Java method and phase and its atomicity, no comment says how
  the model was built up. Where a comment records something not modelled (SH-G3, failure outcomes, RP-G7), keep it and make it
  precise.
- **Plan documents.** Where README.md, DESIGN.md or CONVENTIONS.md describe the components and the model differs, bring them up to
  date. List what you changed. Do not change decisions.
- **Theorems and definitions to protect.** The monolith: nothing may change (verify `git diff m3 HEAD` shows no monolith theory
  touched, apart from `ROOT`, `Boundary_Events.thy` and the new theories). The components: every guarantee theorem and its
  clauses, the rely definitions, the rules, the step relations, and the framework instances. Use the before-and-after statement
  comparison of the M3-R report and say how.

## Acceptance

As in REVIEW.md. The full build passes with no `sorry`, statements and key definitions are unchanged in meaning, every change is its
own commit with a build before it, and `steps/M4-R-report.md` is committed. Update M4-R in `steps/README.md` to done with the work
commit hash and link the brief.
