# Instructions common to every step agent

You are one step of the plan in `isabelle/snapshots/README.md`. You have a fresh context: this
file and your own brief (`steps/<id>.md`) are your entire briefing, together with the documents
they point to. Do only your step. Other steps are done by other agents, in order.

## Read first

1. Your brief, `isabelle/snapshots/steps/<id>.md`.
2. `isabelle/CLAUDE.md`: how to run Isabelle, format and build. Follow it exactly.
3. `isabelle/snapshots/README.md` sections 1 to 4 and the milestone your step belongs to
   (section 6).
4. `isabelle/snapshots/DESIGN.md` sections 1 to 3 (rules for the model, boundaries, composition
   and step granularity), plus the sections your brief names.
5. `isabelle/snapshots/CONVENTIONS.md` sections 1 to 2 (naming, layout).
6. Notes left by earlier steps: `isabelle/snapshots/steps/*-report.md` and, if it exists,
   `steps/M0-java-notes.md`.

## Ground rules

- **Scope.** Edit only files under `isabelle/snapshots/`. The elasticsearch checkout at
  `/Users/davidturner/src/elasticsearch-main` is read-only. It has unrelated uncommitted changes
  on a feature branch, so use the commit pinned in `isabelle/snapshots/README.md` as the reference
  and check that any Java file you rely on is unchanged from that commit.
- **No `sorry`, no `quick_and_dirty`, no `skip_proofs`.** A step is not done until it builds
  clean. If you cannot finish, commit nothing broken: leave the tree at the last good commit
  (`git stash` or `git checkout -- <files>` for your own uncommitted edits) and write
  `steps/<id>-notes.md` describing exactly what is stuck.
- **Design rules from the plan apply.** Theories are the production components in
  CONVENTIONS.md section 2, not features. Types are refined in place as needed, never wrapped.
  Names follow the Java. No single-character variables. No comments about milestones or history.
  Create a theory only when its component first has content, using the names fixed in
  CONVENTIONS.md section 2. Keep the types and the state minimal for this step, and extend them
  in place only as far as your step needs.
- **Fidelity.** Model the Java's real sequence of effects and its real atomicity boundaries
  (DESIGN.md section 3.1). Where you must abstract, say so in a comment at the definition and
  record it in the report. Where you suspect the Java differs from the plan, do not paper over it:
  record the question in the report, and if it threatens a safety property add a candidate entry
  to `JAVA_ISSUES.md` using its template.
- **Documentation in the theories.** Every definition that is not obviously a Java concept gets a
  short explanatory comment. Each rule says which Java method and phase it models.
- **No smoke tests, no non-vacuity demonstrations, no liveness.** Do not build scratch sessions or
  theories that exhibit an explicit run, prove that a state is reachable, or show that the rules "can
  fire", and do not discard such work afterwards. At this stage fidelity to the Java, which we know mostly
  works, is the argument that the model is not vacuous. The modelling effort is for **safety**. Liveness
  (that something eventually happens, that a snapshot finishes) is much harder than safety, and in practice
  safety modelling finds the more interesting bugs. If a theorem looks suspiciously easy, say so in the
  report and stop there.
- **Counterexample checks are optional.** Nitpick and Quickcheck are not a required step, and you do not record
  or report them. In this model they have mostly said "outside the supported fragment" or found nothing, even for
  deliberately false control claims, so they cost time and gave little. A failed proof attempt already shows
  whether an invariant is wrong. Use them only when a proof is stuck and you suspect the goal is false.
- **Proof effort.** If a proof is hard, first ask whether the invariant is wrong (it often is).
  If a proof of a lemma takes more than a few attempts, split the lemma. Do not weaken a headline
  theorem to make it go through: record the obstacle in `steps/<id>-notes.md` instead.
- **Reformat, build, commit, every time.** Run the formatter and the full build as in
  `isabelle/CLAUDE.md`. **Every successful build is followed by a commit** of the files that changed, before
  you start the next edit. Do not accumulate several edits, theories or lemmas between commits:
  a build that passes is a checkpoint, and uncommitted work is at risk. A commit is cheap, so
  err towards more of them. The final commit of the step also contains the report.

## Commits

- Stage specific paths under `isabelle/snapshots/` (`git add <paths>`). Never `git add -A` or
  `git add .`, and never commit anything outside `isabelle/snapshots/`.
- Never push, never amend commits you did not make in this step, never force anything.
- Message: a short imperative subject that **starts with the step id when the commit belongs to a step**
  (`M3.1: Key the shard generation blob by snapshot name`, `M2-R: Split Protection_Invariants`,
  `M4-C: Review the SH contract`), a blank line, then a few lines of body saying what and why. Commits that
  belong to no step (housekeeping, plan documents) have a plain subject. **No `Co-Authored-By` trailer and no other
  attribution line.**

- Commit the report file in the same final commit as the work it describes.

## Report

Write `isabelle/snapshots/steps/<id>-report.md` (under 60 lines) containing:

- what you built, with the theories and the main definitions and lemma names;
- modelling decisions and abstractions, and why;
- open questions about the Java or the plan, and any `JAVA_ISSUES.md` entries added;
- anything the next step must know (names it should reuse, invariants it must extend);
- the exact build command you ran and its final line of output.

Your final message back to the orchestrator is at most 200 words: whether the step is done and
committed, the commit hash, and the three most important things to know.

## Size is not a reason to stop (D28, D30)

If a step is not finished, continue it under the same id (resume the same agent where possible, or start a fresh one with the same goal). Split a step only when the work has a meaningful
subdivision with its own deliverable. **A proof of a couple of thousand lines, or a case split over thirty rules, is normal here and is never a reason to stop, defer a clause or restructure
instead of proving.** Stop only at a genuine blocker (a false statement, a missing fact that needs a design decision, a Java question), and report it as that. A clean build is a commit point, not a stopping point.

## Work in the shared tree, and leave unfinished work there (D45)

Work in `isabelle/snapshots`, never in a scratch directory or a scratch session. The reason: if an agent gets stuck with an incomplete proof or a failing build, another agent can bring it to
completion only if the work is in the shared path. So:

- Develop proofs in real theories in this directory and check them with `process_theories -d .` or the normal build.
- If you must stop with a proof that does not yet build, leave it in the tree as a theory that is **not yet listed in `ROOT`** (so the build stays clean and no `sorry` enters a built theory), name it
  for what it holds (not `Dev` or `Scratch`), commit it with a message beginning `<step id>: WIP` that says which lemma fails and why, and say in your hand-back which files are unfinished.
- A successor starts from that file: finish it, add it to `ROOT`, and commit when it builds.
- Do not kill processes you did not start.

## The theory index (D47)

`doc/theory-index.md` and `doc/index/<Theory>.txt` list every definition, type, locale and theorem of each theory with its source line range, generated from Isabelle's theory export by
`scripts/make_theory_index.py`. To find something, `grep -rn NAME doc/index` and then read only that line range of the theory; do not read whole theory files. The index may drift from the sources.
**At the end of your run, regenerate it** with `python3 -I scripts/make_theory_index.py --build` (it removes this session's heap and rebuilds with `-o export_theory`, about the cost of one full build; run it
only when no other agent is building) and commit `doc/theory-index.md` and `doc/index/` with the message `<step id>: Regenerate the theory index`. If it fails, say so in your hand-back and do not retry more than once.

For the System_* theories read `doc/system-digest.md` first: it says what each holds and where the key definitions are.

## Fast builds (D61)

The full build now takes about 40 seconds with `-o threads=8 -o parallel_proofs=1 -o timeout=300` (`isabelle/CLAUDE.md` has the command, which needs `-b` so the heap is written), and a new theory can be checked in about 8 seconds with `process_theories` against the built
heap (`isabelle/CLAUDE.md`, 'The fast loop'). Develop new theories in `wip/` (not listed in `ROOT`) with the fast loop, and run the full build before each commit. `process_theories` uses ONE thread (so a hang is the last line of the log); `threads`, `parallel_proofs` and `timeout` may differ between the tools, `quick_and_dirty=false` must always be passed and the build must use `-b` (`isabelle/CLAUDE.md`).

## A WIP branch for a change that cannot be built in small green steps (D88)

Some fault steps add a rule that breaks many theories at once: no green build exists until they are all repaired. Do NOT carry that work as a patch file. Instead: `git switch -c <step>-wip` (for example `m7-1-wip`), apply or write the change there, and **commit after every repaired theory even while the full build is red**
(titles `<step id>: WIP ...`, saying which theories still fail). The next run, with the same step id, starts with `git switch <step>-wip` and sees exactly the failing state. When the full build is green and the reports are updated, switch back to the main branch (`2026/11/27/snapshots-model`) and `git merge --ff-only <step>-wip`
(or `git merge` if the main branch moved), delete the WIP branch, and continue on main. The main branch always builds green. Never leave the working tree on a WIP branch without saying so in your hand-back. Use the build in the working tree (`isabelle build -b ...`) on whichever branch is checked out; remember that switching branches changes the sources, so the heap is stale: run the build after switching.
