# Review-and-refactor step (standing brief)

Read [COMMON.md](COMMON.md) first; its rules apply, including committing after every successful
build. Your own brief, `steps/M<n>-R.md`, names the milestone you are reviewing and adds hints
specific to it. This document says what a review-and-refactor step is.

A fresh agent does this step just before a milestone is closed. You did not write the code, which
is the point: you read it as a newcomer would, and you can see what its authors stopped seeing.

## The one hard rule

**Refactoring preserves meaning.** The headline theorem statements (README.md section 4) and the
definitions they depend on keep their meaning. Before you start, record the statements of the
theorems in `Safety.thy` and the definitions of `intact`, `restorable` and the step relation. After
you finish, show that each is unchanged in meaning: identical text, or a renaming or a
restructuring that you can show equivalent (a lemma, or `unfolding`, in a scratch theory). If a
change would alter the model's behaviour or weaken a statement, do not make it. Write it up as a
proposal in the report instead. You are not here to add features, new rules, new fault modes or new
theorems (apart from lemmas that remove duplication).

## What to look for

Work through these in order of payoff, and stop when the value drops.

1. **Large theories.** Any theory over about 800 lines, and any invariant theory that holds
   several unrelated property families. Split along the structure fixed in CONVENTIONS.md section 2:
   one theory per component, one invariant theory per property family. A split needs the new theory
   listed in `ROOT` in dependency order, the layout list in CONVENTIONS.md section 2 updated, and
   imports narrowed so that each theory imports only what it uses. Prefer a split that shortens the
   incremental rebuild: a change to a late theory should not recheck an early one.
2. **Duplication.** Repeated proof patterns across the per-rule preservation lemmas (extract a
   lemma, a named simplification set, or a small proof method with `method`), repeated definitions
   with small differences, repeated case analyses on the same options. Extract the common lemma and
   give it a name that says what it states. Keep the per-rule lemmas, because the plan wants one
   preservation lemma per rule, but let them be short.
3. **Proof robustness and speed.** Proofs that rely on `auto`, `blast` or `force` looping or taking
   seconds, `smt` calls, long `simp` chains with many added lemmas, and any `sledgehammer`-generated
   noise. Rewrite them in a more structured way if a timeout of 5 seconds per command (`isabelle/CLAUDE.md`)
   is not comfortably met. Report the slowest theories before and after.
4. **Naming.** Names follow the Java (CONVENTIONS.md section 1). Find names that do not say what
   the thing is, abbreviations, single-character variables (including in proofs), inconsistent
   naming of the same concept in different theories, and the record-selector clashes that forced
   awkward variable names (`repository_store` and `root_generation` in the reports). Fix them with
   a consistent, mechanical rename. Do not rename a theorem that the plan names.
5. **Documentation.** Each theory should open with a short overview of what it models and what it
   proves, and each definition that is not an obvious Java concept should say what it is for.
   Each rule should name the Java method and phase it models and, where it matters, the reason for
   its step atomicity (DESIGN.md section 3.1). Remove comments that refer to how the model was built
   up, to milestones, or to what will be added later: the theories must read as written in one go
   (DESIGN.md section 1). Where a comment records a real limitation (something not modelled), keep
   it and make it say what is not modelled.
6. **Dead code and clutter.** Unused definitions, lemmas, and imports, and leftover scaffolding.
   Remove them, after checking that nothing uses them.
7. **Consistency with the plan.** Where the model has legitimately diverged from DESIGN.md or
   README.md, update the documents to match the model and say so in the report. Where the model
   contradicts the plan in a way that looks like a mistake, do not silently fix either: list it in
   the report.
8. **Traceability.** CONVENTIONS.md section 3 requires a traceability table. If `TRACEABILITY.md`
   does not exist, create it. It has one row per model rule, giving the Java method and line range
   at the pinned commit, the Java reason for the rule's step atomicity, any abstraction made, and
   any deliberate name deviation. Bring it up to date for the milestone. Rows whose abstraction is
   questionable are marked as open questions.

## How to work

- One kind of change at a time, one build, one commit. A rename is a commit, a theory split is a
  commit, a duplicate-removal is a commit. Never mix a rename with a proof rewrite. Commit after
  every successful build.
- Follow the [snapshot verification workflow](../CONVENTIONS.md#building-and-checking-the-snapshot-session) before each commit.
- Keep a short log of what you changed and measured as you go; it becomes the report.
- Do not trim the earlier step reports or the plan to make them shorter. Update them only where they
  have become wrong.

## No smoke tests

Do not build scratch sessions that exhibit a run to show the rules still fire, and do not prove
reachability of any state. Fidelity to the Java is the argument against vacuity (COMMON.md). The
statement comparison above is the evidence that meaning is preserved.

## Not in scope

New features, new rules or fault modes, new headline theorems, changes to the plan's design
decisions, changes to the assumptions, or anything that changes the meaning of a definition.

## Report

Write `steps/M<n>-R-report.md` (under 60 lines):

- what you split, extracted, renamed and documented, with commit hashes;
- before and after theory sizes and the slowest theories' build times;
- the evidence that the theorem statements and key definitions are unchanged in meaning;
- proposals you did not make because they would change meaning or design;
- discrepancies between the model and the plan you found but did not resolve;
- what the next milestone should do differently because of what you saw (for instance a theory
  that is about to grow too large).

Update the milestone's review row in `steps/README.md` to done with the work commit hash. The
milestone is closed (and tagged) by the orchestrator after reading your report.

## Keep the invariants document current (D55)

From M5-R on, each milestone review updates `doc/invariants.md`: add the invariants and links the milestone introduced, restate the ones it changed (say which assumption broke and why), and update the 'where it is likely
to change' notes of the rest. If a fault milestone makes an invariant false, the document says so and links the decision that replaced it.
