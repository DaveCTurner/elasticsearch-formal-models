# Contract review step (standing brief)

Read [COMMON.md](COMMON.md) first; its rules apply (commit after every edit, no smoke tests, no liveness).
Your own brief, `steps/M<n>-C.md`, names the milestone and the contracts it touched. This document says what a
contract review is.

The documents in `doc/contracts/` are **hypotheses**. They say where the subsystem boundaries are and what each
side promises and relies on. We will only learn whether they are good by building the model against them. A
contract review runs at the end of every milestone, after the code review (`M<n>-R`), and tests the contracts
against what the milestone built and learned. You edit documents and, at most, grep the theories. You do not
change theories and do not need to build.

## What to do

1. **Maintain `doc/contracts/status.md`.** One table per contract, one row per guarantee `XX-G<n>` and per
   rely condition `XX-R<n>`, with these columns: the id, the status, the evidence, a note. Status is one of:
   - **not modelled**: nothing in the model corresponds yet;
   - **stated**: a definition or clause says it, not proved;
   - **proved**: a lemma or theorem proves it, with the theory and lemma name as evidence;
   - **discharged**: (rely conditions) the discharger named in the contract is itself proved or assumed;
   - **assumed**: it is an assumption (A1 to A10) or a Java change the theorems depend on (JAVA-6, JAVA-8);
   - **contradicted**: the model or the Java shows it false or too strong. Say how.
   Create the file at the first review. Later reviews update it. Keep every row, never delete one.
2. **Test each guarantee against the model and the Java.** Is the statement in the contract what the model
   actually proves, or only something nearby? Is it what the Java does (read the Java where the milestone touched
   it)? Fix errors of *text* in the contract. Where the guarantee and the model differ in substance, record it in
   the status table and the report.
3. **Test each rely condition.** Is its discharger real: does the cited guarantee exist, hold, and suffice? Look
   for gaps, for circularity beyond the one the index describes, and for rely conditions that turned out to be
   stronger than any discharger offers. List every rely condition still undischarged, and say which later milestone
   has to discharge it.
4. **Test the cut points.** Where did the structure of the model fight the contract boundaries? Signs: a proof
   that needed information from across a boundary; an invariant clause that belongs to no contract, or to two; an
   interface that is wider than its document says; an event the contracts do not mention; a rule that does two
   subsystems' work. **Do not move cut points or change contract ids yourself.** Describe each problem and propose
   a change in the report. The user decides.
5. **Update the sections of each contract that the milestone changed**: "Existing model" (which theories and
   lemmas now implement it) and "Open questions" (resolved ones removed with a note of the answer; new ones added).
   Mark a contract's **Status** line (draft, partly modelled, modelled).
6. **Java findings.** If the review turns up a possible Java problem, add a candidate entry to `JAVA_ISSUES.md` using
   its template and the next free number. Do not investigate beyond reading.

## Not in scope

Changing theories, building, adding guarantees that nothing in the model or the Java supports, renumbering ids,
changing the cut points, liveness.

## Report

`steps/M<n>-C-report.md`, under 60 lines:

- counts of rows by status for each contract, and what changed since the last review;
- contradictions and substantive mismatches between a guarantee and the model or the Java;
- rely conditions still undischarged, and the milestone that must discharge each;
- **proposed changes to cut points or ids**, each with the evidence for it, for the user to decide;
- anything the next milestone should be told.

Update the milestone's contract-review row in `steps/README.md` to done with the work commit hash. The milestone is
closed (and tagged) by the orchestrator after reading this report and the code-review report.
