# M5-C: contract review of M5

Read [COMMON.md](COMMON.md) and then [CONTRACT-REVIEW.md](CONTRACT-REVIEW.md). Together they are your briefing. This brief adds what is specific to M5. The previous review is `steps/M4-C-report.md`, and `doc/contracts/status.md` is the table you maintain.
You edit documents and read theories. You change no theory and you do not build. Current rules: commit after every edit, titles start `M5-C:` with no `Co-Authored-By` line, no smoke tests, no liveness.

## What M5 built, against the contracts

Read `steps/M5-1-report.md` to `steps/M5-5-report.md`, `steps/M5-9-report.md` (the M5.6 working report, a long sequence of sessions), `steps/M5-AC-report.md`, `steps/M5-R-report.md` and `doc/decisions.md` D14 onwards, then the contracts and the theories:
the delete (DC), the removal tails, the restore component (RS), the `protects` footprints (D14), the system layer (`System_*`), the live set and the links, and `system_guarantee_holds_unconditional`.

- **Every `XX-R` rely row must now be marked discharged** in `doc/contracts/status.md` where the system layer proves it (`System_Discharge`, `System_Removal_Obligations`, `System_Closure`), with the theorem name; list any rely condition that is
  still an assumption, and any that was removed from a contract or weakened (D19 SH confinement, D59 the two emission obligations, D34 L3, D53 and D54 the finalizer results).
- **Contract text that the M5 work found wrong or missing**: DC-G2 and DC-G6 (the protected set and the `dropping` clause, D38 and D39), SH-R3 (confinement, D19), RS-R5 (D42), RP-G6, the in-use rule, the delete's start, FN-R1 (the results come from the entry, D54), SIP-G3 to G5 (the
  delete starts only with no entries; `executing_queued`). Fix the *text* (keep ids) and record each change in the status table and the report.
- **Assumptions and Java issues that the theorems now depend on**: A3, A11, JAVA-6, JAVA-8, JAVA-9, JAVA-10, JAVA-12 (and JAVA-11 as a takeover proof obligation). Check that each contract that depends on one says so, and that README section 5 and `JAVA_ISSUES.md` agree with the model.
- **The invariants document** `doc/invariants.md` (written in M5-R): check it against the contracts and the status table, and list any invariant that is not tied to a contract id.
- **Contracts for the fault milestones**: for each of M7 onward, name the contract rows that the milestone will weaken (use the 'where it is likely to change' notes of `doc/invariants.md`), so M7 starts with a list.

## Acceptance

`doc/contracts/status.md` current to the M5 close; `steps/M5-C-report.md` (up to 70 lines) with what changed and what is still open; every edit committed. Update M5-C in `steps/README.md`. Then the orchestrator tags `m5`.

## Open debt carried from M5.6 (D65, D67)

The finalizer's `finalize_start` has a guard `finalize_results_covered` (D65): every result names a generation, and the shard-level snapshot blob lists only data blobs of that generation blob. It stands in for the invariant `link_success_files`. Decide and record: either state it as an
explicit assumption of the finalizer's contract (`doc/contracts/finalizer.md`, with the SH-G1 argument for why it holds) or schedule the proof as a `live_set` clause. List it in `doc/invariants.md` (M5-R) under assumptions-in-the-shape-of-guards, with the guards D40 and D42 if M5-AC has not removed them.
