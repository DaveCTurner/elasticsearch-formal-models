# M5-C report: contract review of M5

Documents only: no theory changed, nothing built (the tree builds clean; `system_guarantee_holds_unconditional` has no hypothesis and no `sorry`). Edited: `doc/contracts/status.md`, `delete-and-cleanup.md`, `shard-snapshotter.md`,
`snapshots-in-progress.md`, `finalizer.md`, `restore.md`, `root-protocol.md`, `framework.md`, contracts `README.md`, `cluster-state.md`, new `doc/contracts/fault-plan.md`, `doc/invariants.md`, `README.md` (A11, new A12), `JAVA_ISSUES.md` (JAVA-8, 10, 11 model lines).
No row deleted, no id or cut point changed.

## Row counts (proved / stated / discharged / assumed / not modelled)
BC 3/1/0/2/0, CS 0/1/0/0/4, SIP 7/4/0/0/2, SH 3/1/4/1/2, FN 4/0/5/0/1, RP 5/2/6/1/1, DC 5/3/6/0/0, RS 5/0/5/0/0, RR 0/0/1/1/8, MT 0/0/0/1/9.
Changed since M4-C: SH-R3, SH-R5, FN-R3, DC-R4, DC-R6 moved from assumed to discharged (a theorem in the model, relative to A3, JAVA-8, A11 as encoded); every XX-R row of SH, RP, FN, DC, RS now names its theorem in `System_Discharge`,
`System_Obligations`, `System_Listed_Blobs`, `System_Closure` or `System_Removal_Obligations`; SIP rows no longer 'by construction' (SIP is a system component since M5.5).

## Contract text fixed (ids kept)
DC-G2 (the protected set is `system_protected`, all kinds), DC-G6 (the `dropping` clause L3: D34, D38, D39, A11), DC-R1 (`executing_queued`), DC-R7 (not discharged); SH-R1 (delete half), SH-R3 (weakened confinement, D19, D20);
RS-R2 (the in-use rule and JAVA-9), RS-R5 (the guard `restore_starts_safe`, not RP-G8 alone); RP-G6 (delete half modelled; system consequence is the links), RP-G4 (joint commit);
FN: results are carried by `Finalize_start` and come from the entry (D53, D54), `finalize_done` is the joint commit, FN-R1 (b) and (c); SIP: `finalize_start` carries results, delete starts only with no entry, `executing_queued`, joint commits;
markers renamed to shard snapshot statuses (framework, README, cluster-state; the restore's in-use marker keeps its name); a section 'Assumptions and Java issues this contract depends on' added to FN, SIP, DC.
Safe-generation equality (D68) and jointness of the commit: now stated in FN, RP, SIP, DC texts and the status System section.

## D65 decision
Accepted as an explicit assumption: `finalizer.md` FN-R1 (c), README A12, `doc/invariants.md` section 8. The SH-G1 argument covers a result as the shard reported it (one file set, generation blob then shard-level blob). For a result rewritten by a later
finalize (`rewrite_generations` rewrites `Shard_success`) it needs SH-G6 (history half of SH-G1), which is not modelled, so that part is a sketch. Replace by `link_success_files` by M6.2 at the latest, and before M9.

## Findings
1. **New undischarged guard: DC-R7** (`delete_data_sound`: unique names and `history_sound` of the data the delete reads) is a guard of the delete's start; no `System_*` theory mentions `history_sound`. The M5.6 reports and M5-R's list of guards omit it.
   `finalize_results_ok` (FN-R1 start) is the same shape. Both recorded in invariants section 8. Not audited: the other start guards (an audit step is in `fault-plan.md`, M6.1).
2. `doc/invariants.md` described `rewrite_generations` as re-basing `Shard_init` statuses (four places). The definition rewrites `Shard_success` generations only; `Shard_init` generations come from the predecessor's reported one. Prose fixed; proofs not re-read.
3. The D59 caveat stands: the two emission obligations were the only evidence that a tail's receive guard can hold; the tails' results are vacuous otherwise (fidelity to the Java is the argument).
4. Invariants not tied to a contract row: `link_data_wellformed`, `link_finalize_created`, `container_links`/`live_indices` (proof devices). Section 10 of invariants maps the rest.
5. Spot check: 17 clause definitions read through the index against their prose; statements matched, three prose errors fixed.

## Still open
- Rely rows undischarged across sessions: FN-R3, DC-R4, SH-R3 (M7). RR-R2 needs RP-G7 (M7). RP-R6, MT-R4 unused. SH-R4, RP-R7, CS-G1 to G4: by construction, M7 and M12.
- Assumptions the theorems rest on: A3, A9, A11 with JAVA-10 and JAVA-12, JAVA-6, JAVA-8, JAVA-9, A12 (D65); JAVA-11 is an M11 proof obligation. README section 5 and `JAVA_ISSUES.md` now agree with the model (A11 encoded, A12 added, JAVA-10 model line, JAVA-8 no locale group).
- SH-G6 not modelled; the monolith theorems (`no_lost_updates`) have no system restatement before M6.6.

## Proposals for the user (no cut point or id changed)
- Make 'repository data wellformedness' (`link_data_wellformed`) a guarantee of FN and DC if M6 needs it at a boundary.
- Build SH-G6 in M6.1 and prove `link_history_sound` and `link_success_files` in M6.2, removing two guards.

## For M7
`doc/contracts/fault-plan.md` lists, for M7 to M18, the rows and invariants each milestone weakens, plus the debts to settle first.
