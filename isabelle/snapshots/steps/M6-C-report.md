# M6-C report: contract review of M6

Documents only: no theory changed, nothing built. Edited: `doc/contracts/status.md`, `fault-plan.md`, `finalizer.md`, `root-protocol.md`, `restore.md`, `shard-snapshotter.md`, `delete-and-cleanup.md`, contracts `README.md` (status lines), `README.md` (A12), `JAVA_ISSUES.md` (JAVA-6 model note), `doc/invariants.md` (section 8). No id or cut point changed, no row deleted.

## Row counts (proved / stated / discharged / assumed / not modelled)
BC 3/1/0/2/0, CS 0/1/0/0/4, SIP 7/4/0/0/2, SH 4/1/4/1/1, FN 4/0/5/0/1, RP 5/2/6/1/1, DC 5/2/7/0/0, RS 5/0/5/0/0, RR 0/0/1/1/8, MT 0/0/0/1/9.
Since M5-C: DC-R7 is discharged (`System_Sound_History.delete_start_guards_implied`, D75); SH-G6 is proved at component and system. The use-case theorems added evidence to 33 rows (SIP-G1 to G5, G7, G10; SH-G1, G2, G4, G6; FN-G1, G2, G4, G5; RP-G1 to G6, G8; DC-G1, G2, G4 to G6, DC-R7; RS-G1 to G3, RS-R2, RS-R5) and moved no other status. `status.md` ends with a table of the seven theorem groups and the rows each is evidence for.

## Open rows, by milestone (full table at the end of `status.md`)
M7: CS-G1 to G3, SIP-R3, RP-G4, RP-G7, RP-R1, RP-R7, FN-G3, SH-G3, DC-G3, BC-G2, SH-R4 and the across-session reading of FN-R3, DC-R4, SH-R3. M8: RR rows, RP-G8, DC-G7, BC-G5. M9: SIP-G6, SIP-G8 (with the abort), SH-G5, CS-G4, the clause replacing A12. M11: MT rows, JAVA-11. M16: CS-G5, MT-G6. M17: `create_indices_ok`. M18: `restore_starts_safe`.
Guards in guard form, each with reason and milestone, are in the same table: the delete's `targets`, `create_indices_ok`, `create_name_ok`, `restore_starts_safe`, A3's freshness, and D74's proved-implied guards.

## Disagreements found and fixed (text only)
1. README A12 and `finalizer.md` FN-R1 (c) still called the covered-results fact an assumption encoded as a guard with SH-G6 'not yet modelled'; it is a theorem since D73 (`chain_covered`). `status.md` row text (FN-R1, DC-R7, SIP-R1, SIP-G9) and the section on 'rows that hold by construction' still said 'the monolith is sequential' or 'not yet connected'; rewritten.
2. `JAVA_ISSUES.md` JAVA-6 said it was not necessary before M7 and named a hypothesis group `fix_java_6`; the model encodes the fixed behaviour (`link_expected_safe`) and has no hypothesis group (D66).
3. `doc/invariants.md` section 8 still listed five guards as M5-C left them; rewritten as proved implied / faithful / assumptions in guard form. README section 4, 'What the theorems assume', `System_Headline` prose and invariants section 8 now name the same four execution-restricting guards (README and the Headline prose omit A3's `event_snapshots` freshness, which they cover as 'A3 as freshness').
4. RP, RS and SH contracts had no 'Assumptions and Java issues this contract depends on' section; added (JAVA-6, JAVA-8, JAVA-9, JAVA-10, JAVA-12, A3, A9). README section 5 A1 to A12, JAVA_ISSUES and the contracts now agree with the model; JAVA-11 stays a takeover obligation.

## Findings about the contracts
- The use-case theorems needed no information across a boundary that the contracts hide: each came from `system_guarantee_and_live_set`. Invariants without a contract row: `link_data_wellformed`, `link_finalize_created`, `container_links`, `live_indices`, `link_history_sound` (proof devices, invariants.md section 10). The M5-C proposal stands: make repository data wellformedness a guarantee of FN and DC if the remote reader (M8) needs it at a boundary.
- `repository_data_consistent` of the retired monolith (every shard generation recorded by a snapshot) is not restated in full; only the delete-compatible part is (`data_wellformed`).
- `delete_is_all_or_nothing` is easy (the safe data is intact whatever a delete has done); its content is in `snapshot_leaves_only_by_delete` and `delete_leaves_others`. It covers the safe generation only; the pending generation is readable from M8.
- No Java issue found; nothing added to `JAVA_ISSUES.md`.

## Proposed changes to cut points or ids (for the user)
None. One option for M7: resolve the delete's target names inside the start rule so the guard `targets <= snapshots old` becomes a failure outcome (DC contract text).

## For M7 (plan in `fault-plan.md`, section 'State at the close of M6 ...')
First three things: (1) failure outcomes of the blob operations and a restated `system_step_store` (its breakage list is the M7 work list); (2) the resolution rule RP-G7 with sessions and ambiguous tasks, keeping the joint commits and restating `link_register_safe` and `link_expected_safe`; (3) replace the delete-target and create guards by outcomes where the Java has them, re-prove the two `*_start_guards_implied` theorems, and list which guards remain.
