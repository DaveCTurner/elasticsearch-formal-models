# M7-C report: contract review of M7

Done. Documents only; no theory changed, no build needed (the tree is as M7-R left it: 131 theories, green).

## What changed (commits)
- `4ad18c1` `doc/contracts/status.md`: evidence columns of BC-G1, BC-G5, CS-G2, CS-G3, CS-G4, SIP-R3, SH-G3, FN-G3, RP-G4, RP-G7, RP-R1, RP-R5, RP-R7, DC-G3, DC-G4, FN-R3, DC-R4, SH-R3, SH-R4 (marked `M7-C:`; every theorem name was checked against the sources). Statuses moved: BC-G5 stated to proved (used, by the resolution's listing), CS-G2 not modelled to proved for the deposed master, CS-G3 to proved (no new rule, D106), RP-G4 stated to proved (system), RP-R7 discharged for real (the ambiguity is modelled), FN-G3 and DC-G3 no longer say the `Publish_failed` answer is not joined. SH-G3 stays not modelled, deferred to M9.
- `0082b20` status.md section 'M7-C': deliverable to theorem to rows table; every open row grouped by the milestone that settles it (M8, M9, M10, M11, M12, M16, M17, M18, none); the guards (A13 to A17, the M5 and M6 guards); counts; no cut-point change.
- README: 'What the theorems assume' rewritten (it still said 'no zombie masters ... M7 to M11'); A1 to A17 are listed, the faults of M7 are named, and the restated `no_lost_updates` exception is in section 4.
- `5260a77` `doc/questions-for-maintainer.md`: a table at the top of open questions Q1 to Q6 and one of candidate Java issues (id, line, what the model assumes meanwhile, settling milestone).
- `3db59ef` `doc/contracts/fault-plan.md`: 'Plan for M8' (rows, invariants, first three things).

## Mismatches between prose and model found
- `System_Headline` prose (a theory, so not changed here) does not mention A13 (the `pending = generation` part of `restore_starts_safe`), A14 (`create_name_ok` refuses names of unresolved data), A15, A16, A17, JAVA-13 and JAVA-14; it does say the zombie master is in `System_Zombies` and its `no_lost_updates` is restated correctly. Proposal: add one bullet for A13 to A17 to the prose of `System_Headline` (a prose-only edit that needs a rebuild).
- `doc/invariants.md` agreed with the definitions after M7-R (names and attributions checked by script); README section 5 A1 to A17 agree with the model; JAVA-6 to JAVA-14 statuses agree with the assumptions (A13, A14 are the guards for JAVA-13, JAVA-14); Q1 to Q6 agree with the model's stated assumptions.
- The older tables of status.md (the 'M6-C' open-row table, the 'Rows that hold because of the model's shape' list) still name M7 as the settling milestone for rows M7 settled; the M7-C section supersedes them and says so. Not rewritten (rows and history are kept).

## Open rows
Counts after M7 are in status.md. Settled by M8: RR rows, RP-G8, DC-G7, A10; M9: SIP-G6, SIP-G8, SH-G3, SH-G5, CS-G4, the A12 replacement; M10: SIP-G4, SIP-G7, DC-G1, DC-G2 (clone); M11: MT rows, FN-R3, DC-R4, SH-R3 across sessions, A16, JAVA-11; M12: BC-G2, SH-R4, FN-R5, RS-R4, RR-R5, A15, A17, Q6; M16: CS-G5, MT-G6; M17: `create_indices_ok`; M18: `restore_starts_safe`, Q4.

## Proposed changes to cut points or ids
None. Observations: the member clauses `link_unresolved_*` belong to no contract (system links); the zombie tenure is outside `system` by design (a session per component may be needed by M11).

## For M8
See 'Plan for M8' in `doc/contracts/fault-plan.md`: define what `observe` ranges over first (a ghost history of the roots that were ever present, including late landings and unresolved members); prove the theorem for generations at or below the safe one before a root above it (Q4); make the removal of old roots (DC-G7) explicit.

No Java issue added; `JAVA_ISSUES.md` unchanged.
