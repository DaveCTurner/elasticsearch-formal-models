# M17-C report: contract review of M17.1

Documents only; no theory changed, no build. Commits `80e9398` and the report commit (titles `M17-C:`).

## What changed
- `doc/contracts/status.md`: new section 'M17-C' with rows RP-G1, RP-G8, RS-R5, RV-G1 to RV-G5, RV-R1 to RV-R4, A11, A13, A18, A10, A21, A25, each with evidence (theory and lemma) and a note; counts; undischarged list; text fixes; two cut-point observations. The M17 rows of the two 'later milestone' tables now say built (M17.1).
- `doc/contracts/repository-view.md`: status 'modelled', RV-G4 text fixed, sections 'Existing model' and 'Open questions'.
- `doc/contracts/fault-plan.md`: 'State at the close of M17 and what M18 must watch' (seven points) and the complete assumption list of the README table split into Java changes, environment behaviour and modelling abstractions.

## Row counts
RV (9 rows): proved (world) 4 (G1, G2, G4, G5), proved under A25 1 (G3), discharged 1 (R1), assumed 3 (R2 = A25, R3 = A13, R4 = A18). RP-G1 stays proved (the Java differs, text only); RP-G8 stays proved; RS-R5 stays discharged by an assumed guard (A13). Since M16-C: RP-G1 and CS-G4's view are no longer open; no row became contradicted.

## Substantive findings
- RV-G4 said the delete is covered by a theorem. Only the finalize is (`view_finalize_guard_implied`); the delete's read is the safe data by RV-G2. Text fixed in the contract and the status table.
- RV-G3 (`view_create_indices_ok`) takes the create's index resolution as a premise: no theorem says that every create step of the model resolved against its view, because the view is not in `system_step`. It is the right shape for A25 (a guard justified by a theorem) but is a limit of what is proved.
- RP-G1: no theorem says the object's pending is at most the register's; `view_apply_metadata` takes the current register, and lag arises only from the register moving on. The Java's repeat of a claimed generation is refused by the write-once root blob and resolved by JAVA-6. Stated as text.
- A11 has two halves; the create half is derived from A25, the delete half (JAVA-10) is still an assumed Java fix.
- A13 stays assumed for a reason independent of the view: no comparison at the restore marker and no look at `pending`; JAVA-13's mechanism is unchanged. `view_restore_start_safe` splits the guard into the two halves.

## Rely conditions still undischarged
FN-R3 across sessions, MT-G4 (A3, JAVA-8); RS-R2, RS-R5 (M18: A13, JAVA-9, JAVA-13); RV-R2, RV-R3, RV-R4 are Java behaviours (A25, A13, A18).

## Proposed changes to cut points or ids (not applied)
None needed. Observation for the user: the view being a world means every use of it is a theorem about a hypothetical read; M18 should do the same for the restore and not add the view to `system_step` (about 30 theories case on it, D148).

## For M18
See `fault-plan.md`: the restore's read is `view_reads`; `view_restore_start_safe` splits A13; the overwrite window (A23, JAVA-17) and the re-run of a dropped finalize (A22) are unchanged; the restart replaces the view (`view_restart`).

## Java-issue candidates (not added; `JAVA_ISSUES.md` untouched)
- JAVA-12's fix has no known statement for the clone and delete starts (`executeConsistentStateUpdate`, `SnapshotsService.java` 735-790): the same window exists, and they read the data inside a task. The maintainer's check should cover them. Already noted in JAVA-12's findings; a possible separate sub-question.
- The restore start (`RestoreService.java:402`) is the one reader of the view with no generation check: the same fix as A25 (compare the generation read with the register at the marker) would turn A13's first half into a theorem. Candidate extension of JAVA-13.
