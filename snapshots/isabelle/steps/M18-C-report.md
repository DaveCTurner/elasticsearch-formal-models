# M18-C report: contract review of M18.1

Documents only; no theory changed, no build. Commits titled `M18-C:`.

## What changed
- `doc/contracts/status.md`: an M18.1 note on each RS row (RS-G2, RS-G3, RS-G4 lemma name fixed, RS-R1, RS-R2, RS-R5), a new row RS-G6, the M18 row of the guard table marked built, and a section 'M18-C' with rows for RS-G2, RS-G3, RS-G6, RS-R1, RS-R2, RS-R5, A13, A26 (new), A23 (residual) and JAVA-9, each with evidence, plus counts, undischarged rely conditions, text fixes, cut-point observations and Java candidates.
- `doc/contracts/restore.md`: status line, RS-G2 (marker task), RS-R1, RS-R5 (the check is the assumed fix; the unfixed task is not modelled), 'Faults and zombies', 'Existing model' (it named retired monolith theories), 'Open questions' (the unprotected reads), the A9/JAVA-9 paragraph (it said the guard hides the failure).
- `doc/contracts/fault-plan.md`: 'State at the close of M18': four residuals and a list of what a further milestone could do.

## Row counts (RS)
proved: RS-G1 to RS-G6 (RS-G2 strengthened, RS-G6 new; both under A26); discharged: RS-R1 to RS-R4; RS-R5 discharged by an assumed check (A26, A13). No row contradicted. Other contracts: RV-R3 is now the first half of A26 (still assumed); nothing else changed.

## Substantive findings
- RS-G2 and RS-G6 hold for restores with a marker; the master's reads before the marker are read records with no footprint, and no theorem and no contract row covers them. This is exactly the JAVA-9 window.
- The status table's RS-G4 evidence named `restore_start_adds_one_footprint`, which no longer exists (now `restore_start_shards_adds_one_footprint`): fixed. `restore.md` still said the guard hides the Java's failure and that the monolith theories implement the contract: fixed.
- RS-R2 (SIP-G7) gives nothing before the marker: the check (A26) covers that window, not SIP.
- The restore theorems are the footprint theorems plus the structure; suspiciously easy by the report's own account, and the Java is the argument.

## Rely conditions still undischarged
RS-R2 (window before the marker) and RS-R5: A26, A13 (JAVA-9, JAVA-13). FN-R3 across sessions, MT-G4 (A3, JAVA-8). RV-R2 (A25), RV-R4 (A18) are Java behaviours.

## Proposed cut-point or id changes (not applied)
None. Observations for the user: (1) no id names the window of the master's unprotected reads; it is text in `restore.md`. (2) A26 spans RS, RP, SIP and RV and belongs to no contract, like `create_indices_ok` (a composition guard). (3) The marker rule carries the check as a guard of `system_step`; the view is still not a participant, so the first half of A26 is a theorem about a hypothetical read (`view_restore_start_safe`).

## Java-issue candidates (JAVA_ISSUES.md untouched)
- The fix of JAVA-9 needs the task to know the generation the master read: `RestoreSnapshotStateTask` carries the data's contents, not its generation (`RestoreService.java:724`).
- The master's reads before the marker (2328, 2373) are invisible to the delete-start check (`SnapshotDeletionStartBatcher.java:311-317, 441-454`): the JAVA-12 window for the clone and delete starts is the same shape.
- The re-run of a dropped finalize (A22) rewrites `snap-S`/`meta-S` under a running restore: with A23 a failed read, not corruption.

## For a further milestone
See `fault-plan.md` 'State at the close of M18': OPEN-2, 8 to 14 still open; the unfixed task as a rule; the view as a participant for the restore; a theorem for the unprotected reads.
