# M11-C report: contract review of M11

Documents only; no theory changed, no build (tree as M11-R left it: 134 theories, green). Evidence by `grep doc/index`. Brief: the orchestrator's prompt.

## What changed (commits, titles `M11-C:`)
- `status.md` rows: MT-G1 to G6, MT-R1 to R4 rewritten; FN-G4, FN-R3, FN-R5, RP-G7, RP-R6, SIP-R1 to R3, CS-G3, DC-G4, DC-G5 gained M11 notes; new section 'M11-C' (rows, JAVA-11, open rows OPEN-4 to OPEN-7, OPEN-1 moved, counts, cut points).
- Contract text: `master-takeover.md` (Status, MT-G1, MT-G2, MT-G3, Existing model, Open questions, the JAVA-10 and JAVA-11 sections), `finalizer.md` (FN-R3, FN-R5, open questions).
- `fault-plan.md`: 'State at the close of M11 and what M12 to M18 must watch'.

## Row counts (proved / stated / discharged / assumed / not modelled)
MT 3/0/3/2/1 + 1 weakened (was 0/0/0/1/9). FN 4/0/5/0/0 + 1 weakened (FN-G4 at the system layer). Other contracts unchanged from M10-C: BC 5/0/0/2/0; CS 3/1/0/0/2; SIP 7/5/0/0/0 + 1 partly; SH 5/1/4/1/0; RP 8/0/6/1/0; DC 6/1/7/0/0; RS 5/0/5/0/0; RR 5/0/4/1/0.

## Substantive mismatches between guarantee, model and Java
- **MT-G1 weakened.** The contract's scenario (old master wrote the root, new master re-finalizes, `add_snapshot` returns the data unchanged) is not followed: `finalize_read_existing_data` requires the snapshot absent. Same for FN-G4 at the system layer (OPEN-4). The component theorem `fn_g4_add_snapshot_idempotent` is the definition, as before.
- **MT-G2 holds only given A21.** For the JAVA-16 interleaving the contract's 'keeps every earlier snapshot' is false in the Java. A21 belongs to no contract; MT-G2 now names it.
- **FN-R5 restated, FN-R3 text too strong.** 'Absent' became `metadata_clear`, 'no overwrite' became 'no content change' (D133). FN-R3 across sessions has no discharger beyond A3 and JAVA-8; the row says so (MT-G4 assumed).
- **JAVA-11 obligation: discharged, with a caveat.** The model has no master identity, so an ABA is an ordinary run and a failover is `master_takeover` plus a fresh delete start from the entry; DC-G4 and DC-G5 hold in every reachable state (`system_guarantee_holds_unconditional`, `delete_publishes_removed_data`). The caveat: a second run of a delete after the first run's publication (the Java asserts, tests only) is a lost execution, since the delete start requires its targets in the data it reads. The JAVA-10 across a master change question is answered by `zombie_removal_removes_only_unprotected` and the A11 guard reading the entries.
- **MT-G3 text.** The model does not abandon the old tails: it over-approximates (they stay as removal records, under the protected set).
- Wrong text fixed: SIP-R3 ('A16 until M11'), a stray note in the MT-R3 row, 'Existing model: None' in `master-takeover.md`.

## Open rows
- **OPEN-1** (`link_restore_snapshot_in_data`): still not in any theory; the takeover adds no case because restores are untouched. Moved to M12.
- **OPEN-4 to OPEN-7, M12:** the four takeover abstractions (idempotent finalize of a present snapshot; no-partial-metadata invariant; clone records and shard snapshots kept; unissued writes of a dropped operation).
- Rely conditions with no discharger: FN-R3 across sessions (A3, JAVA-8), SH-R3 across sessions (OPEN-6, M12), RS-R2 and RS-R5 (M18), RP-G1 cached view (M17), CS-G4, CS-G5, MT-G6 (M16 or never).

## Proposed changes to cut points or ids (for the user)
1. A21 belongs to no contract. Proposal: list it as a rely of MT-G2 (done in text); give it a row id (for example `MT-R5`) if the user wants it tracked as a rely. No id added by me.
2. `copy_related` (the master's copy of the data against the data in finalize or delete) is a clause over FN or DC data and SIP entries that sits in no contract. Proposal: own it in `root-protocol.md` (the master's copy of the register is RP's) or keep it as a system clause and say so in `framework.md`.
3. The slot (`write_task`) is SIP's, but `same_except_slot` shows it is the one SIP field that Finalize, Delete and Root read; `snapshots-in-progress.md` should list it among the events out.

## For the next milestone
M12 must treat the four abstractions as store weakenings (see `fault-plan.md`, 'State at the close of M11'); every `system_step.cases` proof (about 30 theories) carries the takeover case; a new master-local position needs a case in `master_takeover` and `takeover_orphans`.

## Java issue candidates
None new. JAVA-16 (candidate, recorded) is why MT-G2 is conditional. `JAVA_ISSUES.md` untouched.
