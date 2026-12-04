# M12-C report: contract review of M12

Documents only; no theory changed, no build (tree as M12-R left it, green). Evidence by `grep doc/index`. Brief: the orchestrator's prompt. Commits titled `M12-C:`.

## What changed
- `status.md`: rows MT-G1, MT-G2, FN-G4, BC-G2, SH-R4, RR-R5 corrected; new section 'M12-C' (rows changed with evidence, MT-G1 answer, open rows OPEN-8 to OPEN-12, text fixes, counts, cut points); the 'rows that hold because of the model's shape' bullet.
- Contract text: `blob-container.md` (BC-G5, BC-G6, listing row, derived names, Existing model, open questions), `restore.md` (Status, RS-G2, RS-G5, RS-R4, dependency list), `remote-reader.md` (observe, RR-G2, RR-G3, RR-R5, open question), `finalizer.md` (FN-R5 with A23, zombie paragraph, dependencies A21 to A23, FN-G4 open question), `master-takeover.md` (Status), `shard-snapshotter.md` (SH-R4).
- `fault-plan.md`: 'State at the close of M12 and what M13 to M18 must watch', with all assumptions and who could discharge them.

## Row counts (proved / stated / discharged / assumed / not modelled)
MT 4/0/3/2/1 (was 3/0/3/2/1 + 1 weakened); FN 5/0/5/0/0 (was 4/0/5/0/0 + 1 weakened); SH 5/2/4/0/0 (was 5/1/4/1/0); RR 5/1/4/0/0 (was 5/0/4/1/0). Unchanged: BC 5/0/0/2/0; CS 3/1/0/0/2; SIP 7/5/0/0/0 + 1 partly; RP 8/0/6/1/0; DC 6/1/7/0/0; RS 5/0/5/0/0.

## Substantive mismatches
- **MT-G1 is unweakened at the system layer.** `System_Data_Agreement.finalize_guard_implied` (from `data_agreement_reachable`) shows the guard `results_listed` never excludes an execution, so the idempotent re-run is followed. It needs A21 (`agree_ordered`) and the Java's `isWritingToRepository` guard of the delete start. The M11-C row text 'NOT modelled' was stale and is corrected.
- **BC-G6 text was false for the component.** 'An overwrite is atomic (A9)' contradicts `write_blob_overwriting`: the destructive outcome exists in `Blob_Container`; the system never sees it only because of A23, a guard inside the finalizer's failure rule.
- **RS-G2 and RR-G2 are about presence, not success.** A restore's read may fail in the window and a cut stream (`restore_read_fails`, run ends); the contract said 'every read finds its blob' and 'can restore at any later time'. Fixed in both texts.
- **SH-R4 and RR-R5 no longer rest on A9's atomic overwrite**, but their evidence is an argument, not a lemma; the M12.2 table cited `read_blob_failed_store`, which does not exist (corrected to `read_blob_failed`). The rows are 'stated' now.
- **OPEN-6 and OPEN-7 are closed by assumption A22, not by proof.** MT-G2 still holds for every reachable state, but the unissued writes of a dropped operation are not steps.

## Rely conditions still undischarged, and who
FN-R3 across sessions, MT-G4 (A3, JAVA-8: no discharger in the Java); RS-R2, RS-R5 (M18); RP-G1 and RP-R5 cache views (M17); CS-G4, CS-G5, MT-G6, MT-R4 for the unknown generation (M16 or never). A21 to A23 have no row (see proposals).

## Assumptions and discharge
Full list in `fault-plan.md` 'State at the close of M12': A1, A2, A6 never; A4, A5, A7 M13; A9, A15, A23, A3 (index ids) M14; A8 recovery M16; A10, A11/JAVA-12, A18, A21 interplay M17; A13 and JAVA-9 M18; A17, A19, A22 together by a zombie slot step (OPEN-8, unscheduled); only by a Java fix: A3 with JAVA-8, A11, A14, A21, A23. A12 is a theorem.

## Open rows added
OPEN-8 (late writes as steps: A22, A19, A17), OPEN-9 (a listing that shows a deleted blob), OPEN-10 (A23, JAVA-17 and Q9), OPEN-11 (`metadata_clear` refuses a partial blob the Java overwrites), OPEN-12 (no torn content, only absent, short, or a failed read).

## Proposed changes to cut points or ids (for the user)
1. A21, A22 and A23 belong to no contract row. Proposal: add rely rows `MT-R5` (A21, a rely of MT-G2), `MT-R6` (A22, for the dropped operations) and `FN-R6` (A23, the overwrite of the derived-name blobs); today they are named in the text of MT-G2 and FN-R5 only. No id added by me.
2. `data_agreement` (data in play of FN, DC, RP with SIP's `entries_ordered`) is a clause of no contract, like `copy_related` (M11-C): own it in `framework.md` as a system clause or give `root-protocol.md` the data-in-play. `entries_ordered` is a SIP invariant with no SIP-G row.
3. A23 is a guard inside a finalizer rule that restates a container outcome: BC should own it as a rely of BC-G6 ('no existing blob changes') rather than a guard of FN's rule.
4. If M18 wants 'a restore never fails for a missing object', either the Java writes derived names atomically (the A23 and JAVA-17 fix) or the claim excludes the window; the contract RS-G2 should then say which.

## For the next milestone (M13)
A7 is the first assumption to become a hypothesis; state is single-repository (register, slot, orphans, entries), so M13 needs a keyed state or a product of systems, and `master_takeover` and `data_agreement` are per repository. BC-G1 (frame) is the isolation lemma.

## Java issue candidates
None new. JAVA-17 (recorded in M12-R) is why A23 is an assumption. `JAVA_ISSUES.md` untouched.
