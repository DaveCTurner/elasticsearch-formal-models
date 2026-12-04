# M10-C report: contract review of M10

Documents only; no theory changed, no build (tree as M10-R left it: 134 theories, green). Evidence by `grep doc/index`.

## What changed (commits, titles `M10-C:`)
- `status.md` rows: SIP-G4, SIP-G7, DC-G1, DC-G2, DC-R1, DC-R3, SH-G1 to G4, SH-R1 to R3, FN-G4, FN-G5 gained M10 evidence.
- `status.md` section 'M10-C' (rows, open rows OPEN-1 to OPEN-3, counts, cut points).
- Contract text: `delete-and-cleanup.md` (Existing model said the cleanup is not built; OPEN-1 note), `finalizer.md` (said FN-G3 and FN-G4 not modelled; clone needs no finalizer case), `snapshots-in-progress.md` (Status line).
- `DESIGN.md` M3.4 bullet (SIP-G6 and SIP-G8 'wait for phase F'): now says what M9 and M10 built.
- `fault-plan.md`: 'State at the close of M10 and what M11 must watch'.

## Row counts
No status word moved. BC 5/0/0/2/0; CS 3/1/0/0/2; SIP 7/5/0/0/0 + 1 partly; SH 5/1/4/1/0; FN 5/0/5/0/0; RP 8/0/6/1/0; DC 6/1/7/0/0; RS 5/0/5/0/0; RR 5/0/4/1/0; MT 0/0/0/1/9 (proved/stated/discharged/assumed/not modelled).

## Findings (guarantee against model and Java)
- **SIP-G4, SIP-G7 (clones), DC-G1, DC-R1, DC-R3:** proved or discharged with named lemmas (`sip_g7_clone_of_deleted_refused`, `sip_g7_delete_of_clone_source_refused`, `repository_cleanup_list_unreferenced`, `scheduling_exclusion`).
- **DC-G2 for the cleanup is proved with a gap (OPEN-1):** `removal_unprotected` holds for cleanup records, and `repository_cleanup_containers_unprotected` for dropped containers; for stale root blobs it holds by the guard of `removal_create_record`, not by a theorem, because no clause says a running restore's snapshot is in the safe data. Proposed `link_restore_snapshot_in_data` (sketch in M10-R-report). `link_restore_rows` covers restores with indices only.
- **FN rows:** finalizer unchanged by clone, confirmed (a clone entry is finalized by `finalize_add_snapshot`; source metadata reads not modelled).
- **K3a `link_held_cleanup`:** unchanged and unaffected: it is about the finalize's emitted list; the repository cleanup gave cases to K2 and K2c only.
- **Wrong or stale text:** the three contract documents above and rows SIP-G4, SIP-G7 (fixed). DC-G1 and DC-G2 in `delete-and-cleanup.md` are worded for the finalize and delete tails; the cleanup's statements are the paragraph 'The repository cleanup operation (M10.2)'. Not rewritten (ids and cut points untouched).
- Contradictions: none.

## Rely conditions still undischarged (milestone)
SH-R4, FN-R5, RS-R4, RR-R5 (A9, M12); FN-R3, DC-R4, SH-R3 across sessions, MT-R1 to MT-R4 (M11); SIP-R1, SIP-R2 guard-shaped (no milestone); RS-R5, RR-R2 (M18); A19 (M9.4 or M11). New: OPEN-1 (M11).

## Proposed cut-point or id changes (for the user; none made)
1. The repository cleanup is split across SIP-G4 (exclusion) and DC (work), with no id for the cleanup's own guarantees: DC-G1 and DC-G2 are worded for finalize and delete tails. Consider DC-G8 (cleanup's list is unreferenced and unprotected) when ids may change.
2. OPEN-1 belongs to SIP-G7 (restore side) and DC-G2 together: two contracts, one fact, as SIP-G6 and SIP-R1 in M9-C.
3. A clone is two cluster-state tasks in the Java and one in the model (CS-G1 boundary); no safety consequence found.

## For M11
`fault-plan.md` section 'State at the close of M10' lists the rows to build (MT-G1 to G6, MT-R1 to R4, FN-G4, FN-R3, RP-G7, RP-R6, SIP-R1 to R3, CS-G3, DC-R4) and the invariants that break (`link_finalize_slot`, `link_delete_slot`, `link_root_data`, `link_expected_safe`, `link_register_safe`, `link_unresolved_*`, `link_records_*`, `link_held_*`, L4, `link_restore_rows`). The takeover must resume or fail clone and cleanup entries as well. D123: expect 26 to 31 theories to change.

## Java issues
None added; `JAVA_ISSUES.md` untouched. Candidate only: a late blob of a departed node (A19) under a named container is never collected by the Java's cleanup (space, not safety).
