# M3-C report: contract review of M3

Documents only; no theory changed, nothing built. `doc/contracts/status.md` SIP, rely-condition and closing sections updated;
`snapshots-in-progress.md` (status line, Owns, G3, G4, G5, G7, G9, events, existing model, open questions), `framework.md`,
`shard-snapshotter.md`, `finalizer.md`, `delete-and-cleanup.md` and the contracts README edited. No row deleted, no id or cut point
changed. No `JAVA_ISSUES.md` entry: the SIP differences are errors of contract text, not Java problems.

## Row counts (proved / stated / assumed / discharged / not modelled)
SIP 7/4/0/0/2 (was 0/4/0/3/5): G1, G2, G3, G4, G5, G7, G10 proved in the SIP machine; G9, R1, R2, R3 stated; G6, G8 not modelled.
Other tables unchanged in counts: BC 3/1/2/0/0, CS 0/1/0/0/4, SH 3/1/3/2/1, FN 3/0/2/3/2, RP 5/2/1/6/1, DC 2/2/2/4/3,
RS 3/1/2/4/0, RR 0/0/1/1/8, MT 0/0/1/0/9 (notes of SH-G1, SH-G5, SH-R1, SH-R2, SH-R3, FN-R1, FN-R4, RP-R5, DC-R1, DC-R3, RS-R2 changed).
SIP-R1 to R3 went from discharged to stated: the machine takes them as `sip_rely_input`, and their dischargers are proved only on the
monolith.

## Errors of contract text (fixed, ids kept)
1. No `META_DATA` deletion state (two states). 2. SIP-G3: only an executing delete queues new snapshots; a waiting one does not;
a delete request is merged or made waiting, never rejected. 3. SIP-G4: cleanup is rejected, and checks no snapshot entry and no
delete entry, not the write slot. 4. SIP-G5: the re-basing is `BlobStoreRepository`'s, in the commit task; the Java reads the
expected generation from the repository data. 5. SIP-G7: also clones and searchable snapshots; both checks are master tasks on one
state. 6. `finalize_start` does not carry shard results (SIP, FN). 7. DC open question on the flat file set: done in M3.1.

## Substantive mismatches
- **SIP-G9 splits**: ids distinct among the machine's entries (proved); names checked only in the monolith, unique in each written
  generation's data. The machine's `create_snapshot` has no name guard.
- **Redundant delete**: `delete_snapshots_new_entry` allows a second entry where the Java does nothing. An over-approximation; SIP-G3
  and DC-R1 say nothing about two delete entries. Proposal: add the guard when abort is built (M6.4), then add "delete entries cover
  disjoint snapshots" to SIP-G3. Not decided.
- SIP-G1 is proved for three shard statuses only; waiting, paused, failed, aborted, missing are M6.4 and M7.
- SIP-G7's refusals are the guards of the rules; the invariant is what survives (M3.4 said so too).

## Rely conditions
None newly discharged. SH-R1, SH-R2, FN-R1, FN-R4, RP-R3, RP-R5, RS-R3, DC-R1, DC-R3, RS-R2 hold in the monolith because it is
sequential; the SIP machine proves the guarantees that would discharge them (G1, G2, G3, G4, G5, G7) but is not connected, so each
row says so. M6 connects it. SIP-R1, R2 need M6 to show the system's events satisfy `sip_rely_input`. Still undischarged: FN-R3, DC-R4,
SH-R3 across sessions (M7, M9); RR-R2 needs RP-G7 (M7); RP-R6, MT-R4 have no user.

## Proposed changes to cut points or ids (for the user)
1. **`delete_response`**: give `Delete_done` the new safe generation and shard generations (the Java has them in the response's
   `RepositoryData`), and use it in `sip_event`. This is a text and type fix of the interface, not a cut-point error. Evidence: M3.4,
   `Receive_delete_done`.
2. **Finalize hand-over**: the machine reads shard results from its own entries and `finalize_start` carries the snapshot and the expected
   generation only. Texts of SIP and FN now say so. The interface is narrower than the old text, not wider; but it means FN reads
   SIP's entries, so FN's model must take them from the cluster state (shared) when connected. Keep the cut point; confirm at M6.
3. **Re-basing of `repositoryStateId`** belongs to the repository (BSR) in the Java and to SIP's commit steps in the model. It does
   two subsystems' work in one step. Keep the step; the system layer's commit rule must call both sides (RP and SIP). If RP-G4 grows
   a re-basing clause the id SIP-G5 (second sentence) may move to RP: not proposed now.
4. **Boundary types** for cleanup start, cleanup result, create and delete requests exist only in `sip_event`. Move to
   `Boundary_Events` when DC (cleanup, M10) needs them.
5. `report_shard_generation` stays one shared event; the machine has SIP's side only. The joint step is M6's.
6. `DESIGN.md` line 475 still lists `META_DATA` (outside the files this step edits): fix with the plan documents.

## Framework guide
It now says what a subsystem with no shared state looks like (`'shared = unit`, trivial rely, other subsystems only choose events,
hypothesis per rule, no refinement proof). Nothing else found wrong. The unused framework definitions are M3-R's list.

## For M4 onward
M4 builds on the monolith, not on SIP. Read status.md SIP table before M6. A delete must restrict `finalized_snapshots_immutable` and
`protected_blobs` (M2-C), relax `shard_names_recorded`, and add index metadata deduplication first. SIP needs abort markers and failed
shard statuses before SIP-G6 and G8 (M6.4, M7).
