# M4-C report: contract review of M4

Documents only; no theory changed, nothing built. Edited: `doc/contracts/status.md` (SH, FN, RP tables, header), `shard-snapshotter.md`, `root-protocol.md`,
`finalizer.md`, `framework.md`. No row deleted, no id or cut point changed. No `JAVA_ISSUES.md` entry: every finding is an error of contract text or a modelling gap.

## Row counts (proved / stated / assumed / discharged / not modelled)
SH 3/1/3/2/1, FN 4/0/2/3/1, RP 5/2/1/6/1, other tables unchanged. No row changed status in M4: the changes are evidence (the components first, the monolith second)
and notes. Discharged rows stay "discharged" for the monolith only; no rely condition is marked discharged by a component (M5.3).

## Errors of contract text (fixed, ids kept)
1. SH-G1 claimed `index-g'` lists the history of `g`; the record cannot state that. Rewritten, with where the history half lives (`shard_generation_invariant`, FN-G1 and RP-G6).
2. SH-G2 now says the report step writes and deletes no blob. SH Owns and Events in: markers read and answered, two ghosts, `INIT` is an environment step.
3. RP-G6 rewritten (published data is the caller's, built on the safe generation); "keeps snapshots" is FN-G1's and the delete's (DC-G5, DC-G6).
4. RP-G4: the state filter and re-basing are SIP's side of the commit. 5. RP-R3 split into the start guard and `rely_root_references_stay`.
6. FN-R2: a guard on receiving `Published` plus rely conjuncts. 7. FN text: deduplication and idempotent `add_snapshot` are now modelled; cleanup-list type named
(DC's Events in already named it); FN open questions answered or restated.

## Substantive mismatches
- RP-G6 as first written is false for a delete. The monolith theorems (`no_lost_updates`, `written_data_keeps_finalized`) prove the old form only because no delete exists.
- Only monolith evidence remains for: `no_lost_updates`, `created_snapshot_restorable`, `repository_never_corrupted`, `shard_generation_invariant`. At the system layer (M6) they are
  FN-G1 + RP-G6 (`rp_g6_commit_built_on_safe`) + typing of blobs by name (`content_fits`), and for a delete DC-G5 and DC-G6.
- FN-G4 (`fn_g4_add_snapshot_idempotent`) and `rp_g5_corruption_detector_never_fires` are the definitions read back: weak evidence. The FN-G1 "data of g" is the data FN read, equal to
  the data of `g` only while `rely_finalize_expected_stays` holds.
- FN reads a copy of the shard results (`finalize_results`); the contract said "from cluster state". Text fixed; the interface is wider than SIP's contract describes (see proposals).

## Rely conditions with no existing discharger (at component level)
- **M5.1 (removal component):** DC-G2 for SH-R1, FN-R1, FN's protected set, RP-R4 (`rely_root_roots_stay`, `rely_root_safe_data_stays`) and RP-R3 (b) for a delete (DC-G1); DC-G6 (shared blobs).
  M5 must also extend DC-G2's protected set with the history files of in-flight shard records (already an open question in delete-and-cleanup.md).
- **M5.3 (composition):** every conjunct of `shard_rely`, `root_rely`, `finalizer_rely` against the steps of the other components (the three tables in the M4 reports).
- **M6 (SIP connected):** SIP-G1, G2, G3, G5, G9, SIP-R1 (a result only for an `INIT` shard) behind `rely_shard_markers`, FN-R4 and RP-R5. The SIP guarantees are proved in the machine only.
- **M7:** FN-R3 and SH-R3 across sessions (#167743 shape), CS-G1 to CS-G4 behind RP-R1 and RP-R7, the register under a stale master.
- **Unused:** RP-R6 (no listing), RP-R7 (no ambiguity).

## Cut points and interfaces (proposals for the user to decide)
1. **The history half of SH-G1 belongs to no contract.** `shard_generation_invariant` relates SH's blob to the repository data; the components cannot state it (M4.1 report). Proposal: a
   new id `FN-G6` (or `SH-G6`, a system-layer clause owned like DC's protected set): "the shard generation blob a published data lists contains every shard snapshot the data records".
2. **The commit event has three sides** (RP: register; FN: `Published` received; SIP: state filter and re-basing). `joint_event_step` has two. Proposal: name the commit once, in the README
   events table, and give `joint_event_step` a three-sided form in M5.3 (framework change under D5).
3. **FN's events `Root_write_sent` and `Root_published` are separate constructors from RP's `Root_requested` and `Root_answered`** (M4-R). Proposal: one boundary type in `Boundary_Events`, or
   a mapping lemma stated in M5.3. No contract text depends on which.
4. **"FN's protected set" is in FN-G2 and in DC-G2** (`rely_finalize_references_stay`). Not a conflict, but the contract states it twice; proposal: FN-G2 states only write-before-reference, DC-G2 owns
   the set (as the text already says).
5. **Shard results as a view.** FN needs SIP's result view and SIP's entries hold it. Proposal: SIP's contract exports a read-only view (the entry's shard generations) and FN-R1 cites it.
6. **The two ghosts** (used UUIDs, overwrite flag) are in SH and FN identically. Proposal: one shared basics record, library locale (M4-R proposals), before DC and RS.

## Framework (`framework.md`)
Checked against three components: steps 1 to 5 and the recipe are accurate. Step 6 (contract refinement) was done by none of them (no `contract_refinement` interpretation anywhere in the
components); noted. The obligations never use the `reachable_state` premise (they prove it for any rely step). M5.3 needs: joint events with three sides, environment events as labelled
steps with a sum event type, a library of the shared basics (write-once rely, ghosts, one-record-changes lemma), and a lemma shape that turns a table row into the proof that another component's
step satisfies a conjunct. Added as a section to `framework.md`.

## For M5
Delete and restore will each need the same rely conjuncts and step lemmas as SH, RP and FN: extract the shared basics first (M4-R). DC must state which snapshots a delete removes (DC-G5, DC-G6),
since RP-G6 no longer does, and must skip FN's protected set and RP's two stay conjuncts. FN's dedup (shared index metadata blobs) is now in the model, so DC-G6 can be proved.

Open questions removed with a note: SH-G1 history half (answered: not SH's), the FN dedup gap (answered: modelled in M4.3), RP-G6 text (restated). Added: SH ghosts and markers in the footprint, the
FN identifier abstraction.
