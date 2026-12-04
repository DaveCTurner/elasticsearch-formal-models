# M9-C report: contract review of M9

Documents only; no theory changed, no build (tree as M9-R left it: 134 theories, green). Evidence found with `grep doc/index` and
`grep` on the theories (`mark_shard_missing`, `update_shard_snapshot_failed`, `delete_snapshots_aborted_only` are rule names inside
`Snapshots_In_Progress` and have no index entry of their own).

## What changed (commits)
- `b2ed615` `status.md`: M9 evidence added to 15 rows (BC-G3, BC-G6, CS-G4, SIP-G1, G2, G3, G6, G8, R1, SH-G3, G5, SH-R1, R2, FN-R1, DC-R7).
- `8239edc` `status.md`: section 'M9-C' (rows as the evidence shows, counts, open rows by milestone, cut-point observations).
- `2d22055` contract text: `shard-snapshotter.md` (SH-G3 and Status), `snapshots-in-progress.md` (Status, SIP-G3, SIP-G6, SIP-G8, 'Not modelled in it'), `finalizer.md` (FN-R1 (c)), `cluster-state.md`.
- `e9cf367` `fault-plan.md`: 'State at the close of M9 and what remains', and what M10 must watch.

## Row counts (no status word moved; evidence and notes did)
BC 5 proved, 2 assumed. CS 3 proved, 1 stated, 2 not modelled. SIP 7 proved, 5 stated, 1 partly. SH 5 proved, 1 stated, 4 discharged, 1 assumed.
FN 5 proved, 5 discharged. RP 8/0/6/1. DC 6 proved, 1 stated, 7 discharged. RS 5/0/5. RR 5/0/4/1. MT 1 assumed, 9 not modelled.

## Findings (guarantee against model and Java)
- **SH-G3 text was wrong**: it said the failure reports the generation the master gave. The Java's FAILED carries it but nothing reads it (JAVA-1); the model carries none. Fixed. The other half ('the blobs it leaves are in no data of any generation') has no lemma of its own: it follows from write-before-reference and `failed_shard_not_claimed`. Proved, with that note.
- **SIP-G6 is settled by absence, not proved.** `sip_rely_input` requires `Shard_init` for any shard report, so a late report is a violated premise, not a harmless stutter, and the model cannot show it is dropped. The old note 'the zombie's report is a stutter' was wrong. The real evidence is `entry_started`/`sip_step_entries_started` (a terminal status never returns) plus A19. Stays 'stated'.
- **SIP-G8 differs from the contract in substance**: ABORTED is an entry flag (the active shard stays `Shard_init`), PAUSED is abandon plus republication, so 'ABORTED is final' and 'PAUSED then abort gives FAILED' are not model statements. FAILED and MISSING final: proved. Weakened, text only.
- **FN-R1 (c) and DC-R7 needed no replacement clause**, contrary to the fault plan and README A12 ('must be replaced when a fault milestone lets the two blobs differ'): a result exists only for a success, after both blobs were written. README A12 text is now out of date (README not edited).
- **SIP-G3 text and row** still said the abort was not modelled; fixed (M9.3).
- CS-G4 is not a view in the model; its effects are the terminal-status drop and A19 (assumed). BC-G3 / JAVA-4: a failed shard may leave a partial blob under a fresh name; it is typed and unreferenced. JAVA-4 stays a candidate.
- Contradictions: none.

## Rely conditions still undischarged (milestone)
SH-R4, FN-R5, RS-R4, RR-R5 (A9, M12); FN-R3, DC-R4, SH-R3 across sessions (M11); MT-R1 to R4 (M11); SIP-R1, SIP-R2 guard-shaped, never proved separately (no milestone; the joint rules supply them); RS-R5, RR-R2 (M18). A19 (mechanical zombie, M9.4 or M11).

## Proposed cut-point or id changes (for the user)
None made. Observations: (1) the departure has no SH-side step, only `update_shard_snapshot_failed`; the joint report event has two outcomes plus the departure. (2) The abort is a SIP guarantee but lives in the delete-request rules, proved only through DC use-case theorems; consider an SIP-G8 split (terminal statuses / abort) when ids may change. (3) The Java fails all of a node's shards in one task; the model one per step (D116): the atomicity differs at the CS-G1 boundary, with no safety consequence found. (4) SIP-G6 and SIP-R1 are the same fact seen from both sides; if the zombie data node becomes a step (A19) SIP-R1 should be restated to allow terminal shards and SIP-G6 becomes provable.

## For M10
See `fault-plan.md`. Chiefly: the cleanup is the first collector of orphans (failed shards, failed writes, departed nodes' late writes), so DC-G2 must be about 'unreferenced by anything', and A19's blobs are in no footprint; do the generic `system_step.cases` split before adding clone.

## Java issues
None added. `JAVA_ISSUES.md` untouched. Candidate only (not entered): `removeFailedSnapshotFromClusterState`'s removal from the delete entries has no model; no safety trace found.
