# M2-C report: contract review of M2

Documents only; no theory changed, nothing built. `doc/contracts/status.md` is new (112 rows, one per guarantee and
rely condition). Each contract got its status line, existing-model section (M2-R split, H1) and open questions updated,
one commit each (384bc2c to 13947ab). No row is **contradicted**. First review, so no change column.

Rows (proved / stated / assumed / discharged / not modelled): BC 3/1/2/0/0, CS 0/1/0/0/4, SIP 0/4/0/3/5,
SH 3/1/3/2/1, FN 3/0/2/3/2, RP 5/2/1/6/1, DC 2/2/2/4/3, RS 3/1/2/4/0, RR 0/0/1/1/8, MT 0/0/1/0/9.

## Mismatches between a contract and the model or the Java

1. **RP-G8 was too strong** (text fixed): it said every readable generation is intact. The finalize cleanup deletes
   obsolete shard generation blobs while an older root may remain, so an old root can reference an absent blob. What
   holds is that every finalized snapshot's restore blobs stay present (`finalized_snapshot_blobs_present`); intact holds
   for the safe generation. Read RR-G2 and RR-G4 that way.
2. **SH-G1 is proved only as an inclusion of files**: the model's generation blob lists files, not entries keyed by name
   (M3.1 changes this).
3. **FN: no index metadata deduplication in the model** (`get_repository_data` picks a fresh UUID; the Java shares
   `meta-` blobs by identifier, BSR 2067-2077). DC-G6 is untestable until it is added. **FN-G4** (idempotent
   `add_snapshot`) is not modelled, since ids are fresh; MT-G1 needs it.
4. **DC-G2's protected set covers only the kinds the finalize cleanup removes** (root and shard generation blobs), not
   data blobs (M2.4 note). DC now says so. DC-G7 and FN-G5 hold as written; DC-G7 is exercised only against the master.
5. **RP-G1 is stronger in the model than in the Java**: the model reads `pending` from cluster state, the Java from a
   cached field (JAVA-6). The Java's `latestKnownRepoGen >= newGen` check in step 2 was missing from the contract (added).
6. **Zombie root blob** (M2.5): the ghost `written_repository_data` is set at the root write, before step 3 can reject it.
   RP now records it as the decision for M5.
Internal steps against `M0-java-notes.md`: SH omitted the null-generation LIST, the missing-blob recovery and the name check
(BSR 3585), added. Order of effects otherwise matches (generation blob before data blobs, `snap-` last, metadata
concurrent, cleanup after the report).

## Rely conditions discharged only by construction (list at the end of status.md)

Delete half of SH-R1, FN-R1, RP-R3, RS-R3, and DC-R1, DC-R3, RS-R2 (M3); serialisation SH-R2, FN-R4, RP-R5 (M3, M4);
RP-R1, RP-R7, SIP-R3 (M5: one master, no ambiguity); the A9 reads SH-R4, FN-R5, RS-R4, RR-R5 (M5: reliable store).
**Undischarged**: FN-R3, DC-R4, SH-R3 across sessions (the #167743 shape, M5 and M9); RR-R2 needs RP-G7 (M5, JAVA-6);
RP-R6 and MT-R4 (A8) have no user yet.

## Proposed changes to cut points or ids (none made; the user decides)

- `report_shard_generation` does two subsystems' work: one step updates SIP's shard status and removes SH's record
  (`shard_step_frame` must treat it apart). Keep the step, and state in SH and SIP that it is their one shared event.
- The finalize cleanup tail has no owner in SIP: it overlaps the next snapshot, and SIP-G4 is about the repository
  cleanup operation only. Make SIP-G4 name that operation and add a SIP guarantee that nothing waits for a finalize tail.
- `protected_blobs` mentions shard records, statuses and the finalize record, so it belongs to no one contract. Make it a
  system-layer clause owned by DC, with SH and FN naming what they add to it.

## For M3 and later

- Read status.md first. A delete must restrict `finalized_snapshots_immutable` and `finalized_snapshot_blobs_never_change`
  to snapshots whose delete has not started, and extend `protected_blobs` to data blobs.
- Add index metadata deduplication before or with the delete.
- No `JAVA_ISSUES.md` entry added: nothing new about the Java turned up.
