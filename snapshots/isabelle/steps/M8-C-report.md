# M8-C report: contract review of M8

Done. Documents only; no theory changed, no build needed (tree as M8-R left it: 133 theories, green).

## What changed (commits)
- `f3c7e9c` `doc/contracts/status.md`: evidence columns checked against the theories and corrected: RR-G1 (the cited lemma `reader_world_step_store` had been removed in M8-R; now the type of `reader_step` and `world_step`), RR-R4, RR-R5 (A18), RR-R6 (not modelled to discharged: `root_at_or_above_safe_intact`, `lives_on_restorable`), RP-G8 and DC-G7 (stale 'not modelled (M8)' text replaced). New section 'M8-C': the evidence, the open rows after M8 by settling milestone (M9, M10, M11, M12, M13, M14, M16, M17, M18, none), the guards A13 to A18, counts (RR 5 proved, 4 discharged, 1 assumed), cut points.
- `doc/questions-for-maintainer.md`: Q7 and JAVA-15 added to the two summary tables (model assumes A18; settled by M12 or your answer); JAVA-3 note updated (its obligation is discharged by `lives_on_step`).
- `doc/contracts/fault-plan.md`: 'Plan for M9': the statuses the model lacks (`shard_snapshot_status` has only queued, init, success; needs failed, missing, aborted, the data node's failure event, the node identity on a report), the rows and invariants M9 weakens (from the 'May change: M9' notes), Q2 and Q3, JAVA-1 and JAVA-2, and the first three things.

## Agreement check (c)
README section 4 and 'What the theorems assume' (A18 only for the reader's theorems), `System_Headline` prose (fixed in M8-R: JAVA-15, A18, Q1 to Q7), `doc/invariants.md` section 17, the contract `remote-reader.md` and the status table all give the restated form (`restorable_data` of the data read; `world_deleted`). No disagreement left.

## Substantive findings
- RR-G2 holds only with A18; this is the one guard the reader adds (candidate JAVA-15, Q7). It is not yet an obstacle for the writing cluster. The decision (keep A18, restate for a read atomic with the listing, or forbid a late landing below the safe generation) is the user's.
- RP-G8 as written ('every generation an outside reader can read is intact') is proved only for roots at or above the safe generation; below it the contract text still differs (the finalize cleanup removes older roots and shard blobs), which RR-R4 accepts as a clean failure. Text corrected earlier; no change in substance.

## Undischarged rely conditions
RR-R5 (A9, M12). Open rows by milestone are in status.md; the reader leaves none for M9 to M11 except through RR-R2 (restores, M18).

## Proposed cut-point or id changes
None. Observation: the reader is outside `system_step`; if M11 or M18 need the reader's cluster state it should become a participant with its own footprint.

## For M9
See 'Plan for M9' in `doc/contracts/fault-plan.md`. No Java issue added (JAVA-15 was recorded in M8.1).
