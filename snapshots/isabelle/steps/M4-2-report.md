# M4.2 report: the root protocol as a primary component

Done. Work commits f5554c6 (contract), 4fecfc3 (rely), 25763bf (steps), ccd8a48 (guarantees), 2ff7663 (documents); the report commit follows.
No `JAVA_ISSUES.md` entry. Imports: `Contract_Events`, `Boundary_Events`, `Cluster_State`, `Repository_Data` only. No monolith theory, no existing theory changed except `ROOT` (and the documents).

## Built
- `Root_Protocol_Contract.thy` (about 410 lines): `root_write` (positions `Claim_generation`, `Ensure_root_exists`, `Mark_root_corrupted`,
  `Write_root_blob`, `Commit_root`; renamed from the monolith's `Set_pending_generation` etc. so a later theory can import both), `root_local`,
  `root_shared`, `root_event` (`Root_requested`, `Root_answered`), the rules `root_start_write_index_gen`, `root_set_pending_generation`,
  `root_ensure_safe_generation_exists`, `root_mark_repo_corrupted`, `root_write_index_blob`, `root_set_safe_generation`, the reader
  `get_repository_data`, `root_protocol_step`, `root_initial`, `root_rely`, `root_guarantee`, `interpretation root_protocol`.
- `Root_Protocol_Rely.thy`: `root_guarantee_after_rely` (any step satisfying the rely, reachable or not). `Root_Protocol_Steps.thy`: one `*_guarantee` lemma per
  rule and `root_step_guarantee`. `Root_Protocol_Guarantees.thy`: the three obligations, `root_guarantee_holds`, `rp_g1_unique_claims`,
  `rp_g2_write_creates_root`, `index_blobs_write_once`, `rp_g3_write_before_reference`, `rp_g4_atomic_commit`, `rp_g4_superseded_claim_fails`,
  `rp_g5_safe_generation`, `rp_g5_corruption_detector_never_fires`, `generation_monotonic`, `rp_g6_commit_built_on_safe`,
  `start_carries_request`, `internal_steps_carry_data`, `rp_g8_master_read`.

## Footprint
Local: the write in flight (one, SIP-G5) and ghosts written by RP only: `root_written_data` (data per generation, set when the root blob lands, before the
commit), `root_claimed_generations`, `root_index_blob_written_twice`. Shared, read and written: the blob store (rules touch root blobs only, but the clauses read
the data's blobs, so the store is the whole `repository_blob_store`) and the repository metadata register. Nothing else. Left out: the SIP side of the commit event
(state filter, re-basing), `index.latest` (A10), the Java check `latestKnownRepoGen >= newGen`, the resets of `generation`, RP-G7, every failure outcome.
Events: `Write_index_gen` labels the start, `Published` labels the commit, `Publish_failed` is never produced. The reader is a relation, not a step.

## Rely conjuncts and who discharges them (no proof here: M6)
| Conjunct | Contract id | Discharged by |
| --- | --- | --- |
| `rely_register_unchanged` (the environment does not change `generation` or `pending_generation`) | RP-R5, RP-R1 | SIP-G5, CS-G1 |
| `rely_roots_unwritten` (no root blob is created by others) | RP-R5 | SIP-G5; FN writes metadata blobs only |
| `rely_blobs_write_once` (a present blob never changes content; it may be removed) | RP-R2 | BC-G3, no-overwrite guarantees of SH, FN, DC |
| `rely_roots_stay` (roots at or above the safe generation are not removed) | RP-R4 | DC-G2 (the cleanup removes roots below the safe generation, after the commit) |
| `rely_safe_data_stays` (blobs reachable from the safe generation's data are not removed) | RP-R4, RP-G5 | DC-G2 (a removal skips the safe generation's blobs) |
| `rely_references_stay` (blobs the in-flight data references stay until the commit) | RP-R3 | FN-G2 (finalize), DC-G1 and DC-G2 (delete) |
RP-R3 at the request time is a guard on the start rule (`reachable_blobs ⊆ present_blobs`). RP-R1, RP-R2, RP-R7 as register facts are properties of the tasks (`set_*_task` in
`Cluster_State`) and `write_blob` (BC-G3), not extra conjuncts. RP-R6 and RP-R7 are unused (no listing, no ambiguity).

## Ported and new
Ported by copying and adapting: the rules from `Blob_Store_Repository_Write_Index_Gen`, the claim and `operation_generations` clauses from `Generation_Invariants`, the
protocol integrity clause (references present) from `Integrity_Write_Index_Gen`. New: the rely and its environment proof (the monolith had a global invariant), the
`safe_generation_intact` clause kept stable by `rely_safe_data_stays`, `roots_are_written_data` (every root blob holds data a write recorded, which gives RP-G6 and RP-G8),
the claim ghost for RP-G1. Not ported: the restore ghosts about finalized snapshots (`written_data_keeps_finalized`): they relate RP's data to FN's snapshots, so M4.3 states them over `root_written_data`.

## Modelling decisions
- Start guard `expected = generation`: SIP-G5 re-bases the caller on the previous commit, and a stale expected generation ends in a failure that is not modelled. With the register
  written only by RP this makes `expected = generation` hold until the commit, which is what makes RP-R4 follow and the corruption detector unreachable.
- The commit has only its success step: a task that does not take effect has no step, so RP-G4's rejection is stated (`rp_g4_superseded_claim_fails`) but not exercised.
- Closure stability (`reachable_blobs_same`, `reachable_stays`): references stay the same once present blobs never change, so intact and references-present are rely-stable.
- The theorems are not suspiciously easy except `rp_g5_corruption_detector_never_fires`, which is a direct reading of the clause `root_write_ok ... (Mark_root_corrupted _) = False`.

## Flagged contract text (for M4-C; ids untouched)
- **RP-G6** says the published data keeps every snapshot of the data it was built on. A delete removes snapshots, so that is false for it. RP can guarantee only `rp_g6_commit_built_on_safe`:
  the published data is the caller's data (`start_carries_request`, `internal_steps_carry_data`) and the safe generation at the commit is the expected one, with its recorded data
  (`root_written_data`). The "keeps snapshots" half belongs to the caller (FN adds one, DC removes the requested ones).
- **RP-G4** mentions re-basing in the same task: that is the SIP side, absent here.
- **RP-R3** is two obligations: before the write (a start guard here) and until the commit (`rely_references_stay`).

## For M4.3 (finalizer) and M5.1 (removal)
- Send `Root_requested (Write_index_gen data expected)` with `expected = generation`, and promise the data's references present (guard) and kept (`rely_references_stay`).
- The commit is the joint event `Root_answered (Published new)`; SIP's side needs `joint_event_step` with `root_set_safe_generation new`.
- The cleanup after the commit must remove no root at or above the safe generation and no blob reachable from the safe data: the `rely_roots_stay` and `rely_safe_data_stays` obligations.
- A delete's data is a request like the finalizer's; nothing in RP assumes snapshots are added.
- The name `write` is an Isabelle keyword (it broke an `obtain` label): do not use it as a fact name.

## Build
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:07 elapsed time, 0:01:04 cpu time, factor 0.96`. No `sorry`.
