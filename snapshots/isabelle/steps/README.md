# Step briefs

Each step of the milestones in [../README.md](../README.md) section 6 is done by one agent with a
fresh context, so that proofs and Java reading do not crowd each other out. An agent's briefing is
[COMMON.md](COMMON.md) plus its own brief. When it finishes it writes `<id>-report.md` and commits.
The next brief is written after reading the previous report, because later steps depend on the
names and invariants earlier ones chose.

| Step | Brief | What | Status |
| --- | --- | --- | --- |
| M0 | [M0.md](M0.md) | Setup: pinned commit, `ROOT`, first Java reading | done (cfd7ef4) |
| M1.1 | [M1-1.md](M1-1.md) | Identifiers, transition system, blob container, `intact` | todo |
| M1.2 | [M1-2.md](M1-2.md) | Root protocol alone, `repository_never_corrupted` for an empty repository | done (4a0acd6) |
| M1.3 | [M1-3.md](M1-3.md) | Shard snapshot and finalize as in-flight records | done (e0fb811) |
| M1.4 | [M1-4.md](M1-4.md) | Restore, `restorable`, the three M1 theorems | done (582e5ab) |
| M1-R | [M1-R.md](M1-R.md) | Review and refactor M1 (fresh agent, before M1 is closed) | done (65a3db6) |
| M2.1 | [M2-1.md](M2-1.md) | A second snapshot of the same shard: the shard generation chain | done (0cf599c) |
| M2.2 | [M2-2.md](M2-2.md) | Deduplication of data blobs against the previous shard generation | done (feff180) |
| M2.3 | [M2-3.md](M2-3.md) | Several indices and shards in one snapshot | done (3e81a93) |
| M2.4 | [M2-4.md](M2-4.md) | Finalize's cleanup (obsolete shard generations, previous root); restores never read what it removes | done (c669a79) |
| M2.5 | [M2-5.md](M2-5.md) | `no_lost_updates`, `generation_monotonic` | done (72fb2f6) |
| M2.6 | [M2-6.md](M2-6.md) | Sound shard generation invariant, snapshot immutability, internal consistency of `repository_data` | done (862cd10) |
| M2-R | M2-R.md | Review and refactor M2 | done (b2157d7) |
| H1 | [H1.md](H1.md) | Exclude `index.latest` from the model (assumption A10), between M2 and M3 | done (672e889) |
| M3.1 | [M3-1.md](M3-1.md) | Snapshot names; the shard generation blob keyed by name (refinement, no delete yet) | todo |
| M2-C | [M2-C.md](M2-C.md) | Contract review of M2 (docs only; creates `doc/contracts/status.md`) | done (13947ab) |
| M3.2 | M3-2.md | Delete rules: rewrite shard blobs, publish, report, remove | todo |
| M3.3 | M3-3.md | Protection proofs DC-G1, DC-G2, DC-G4, DC-G6 | todo |
| M3.4 | M3-4.md | `delete_is_all_or_nothing`, `delete_started`, in-use rule | todo |
| M3-X | M3-X.md | Contract-extraction experiment on the shard snapshotter (decision point) | todo |
| M3-R | M3-R.md | Review and refactor M3 | todo |
| M3-C | M3-C.md | Contract review of M3 | todo |
| M4.1 | M4-1.md | The blob-free SIP machine alone, with its exclusion invariants | todo |
| M4.2 | M4-2.md | Integrate SIP: the model's cluster-state part becomes the SIP machine | todo |
| M4.3 | M4-3.md | Concurrent snapshots: queueing per shard, generation hand-over | todo |
| M4.4 | M4-4.md | A snapshot and a delete concurrently, with abort | todo |
| M4.5 | M4-5.md | Discharge SH-R1, DC-R1, FN-R4, RS-R2 from the SIP invariants | todo |
| M4.6 | M4-6.md | `scheduling_exclusion` and the dedup-versus-delete invariant | todo |
| M4-R | M4-R.md | Review and refactor M4 | todo |
| M4-C | M4-C.md | Contract review of M4 | todo |

Status values: todo, running, done (with commit hash), blocked (see `<id>-notes.md`).

Every milestone ends with a review-and-refactor step, `M<n>-R`, run by a fresh agent just before the
milestone is closed. The standing brief is [REVIEW.md](REVIEW.md) and each milestone has a short
`M<n>-R.md` with hints specific to it. The orchestrator tags the milestone (`m<n>`) after reading the
review report.

M1's theorems are proved: `repository_never_corrupted`, `index_blobs_write_once`, `created_snapshot_restorable` and `restore_reads_succeed` (see [M1-4-report.md](M1-4-report.md)). M1 is closed and tagged `m1` (after its review step M1-R, see [M1-R-report.md](M1-R-report.md)).

M2 is closed and tagged `m2` (after its review step M2-R, see [M2-R-report.md](M2-R-report.md)). Between M2 and M3 two things happen: step H1 above, and a re-plan of M3 onward on the subsystem contracts in [../doc/contracts/](../doc/contracts/README.md).

Every milestone ends with `M<n>-R` (code review) then `M<n>-C` (contract review, [CONTRACT-REVIEW.md](CONTRACT-REVIEW.md)). The plan from M3 onward is DESIGN.md section 18. Briefs are written one step at a time, after reading the previous report.
