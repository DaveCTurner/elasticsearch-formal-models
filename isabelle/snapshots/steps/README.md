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
| M3.1 | [M3-1.md](M3-1.md) | Snapshot names; the shard generation blob keyed by name (refinement, no delete yet) | done (fad7c95) |
| M2-C | [M2-C.md](M2-C.md) | Contract review of M2 (docs only; creates `doc/contracts/status.md`) | done (13947ab) |
| M3.2 | [M3-2.md](M3-2.md) | Contract framework: events, environment under rely, guarantee locale; the shared event | done (1f53015) |
| M3.3 | [M3-3.md](M3-3.md) | The framework fix (rely sees the local state) and the boundary events with their failure outcomes | done (2548247, 817caee) |
| M3.4 | [M3-4.md](M3-4.md) | The blob-free SIP machine alone with its exclusion invariants | done (d5209ea) |
| M3-R | [M3-R.md](M3-R.md) | Review and refactor M3 | done (b8d212b) |
| M3-C | [M3-C.md](M3-C.md) | Contract review of M3 | done (cd7cca6) |
| M4.1 | [M4-1.md](M4-1.md) | The shard snapshotter as a primary component (no decision gate) | done (79eb241, dfbd739) |
| M4.2 | [M4-2.md](M4-2.md) | Root protocol as a primary component with callers FN and DC | done (f5554c6, 4fecfc3, 25763bf, ccd8a48) |
| M4.3 | [M4-3.md](M4-3.md) | Finalizer as a primary component, index-metadata dedup, idempotent `add_snapshot` | done (5e988fd, 2dd969e, 8e01796, 9246dc7) |
| M4-R | [M4-R.md](M4-R.md) | Review and refactor M4 | done (bc98931, 709ce26, b3c09a0, 92c386f, 964aea6) |
| M4-C | [M4-C.md](M4-C.md) | Contract review of M4 | done (55ebe87) |
| M5.1 | [M5-1.md](M5-1.md) | The delete as a primary component, up to `Delete_done`; SIP no-op branch for a covered delete | done (2073a2c) |
| M5.2 | [M5-2.md](M5-2.md) | The removal tails (finalize tail and delete tail), protected set owned by DC | done (112ec77) |
| M5.3 | [M5-3.md](M5-3.md) | Restore with the in-use rule | done (65a7adb) |
| M5.4 | [M5-4.md](M5-4.md) | The `protects` footprints of the shard snapshotter, finalizer, root protocol and delete (D14) | done (11e9ae4) |
| M5.5 | [M5-5.md](M5-5.md) | The system: composite state, views, step relation, frame lemma, closure theorem with explicit rely obligations | done (3058350, 4c2ef73) |
| M5.6 | [M5-6.md](M5-6.md) | The rely discharge: every pair of components, the protected set, and the live-set invariant that closes the six remaining obligations. One goal, unchanged; unconditional `system_guarantee_holds` | done (5087ebd): every rely obligation is a theorem, the locale is removed, `system_guarantee_holds_unconditional`. D65 (a guard on `finalize_start`) needs confirmation. Reports: [M5-9-report.md](M5-9-report.md) |
| M5-AC | [M5-AC.md](M5-AC.md) | The SIP commit is atomic with the register's safe-generation update (D60, user-confirmed); drop the two-step window and its links and guards | done |
| M5-R | [M5-R.md](M5-R.md) | Review and refactor M5 | done (8dd0f98); the oversized theories that remain are accepted, D69 |
| M5-C | [M5-C.md](M5-C.md) | Contract review of M5 | done (21dce3e) |
| M6.1 | [M6-1.md](M6-1.md) | Use case: create a snapshot, from the contracts | done (see M6-1-report.md; the delete targets guard stays an assumption) |
| M6.2 | [M6-2.md](M6-2.md) | Use case: delete, `delete_is_all_or_nothing`, non-vacuous `delete_started` | done (`System_Delete_Safety`; see M6-2-report.md) |
| M6.3 | [M6-2.md](M6-2.md) | Use case: concurrent snapshots | done (`System_Concurrent_Safety`; see M6-2-report.md) |
| M6.4 | [M6-2.md](M6-2.md) | Use case: snapshot and delete concurrently, abort, dedup-versus-delete | done (`System_Scheduling_Safety`; abort not modelled, fault-plan.md; see M6-2-report.md) |
| M6.5 | [M6-2.md](M6-2.md) | Use case: restore alongside create and delete | done (`System_Restore_Safety`; see M6-2-report.md) |
| M6.6 | [M6-6.md](M6-6.md) | Headline theorems at the system layer; retire the monolith | done (`System_Headline`, `System_Generation_Safety`; the monolith deleted; see M6-6-report.md) |
| M6-R | M6-R.md | Review and refactor M6 | done (bfd2a11) |
| M6-C | M6-C.md | Contract review of M6 | done (f0771f9) |

| M7.1 | [M7-1.md](M7-1.md) | Fault step: an ambiguous blob write with deferred cleanup, the root-generation resolution (JAVA-6, RP-G7), fault pass | done (4ddb8bc; 19 runs, D79 to D101, JAVA-13, JAVA-14) |
| M7.2 | [M7-2.md](M7-2.md) | Fault step: a partial bulk delete, fault pass | done (434623d; D102) |
| M7.3 | [M7-3.md](M7-3.md) | Fault step: a partial new blob under its final name, fault pass | done (52affd7; D103) |
| M7.4 | [M7-4.md](M7-4.md) | Fault step: zombie masters and sessions | done (tenure, CS-G2, A16, D104; late landing of a reported-failed root write, A17, D105; second instances of Root, Finalize, Delete move to M7.5 and M11) |
| M7.4 | [M7-4.md](M7-4.md) | Fault step: the register with master sessions and a zombie master whose blob writes land late, fault pass | todo |
| M7.5 | [M7-5.md](M7-5.md) | Fault step: a cluster-state task that fails ambiguously and ends the session; a retried create gets a fresh snapshot id (JAVA-8), fault pass | done (no new rule: an ambiguous task is the step plus `master_deposed`, a retried create is a second create, A3 is the JAVA-8 fix; D106; hash in git log) |
| M7-R | M7-R.md | Review and refactor M7 | done 65b0f0a |
| M7-C | M7-C.md | Contract review of M7 | done d747b62 |

| M8.1 | [M8-1.md](M8-1.md) | The remote read-only reader (RR), `remote_observed_snapshot_restorable`, RP-G8 and DC-G7 | done (hashes in git log, `M8.1:`; A18, JAVA-15, Q7) |
| M8-R | M8-R.md | Review and refactor M8 | done 6d3fb2c |
| M8-C | M8-C.md | Contract review of M8 | done 2ac632b |

| M9.1 | [M9-1.md](M9-1.md) | Shard failure: the failed and missing statuses, the data node's failure event, PARTIAL snapshots, JAVA-1, Q2, Q3, `failed_shard_not_claimed` | done (baca462; the `Shard_missing` rule moves to M9.2) |
| M9.2 | [M9-2.md](M9-2.md) | Node failure, disconnects, reassignment, late or duplicate reports from a replaced node (SIP-G6, JAVA-2) | done (hash in git log, `M9.2:`; `mark_shard_missing`, `abandon_shard_snapshot`, D114 to D117, A19; the zombie's late writes are an assumption, not a step) |
| M9.3 | [M9-3.md](M9-3.md) | The abort of an in-progress snapshot by a delete (SIP-G8), `scheduling_exclusion` re-run, PAUSED shard and resume on a second node (JAVA-2 as written) | done (abort built; pause and resume covered by the existing abandon and publish steps, D122; e7b5481) |
| M9.4 | (never briefed) | `zombie_write` step: prove A19 mechanically (88 `system_step.cases` proofs gain a case) | not built: A19 stays an assumption (D123, D140) |
| M9-R | M9-R.md | Review and refactor M9 | done 8d330dc |
| M9-C | M9-C.md | Contract review of M9 | done e9cf367 |
| M10.1 | [M10-1.md](M10-1.md) | Clone a snapshot (SIP-G7 clones, the shard clone in the shard snapshotter; D124, D125) | done (2311f4d) |
| M10-R | (orchestrator prompt) | Review and refactor M10 | done f5490cf |
| M10-C | (orchestrator prompt) | Contract review of M10 | done c8120d5 |
| M11.1 | [M11-1.md](M11-1.md) | New-master takeover with entries in the cluster state, replaces A16, JAVA-11 obligation | takeover at a rest point of the old master done (A16 restated as `takeover_at_rest`, D127); see `M11-1-report.md` |
| M11.2 | [M11-2.md](M11-2.md) | The takeover with an operation in flight (resets slot, finalize, delete, root; zombie in-flight writes) | done (rule `master_takeover`, A21, JAVA-16 candidate, D128 to D133; commit 1c2d9e6) |
| M11-R | (orchestrator prompt) | Review and refactor M11 | done ebd2519 |
| M11-C | (orchestrator prompt) | Contract review of M11 | done 3629e43 |
| M12.1 | [M12-1.md](M12-1.md) | Close the takeover abstractions and OPEN-1 (idempotent finalize, no partial metadata, clone records, unissued writes) | done (5782b07): OPEN-1, OPEN-4 and OPEN-5 proved; OPEN-6 and OPEN-7 closed by assumption A22, clone-dropping and zombie slots not built as steps (steps/M12-1-report.md, D140) |
| M12.2 | [M12-2.md](M12-2.md) | The store-weakening sweep (A9, A10, BC-G2, SH-R4, FN-R5, RS-R4, RR-R5) | done: store weakening (A9 window and A23, listing and A8 released, evidence per row, the remote reader restore): see M12-2-report.md |
| M12-R | (orchestrator prompt) | Review and refactor M12 | done 09b0ccf |
| M12-C | (orchestrator prompt) | Contract review of M12 | done 0df1bfa |
| M13-R | (orchestrator prompt) | Review and refactor M13 | done f0b3ae4, see `M13-R-report.md` |
| M13-C | (orchestrator prompt) | Contract review of M13 | done, see `M13-C-report.md` |
| M16.1 | [M16-1.md](M16-1.md) | The full-cluster restart (JAVA-7, CS-G5, MT-G6); M15 skipped (D145) | done, see [M16-1-report.md](M16-1-report.md) |
| M16-R | (orchestrator prompt) | Review and refactor M16 | done 92d61ab, see `M16-R-report.md` |
| M16-C | (orchestrator prompt) | Contract review of M16 | done 4a3d31e, see `M16-C-report.md` |
| M17.1 | [M17-1.md](M17-1.md) | The repository object's local view of the repository data (JAVA-12, JAVA-6, A11, A13, A18) | done, see [M17-1-report.md](M17-1-report.md) |
| M17-R | (orchestrator prompt) | Review and refactor M17 | done c9a1e56, see `M17-R-report.md` |
| M17-C | (orchestrator prompt) | Contract review of M17 | done 80e9398, see `M17-C-report.md` |
| M18.1 | [M18-1.md](M18-1.md) | A restore never fails for a missing object, JAVA-9, `restore_starts_safe` replaced by the marker task's check (A26, A13) | done, see `M18-1-report.md` |
| M18-R | (orchestrator prompt) | Review and refactor M18 | done 5b0120e, see `M18-R-report.md` |
| M18-C | (orchestrator prompt) | Contract review of M18 | done 279e688, see `M18-C-report.md` |
| M14-R | (orchestrator prompt) | Review and refactor M14 | done a5bfc69, see `M14-R-report.md` |
| M14-C | (orchestrator prompt) | Contract review of M14 | done, see `M14-C-report.md` |
| M15 | - | Two-cluster misuse (A4), overlapping namespaces (A7) | skipped (D145) |
| M16.1 | [M16-1.md](M16-1.md) | The full-cluster restart (JAVA-7, CS-G5, MT-G6; OPEN-13 re-registration stays open) | done, see line above |
| M14.1 | [M14-1.md](M14-1.md) | Repository format versions, rolling upgrade and store types (A15, A9/A23, OPEN-9 to OPEN-11) | done: data level (`Repository_Format`, `Blob_Container_Store_Types`), see [M14-1-report.md](M14-1-report.md) |
| M13.1 | [M13-1.md](M13-1.md) | Several repositories and projects: the product of systems, isolation (A7) | done: `Repositories_Service`, `Repositories_Headline`, D144; see `M13-1-report.md` |
| F | (coordinator prompt) | Final wrap-up: clean build, oracle check, reader's guide `SUMMARY.md`, consistency sweep, `doc/open-decisions.md` | done, see [F-report.md](F-report.md) |

Status values: todo, running, done (with commit hash), blocked (see `<id>-notes.md`).

Every milestone ends with a review-and-refactor step, `M<n>-R`, run by a fresh agent just before the
milestone is closed. The standing brief is [REVIEW.md](REVIEW.md) and each milestone has a short
`M<n>-R.md` with hints specific to it. The orchestrator tags the milestone (`m<n>`) after reading the
review report.

M1's theorems are proved: `repository_never_corrupted`, `index_blobs_write_once`, `created_snapshot_restorable` and `restore_reads_succeed` (see [M1-4-report.md](M1-4-report.md)). M1 is closed and tagged `m1` (after its review step M1-R, see [M1-R-report.md](M1-R-report.md)).

M2 is closed and tagged `m2` (after its review step M2-R, see [M2-R-report.md](M2-R-report.md)). Between M2 and M3 two things happen: step H1 above, and a re-plan of M3 onward on the subsystem contracts in [../doc/contracts/](../doc/contracts/README.md).

Every milestone ends with `M<n>-R` (code review) then `M<n>-C` (contract review, [CONTRACT-REVIEW.md](CONTRACT-REVIEW.md)). The plan from M3 onward (phase S: M3 to M5, phase U: M6, phase F: M7 onward) is DESIGN.md section 18. Briefs are written one step at a time, after reading the previous report.

## Numbering

Two levels: milestone `M<n>`, step `M<n>.<k>`. Closed steps' briefs and reports keep the numbers they were written
with. The plan was renumbered once, after M2 and M3.1 had started. Earlier names map to the current ones as follows:

| Earlier name | Now |
| --- | --- |
| M3 (delete), in documents written before the S-U-F plan | M5 (M5.1) |
| M4 (scheduling and concurrency), before the S-U-F plan | M3.4 and M6 |
| M3a (foundations and scheduling) | M3 |
| M3b (the data path), steps M3.5 to M3.7 | M4, steps M4.1 to M4.3 |
| M3c (removal and reading), steps M3.8 and M3.9 | M5, steps M5.1 and M5.3 |
| M4 (use cases), steps M4.1 to M4.6 | M6, steps M6.1 to M6.6 |
| M5 (faults) and later, M5 to M14 | M7 to M16 (shifted by two) |

`steps/M2-C.md`, the M2 reports and the M3-1 brief use the earlier names (M3.1 is unchanged).

M3 is closed and tagged `m3` (after M3-R and M3-C, see [M3-R-report.md](M3-R-report.md) and [M3-C-report.md](M3-C-report.md)).

M4 is closed and tagged `m4` (after M4-R and M4-C, see [M4-R-report.md](M4-R-report.md) and [M4-C-report.md](M4-C-report.md)).

M8.1 is done (the remote reader as a world beside the system; see [M8-1-report.md](M8-1-report.md)); hash in the git log (`M8.1:`).

M10.2 is done (the repository cleanup operation as `repository_cleanup_list`, D126; see [M10-2-report.md](M10-2-report.md)); hash in the git log (`M10.2:`).

M17.1 is done (the repository object's view as a world beside the system, A25; see [M17-1-report.md](M17-1-report.md)); hash in the git log (`M17.1:`).
