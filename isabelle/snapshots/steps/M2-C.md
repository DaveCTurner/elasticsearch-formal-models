# M2-C: contract review of M2 (the first one)

Read [COMMON.md](COMMON.md) and then [CONTRACT-REVIEW.md](CONTRACT-REVIEW.md). Together they are your
briefing. This brief adds what is specific to M2. This is the first contract review, so you also **create**
`doc/contracts/status.md`.

M2 is closed and tagged `m2`. Step M3.1 is running at the same time and edits theories. You edit only
documents, so you do not conflict with it, and you must not build. Read the theories at the commit tagged `m2` (use
`git show m2:snapshots/isabelle/<theory>` if a theory has since changed, because M3.1 is changing the shard
generation blob and the snapshot names).

## What M2 built, against the contracts

Read `steps/M2-1-report.md` to `steps/M2-6-report.md`, `steps/M2-R-report.md`, `steps/H1-report.md`, `TRACEABILITY.md`
and the contracts. The model at `m2`, with `index.latest` removed afterwards (H1):

- **SH (shard snapshotter):** the data node's in-flight records and rules, per shard, with the own-shard clause
  and the sound shard generation blobs. The contract's guarantees SH-G1 to SH-G5 and rely conditions SH-R1 to SH-R5
  should be compared against `shard_snapshot_integrity`, `shard_record_own_shard`, the `Shard_Generation_*`
  invariants and the frame lemmas.
- **FN (finalizer):** the finalize record, the concurrent metadata writes, `add_snapshot`, `keeps_snapshots`,
  `written_data_keeps_finalized`, and the cleanup list fixed at the commit step.
- **RP (root protocol):** the writer side (claim, check, write, atomic commit), the ghost history, `no_lost_updates`,
  `generation_monotonic`. Not yet: the resolution of the root generation (RP-G7), the zombie rejection
  (no zombie exists), readers other than the master.
- **DC (delete and cleanup):** only **finalize's cleanup tail** exists (`cleanup_in_flight`, `delete_old_metadata_blob`,
  `Protection_*`). There is no snapshot delete yet.
- **RS (restore):** the restore records and rules, `restorable`, `created_snapshot_restorable` (with an empty
  `delete_started`), `restore_reads_succeed`.
- **BC, CS, SIP:** the blob container with a reliable store (no fault outcomes), cluster-state tasks without sessions
  or ambiguity, and a minimal in-progress state (one snapshot at a time).
- **Not built:** RR, MT, and the scheduling guarantees beyond the minimum.

## Hints for this review

- Many rely conditions are discharged *trivially* in M2, because there is one master, sequential snapshots and no
  faults (for example SIP-G3 holds because nothing else runs). Record those as **discharged by construction of the
  model**, a distinct note in the status table, and list them: they are exactly the rely conditions that M3 and
  M4 stop discharging for free.
- The M2.1 to M2.6 reports each say what a later milestone must extend. Collect those statements, and check each against
  the contracts: does the contract already say it?
- The M2.5 report notes that a zombie's root blob is written before step 3 rejects it, and the M2.4 report that
  `cleanup_blobs_removable` does not cover data blobs reused by a later snapshot. Check that the contracts (RP and DC)
  say so.
- DC-G7 (no retention window) and FN-G5 (the cleanup list) were exercised by M2.4. Say whether they hold as written.
- Compare the contract's list of internal steps for SH, FN and RP with the model's rules and the Java notes
  (`steps/M0-java-notes.md`). Report differences.
- The "Existing model" sections name theories from before the M2-R split (for example `Blob_Store_Repository.thy`
  was split into five). Bring them up to date.

## Acceptance

As in CONTRACT-REVIEW.md: `doc/contracts/status.md` exists with a row for every guarantee and rely condition of every
contract, the contract documents are updated, every edit is its own commit, and `steps/M2-C-report.md` is committed.
Update M2-C in `steps/README.md` to done with the work commit hash.
