# Snapshots in progress (SIP)

Status: partly modelled: the blob-free machine `Snapshots_In_Progress*.thy` proves SIP-G1 to G5, G7 and G10 on its own; SIP-G6, G8,
abort and the link to the monolith are not built (M3 review). The scheduling layer: **no blobs appear in this document.**
Per-row status: [status.md](status.md).

## Java

`snapshots/SnapshotsService` (the master side), `SnapshotsServiceUtils`, `cluster/SnapshotsInProgress`,
`SnapshotDeletionsInProgress`, `RepositoryCleanupInProgress`, `InFlightShardSnapshotStates`, the rules in
`snapshots/package-info.java`. The data-node reaction is `SnapshotShardsService`.

## Owns

Per repository, the entries of the in-progress collections:

- a snapshot entry: state (`INIT`, `STARTED`, `SUCCESS`, `FAILED`, `ABORTED`), and per shard a status
  (`INIT`, `SUCCESS`, `FAILED`, `ABORTED`, `MISSING`, `WAITING`, `QUEUED`, `PAUSED_FOR_NODE_REMOVAL`) carrying
  the node and the shard generation;
- a deletion entry: state (`WAITING`, `STARTED`; the Java has no `META_DATA` state) and the snapshots it covers;
- a repository cleanup entry;
- the `repositoryStateId` each operation expects.

## Events in

- `create_snapshot(snapshot id, indices)`, `delete_snapshots(snapshots)`, `cleanup_repository`,
  `restore_start(snapshot)` / `restore_finish` (RS).
- **`shard_snapshot_result(snapshot, shard, node, generation | failure)`** from a data node, as a transport
  request that becomes a master-service task.
- `finalize_done(snapshot)`, `delete_done`, `cleanup_done` from the subsystems that run them.
- Node events: a node leaves, a node is marked for removal, a primary relocates or starts.
- `new_master_elected` (see MT).

## Events out

- **`INIT` marker(snapshot, shard, generation)**: published to the data node that holds the primary.
  Subsystem SH reacts to it.
- **`finalize_start(snapshot, expected generation)`**: when every shard of a snapshot is complete.
- **`delete_start(snapshots)`**, **`cleanup_start`**.
- Abort of a snapshot (`ABORTED` shard markers).

**Alphabet** (`Boundary_Events.thy`). Out: `shard_marker` (`Init_marker snapshot index shard generation`,
`Abort_marker snapshot index shard`), `finalize_request` (`Finalize_start snapshot expected_generation`),
`delete_request` (`Delete_start snapshots expected_generation`). In: `shard_snapshot_result`
(`Shard_snapshot_result snapshot index shard outcome`, with `outcome` = `Shard_snapshot_success generation` |
`Shard_snapshot_failure`), `finalize_response` (`Finalize_done snapshot generation` | `Finalize_failed snapshot`),
`delete_response` (`Delete_done` | `Delete_failed`), `restore_marker` (`Restore_in_use snapshot` | `Restore_finish
snapshot`, set and cleared by RS), and `task_result` (`Task_applied` | `Task_failed` | `Task_ambiguous`) for its own
cluster-state tasks. The failure constructors are in the types and are not taken in the happy path. The model's
`INIT` marker carries the index as well as the shard (the text above omits it), and no event carries a node
identifier yet (added when the data node is a separate actor).

## Guarantees (all blob-free)

- **SIP-G1 (one active shard snapshot per shard).** For each shard, at most one shard snapshot has an
  `INIT` marker. Later snapshots of that shard are `QUEUED` in start order.
- **SIP-G2 (generation hand-over).** The generation in a shard's `INIT` marker is the generation of the
  previous completed shard snapshot of that shard (`_new` if none), handed through cluster state. The next
  snapshot of the shard starts from the predecessor's *reported* generation.
- **SIP-G3 (delete excludes work).** A delete becomes `STARTED` only when no entry of the repository is writing to it (no
  completed entry, which is finalizing, and no entry with an active shard) and no delete is already `STARTED`. While a delete
  is `STARTED` (executing) no shard snapshot is active and no finalization runs, and a snapshot that arrives then has
  every shard `QUEUED` until the delete ends. **A `WAITING` delete does not queue anything**: a snapshot that arrives
  while a delete is only waiting starts its shards at once, and the delete keeps waiting until that snapshot is done
  (`SSU.shards`, `readyToExecute = hasExecutingDeletion == false`). A delete request never fails because another delete
  runs: it is merged into the `WAITING` entry, or is made `WAITING` behind a `STARTED` one, or does nothing when a `STARTED`
  delete already covers all its targets. A delete that applies to an in-progress snapshot aborts it in the same task that
  adds the delete (not modelled).
- **SIP-G4 (repository cleanup excludes everything).** The **repository cleanup operation** (`cleanup`, guarded by
  `RepositoryCleanupInProgress`) is *rejected*, not queued, unless there is no snapshot entry at all and no delete entry at
  all in the repository (`TransportCleanupRepositoryAction.cleanupRepo` checks `hasDeletionsInProgress` and
  `snapshots.isEmpty()`, not the write slot). While it runs, a snapshot creation and a delete request fail
  (`ensureNoCleanupInProgress`). This is about that operation only, not about the finalize cleanup tail (SIP-G10).
- **SIP-G10 (no waiting for a finalize tail).** Nothing waits for a finalize cleanup tail. `finalize_done` is reported
  before the tail runs, and the tail overlaps later snapshots, deletes and restores. SIP has no state for it. The
  tail's safety is DC-G2 and DC-G3, not scheduling. (Added after the M2 contract review.)
- **SIP-G5 (one root writer).** At most one operation writes a root generation at a time (the repository-data write slot,
  `repositoriesRunningRepositoryDataWriteTasks`: a finalization or an executing delete). The write in the slot expects the
  safe generation, and the `repositoryStateId` of every snapshot and delete entry is re-based to the new safe generation when
  a generation is committed. The re-basing is done by `BlobStoreRepository` (`updateRepositoryGenerationsIfNecessary`, in
  the commit task of `writeIndexGen`) writing into SIP's entries; the model gives it to SIP's commit steps. The Java reads
  the expected generation of a write from the repository data in hand, not from the entry's `repositoryStateId`, which only
  an assertion reads: both are the safe generation.
- **SIP-G6 (stale result rejected).** A `shard_snapshot_result` is accepted only for the node that holds the
  shard's current `INIT` marker and only while the shard status is not complete. A late or duplicate result
  from a failed, aborted or replaced node is ignored and does not change the recorded generation (JAVA-2).
- **SIP-G7 (in-use).** A snapshot that has a restore in progress, or backs a mounted searchable snapshot, is
  not deleted.
- **SIP-G8 (terminal states).** `FAILED`, `ABORTED` and `MISSING` shard statuses are final. A node leaving
  fails its shard snapshots (`FAILED`, "node left the cluster during snapshot"). A pause for node removal
  followed by an abort resolves to `FAILED`.
- **SIP-G9 (names unique).** A snapshot id and a snapshot name are not reused while an entry for them exists. In the model
  this does not hold in the SIP machine alone (its entries are distinct by snapshot id, `distinct_snapshots`): the
  name checks need the repository data, so they are in the monolith (`start_snapshot`, `repository_data_consistent`).

## Rely conditions

- **SIP-R1 (completion events are truthful).** A `shard_snapshot_result` of success means the guarantee SH-G1
  holds for it. Discharged by: SH-G1.
- **SIP-R2 (finalize and delete report honestly).** `finalize_done` means FN-G1; `delete_done` means the new
  root is committed. Discharged by: FN-G1, DC-G1.
- **SIP-R3 (register).** Tasks are atomic and a superseded master's tasks fail. Discharged by: CS-G1, CS-G2.

## Independence

Different repositories commute. Within a repository the exclusion rules above are the whole story:
everything else (the blob effects) is invisible here. This is why the other subsystems can discharge their
rely conditions from this document alone.

## Faults and zombies

A zombie master's tasks fail (CS-G2). A disconnected data node still holds its marker until the master
decides otherwise, and its late result is rejected (SIP-G6). An ambiguous task ends the session, and the new
master re-drives the entries (MT).

## Existing model

`Cluster_State.thy` (a shard status `Shard_init | Shard_success`, one entry per (index, shard) of one snapshot at a time:
`create_snapshot_task`, `report_shard_success_task`, `complete_snapshot_task`), `Snapshots_Service.thy` (`start_snapshot`,
`start_finalize_snapshot`) and `Snapshot_Shards_Service.thy` (`start_snapshot_shard`, `report_shard_generation`), with
the clause `in_progress_integrity` (at most one snapshot in progress). SIP-G1, SIP-G2, SIP-G5 and SIP-G9 (ids) are
stated by construction. Queueing, deletions, abort, node events, the stale-result rule, snapshot names and
`RestoreInProgress` are not modelled; the rely conditions of the other contracts that cite SIP-G3, SIP-G4, SIP-G6 and
SIP-G7 are discharged by construction (status.md, last section).

## Open questions

- The `META_DATA` deletion state and what exactly runs under it.
- How `repositoryStateId` re-basing interacts with a queued delete (RP-G4).
- Decided after the M2 review: SIP-G4 is about the repository cleanup operation only, and the finalize tail is outside
  SIP (SIP-G10).
- `PAUSED_FOR_NODE_REMOVAL` resume: on which node, and with which generation.
- The finalize cleanup tail is a record outside `in_flight`, so the next snapshot starts while it runs. SIP has no state for
  it; the Java has none either (the cleanup is a snapshot-pool task after the response). Whether SIP-G4 must wait for
  pending tails is the question above, and the model already runs a snapshot over a pending tail.
- **Decided (M2 review, cut point accepted): `report_shard_generation` is the one event SIP and SH share.** It is a task that
  changes one shard's status and, in the same step, removes the data node's record. It is SIP's `shard_snapshot_result`
  and SH's completion message, one event seen from both sides, and the model keeps it as one step. Both contracts say so.
  The earlier note, kept for the record: the event The contract treats the report as a master event only: the record removal belongs to SH. Harmless, one
  step, but the interface is wider than this document says (cut-point note in M2-C-report).
