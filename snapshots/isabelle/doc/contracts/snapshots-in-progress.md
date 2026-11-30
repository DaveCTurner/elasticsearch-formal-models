# Snapshots in progress (SIP)

Status: partly modelled: the blob-free machine `Snapshots_In_Progress*.thy` proves SIP-G1 to G5, G7 and G10 on its own and is a component of the system since M5.5; G4 now has the repository cleanup operation behind it and G7 covers clones (M10); G6 and G8 are
stated or partly modelled after M9 (the failed and missing statuses, the node's departure and the abort are built; the contract's ABORTED and PAUSED statuses have no constructor, D120, D122), and the machine's link to the monolith is gone (M5-C; M6.6). The scheduling layer: **no blobs appear in this document.**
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

- **`INIT` shard snapshot status (snapshot, shard, generation)**: published to the data node that holds the primary.
  Subsystem SH reacts to it.
- **`finalize_start(snapshot, expected generation, shard results)`**: when every shard of a snapshot is complete. The event carries the
  shard results, which are the generations of the entry's `Shard_success` statuses at that step (D53, D54; the Java reads the current entry,
  `SnapshotsService.java:2383`, `buildGenerations`). They are not read from anywhere else.
- **`delete_start(snapshots)`**, **`cleanup_start`**.
- Abort of a snapshot (`ABORTED` shard snapshot statuses).

**Alphabet** (`Boundary_Events.thy`). Out: `data_node_status` (`Init_shard_snapshot_status snapshot index shard generation`,
`Abort_shard_snapshot_status snapshot index shard`), `finalize_request` (`Finalize_start snapshot expected_generation shard_results`),
`delete_request` (`Delete_start snapshots expected_generation`). In: `shard_snapshot_result`
(`Shard_snapshot_result snapshot index shard outcome`, with `outcome` = `Shard_snapshot_success generation` |
`Shard_snapshot_failure`), `finalize_response` (`Finalize_done snapshot generation` | `Finalize_failed snapshot`),
`delete_response` (`Delete_done` | `Delete_failed`; the machine's own events are `Receive_delete_published` (the commit: the new safe generation and the new shard generations, which the Java has in the
`RepositoryData` of the response, joint with RP's commit) and `Receive_delete_done` (the response, after which the delete entry is removed)), `restore_marker` (`Restore_in_use snapshot` | `Restore_finish
snapshot`, set and cleared by RS), and `task_result` (`Task_applied` | `Task_failed` | `Task_ambiguous`) for its own
cluster-state tasks. The failure constructors are in the types and are not taken in the happy path. The model's
`INIT` shard snapshot status carries the index as well as the shard (the text above omits it), and no event carries a node
identifier yet (added when the data node is a separate actor).

## Guarantees (all blob-free)

- **SIP-G1 (one active shard snapshot per shard).** For each shard, at most one shard snapshot has an
  `INIT` shard snapshot status. Later snapshots of that shard are `QUEUED` in start order.
- **SIP-G2 (generation hand-over).** The generation in a shard's `INIT` shard snapshot status is the generation of the
  previous completed shard snapshot of that shard (`_new` if none), handed through cluster state. The next
  snapshot of the shard starts from the predecessor's *reported* generation.
- **SIP-G3 (delete excludes work).** A delete becomes `STARTED` only when no entry of the repository is writing to it (no
  completed entry, which is finalizing, and no entry with an active shard) and no delete is already `STARTED`. While a delete
  is `STARTED` (executing) no shard snapshot is active and no finalization runs, and a snapshot that arrives then has
  every shard `QUEUED` until the delete ends (the invariant `executing_queued`, D31). **A delete is started only when there is no entry at all** (the Java's guard is 'no entry
  writing', which the queueing clauses strengthen: an entry that is not writing has a queued shard behind a writing one, `delete_start_no_entries`). **A `WAITING` delete does not queue anything**: a snapshot that arrives
  while a delete is only waiting starts its shards at once, and the delete keeps waiting until that snapshot is done
  (`SSU.shards`, `readyToExecute = hasExecutingDeletion == false`). A delete request never fails because another delete
  runs: it is merged into the `WAITING` entry, or is made `WAITING` behind a `STARTED` one, or does nothing when a `STARTED`
  delete already covers all its targets. A delete that applies to an in-progress snapshot aborts it in the same task that
  adds the delete (modelled in M9.3: the three delete-request rules apply `abort_entries`, D119; the entry flag `aborted`, active shards stay `Shard_init`, queued shards become `Shard_missing`, D120).
- **SIP-G4 (repository cleanup excludes everything).** The **repository cleanup operation** (`cleanup`, guarded by
  `RepositoryCleanupInProgress`) is *rejected*, not queued, unless there is no snapshot entry at all and no delete entry at
  all in the repository (`TransportCleanupRepositoryAction.cleanupRepo` checks `hasDeletionsInProgress` and
  `snapshots.isEmpty()`, not the write slot). While it runs, a snapshot creation and a delete request fail
  (`ensureNoCleanupInProgress`). This is about that operation only, not about the finalize cleanup tail (SIP-G10).
- **SIP-G10 (no waiting for a finalize tail).** Nothing waits for a finalize cleanup tail. `finalize_done` is reported
  before the tail runs, and the tail overlaps later snapshots, deletes and restores. SIP has no state for it. The
  tail's safety is DC-G2 and DC-G3, not scheduling. (Added after the M2 contract review.)
- **SIP-G5 (one root writer).** At most one operation writes a root generation at a time (the repository-data write slot,
  `repositoriesRunningRepositoryDataWriteTasks`: a finalization or an executing delete). The commit of a finalize (`Receive_finalize_response`: remove the entry, re-base, set the safe generation, start ready deletes) and of a delete
  (`Receive_delete_published`: re-base entries and deletes, set the repository's shard generations and the safe generation, keep the delete entry) are one step each, joint with
  the register's commit (D68). The write in the slot expects the
  safe generation, and the `repositoryStateId` of every snapshot and delete entry is re-based to the new safe generation when
  a generation is committed. The re-basing is done by `BlobStoreRepository` (`updateRepositoryGenerationsIfNecessary`, in
  the commit task of `writeIndexGen`) writing into SIP's entries; the model gives it to SIP's commit steps. The Java reads
  the expected generation of a write from the repository data in hand, not from the entry's `repositoryStateId`, which only
  an assertion reads: both are the safe generation.
- **SIP-G6 (stale result rejected).** A `shard_snapshot_result` is accepted only for the node that holds the
  shard's current `INIT` shard snapshot status and only while the shard status is not complete. A late or duplicate result
  from a failed, aborted or replaced node is ignored and does not change the recorded generation (JAVA-2).
  **M9-C: the sentence above is not what the Java does**: the Java compares no node. **As modelled (M9.2, D114):** the Java does not compare the node: `applyShardSnapshotUpdate` drops an update whose status is already
  completed, and the update names its snapshot, so a late report never reaches another snapshot's status. In the model a terminal
  status never becomes active again within an entry, so that check is the whole of SIP-G6: a report for a failed or missing shard
  has no `sip_step`: `sip_rely_input` requires `Shard_init`, so a late report is a violated premise (M9-C: the model never generates one; it does not show the report dropped). The node field is not on the status; the pause of a shard for node removal and
  its resume on a second node are `abandon_shard_snapshot` then the status published again with the same generation (D122); the node
  would matter only for a report the paused node never sends. `mark_shard_missing` is the rule
  that turns a queued shard of a deleted index into `Shard_missing`.
- **SIP-G7 (in-use).** A snapshot that has a restore in progress, is being cloned, or is protected as the source of a mounted
  searchable snapshot is not deleted (`SDSB.checkConcurrentClonesAndRestores`), and a restore of a snapshot that a delete entry
  (`WAITING` or `STARTED`) covers is refused (`RestoreService.ensureSnapshotNotDeleted`). Both checks are master-service tasks
  on the same cluster state, so at most one of the two succeeds. A snapshot that is only in progress is not checked by the
  delete. The model has both sides: restores and delete entries stay disjoint, and a clone is an entry with
  `clone_source` (M10.1, D125): `create_snapshot` refuses a source that a delete entry holds and `delete_request_allowed`
  refuses a target that is the source of an entry (`sip_g7_clone_of_deleted_refused`, `sip_g7_delete_of_clone_source_refused`). The Java checks only completed
  targets; a target in progress is aborted, and a clone entry that is a target is aborted like any other.
- **SIP-G8 (terminal states).** `FAILED`, `ABORTED` and `MISSING` shard statuses are final. A node leaving
  fails its shard snapshots (`FAILED`, "node left the cluster during snapshot"). A pause for node removal
  followed by an abort resolves to `FAILED`.
  **As modelled (M9-C):** FAILED and MISSING are final (`entry_started`, `sip_step_entries_started`). ABORTED is the entry flag, the active shard stays `Shard_init` until its report (D120), and PAUSED is `abandon_shard_snapshot` plus republication (D122), so 'ABORTED is final' and 'PAUSED then abort resolves to FAILED' are not statements of the model. A node's departure fails one shard per step (D116).
- **SIP-G9 (names unique).** A snapshot id and a snapshot name are not reused while an entry for them exists. In the model
  this does not hold in the SIP machine alone (its entries are distinct by snapshot id, `distinct_snapshots`): the
  name checks need the repository data, so they are in the monolith (`start_snapshot`, `repository_data_consistent`).

## Rely conditions

- **SIP-R1 (completion events are truthful).** A `shard_snapshot_result` of success means the guarantee SH-G1
  holds for it. Discharged by: SH-G1.
- **SIP-R2 (finalize and delete report honestly).** `finalize_done` means FN-G1; `delete_done` means the new
  root is committed. Discharged by: FN-G1, DC-G1.
- **SIP-R3 (register).** Tasks are atomic and a superseded master's tasks fail. Discharged by: CS-G1, CS-G2. M7.5: an applied task reported failed is the task's step followed by `master_deposed` (CS-G3, D106); a client's retried create is a second `Create_snapshot` with a fresh id (`system_created`) and the name guards (the entries, `create_name_ok`).

## Assumptions and Java issues this contract depends on (M5-C)

A2 (SIP-R3: tasks are linearizable), A3 with **JAVA-8** (SIP-G9: ids are fresh, `system_created`, a guard of the create rule), **JAVA-6** (SIP-G5: one root writer, the root generation resolved before a write),
**A11 with JAVA-10 and JAVA-12** (a create resolves its index ids against the safe data current when its task runs: the system's `create_indices_ok`, and the delete's commit preserves every index id the entries name),
**JAVA-9** (a restore is recorded on the safe data: the guard `restore_starts_safe`). **JAVA-11** (a delete that continues through a loss and regain of mastership, not an issue) is a proof obligation for M11: the delete entry in this contract's state is what makes it safe.

## Independence

Different repositories commute. Within a repository the exclusion rules above are the whole story:
everything else (the blob effects) is invisible here. This is why the other subsystems can discharge their
rely conditions from this document alone.

## Faults and zombies

A zombie master's tasks fail (CS-G2). A disconnected data node still holds its shard snapshot status until the master
decides otherwise, and its late result is rejected (SIP-G6). An ambiguous task ends the session, and the new
master re-drives the entries (MT).

## Existing model

**In the system** (M5.5, M5-AC): `system_sip` is SIP's local state; the joint rules `root_publish_finalize`, `root_publish_delete`, `delete_report` and the SIP rules of `System_Steps` drive it, and `system_closure` preserves `sip_guarantee`. The restore events (`Restore_marker_sent`) are SIP's `start_restore` and `restore_finish`.

**The blob-free machine** (M3.4): `Snapshots_In_Progress.thy` (`sip_state`, `sip_event`, `sip_step` with 13 rules each naming its Java
method, `sip_rely_input` for SIP-R1 to R3, and the instance `sip` of `labelled_rely_guarantee` with `'shared = unit`),
`Snapshots_In_Progress_Queueing.thy` and `_Commit.thy` (`shard_queueing`, `generation_hand_over`), `_Exclusion.thy` and
`_Write_Slot.thy` (`delete_excludes_work`, `write_slot_exclusion`, `operations_expect_safe_generation`,
`cleanup_excludes_operations`, `restores_not_deleted`), `_Guarantees.thy` (`sip_guarantee`, `sip_guarantee_holds`, and
`sip_g1_one_active_shard_snapshot`, `sip_g2_generation_hand_over`, `sip_g3_delete_excludes_work`,
`sip_g4_cleanup_excludes_everything`, `sip_g5_one_root_writer`, `sip_g7_restore_and_delete_disjoint`,
`sip_g10_finalize_done_removes_entry`). The machine is its own contract at this layer, so there is no separate contract machine
and no refinement proof. It is **not yet connected to the monolith**: the system layer (M6) must replace the monolith's single
`in_flight` snapshot by it. Modelled since M9: the statuses `FAILED` and `MISSING`, the abort, the pause as abandon and republication. Not modelled in it: nodes (a shard has no node), the statuses `ABORTED`, `PAUSED_FOR_NODE_REMOVAL` and `WAITING` as constructors, clones, the concurrency limit, and every check that needs blobs (snapshot names, SIP-G9).

**The monolith** (the one-snapshot model of M2, still what the other contracts are proved on): `Cluster_State.thy` (a shard status
`Shard_init | Shard_success`, `create_snapshot_task`, `report_shard_success_task`, `complete_snapshot_task`),
`Snapshots_Service.thy` (`start_snapshot`, with the name and id checks, `start_finalize_snapshot`) and
`Snapshot_Shards_Service.thy` (`start_snapshot_shard`, `report_shard_generation`), with the clause `in_progress_integrity` (at most
one snapshot in progress). There SIP-G1, SIP-G2 and SIP-G5 hold by construction, and SIP-G9 (ids and names) is
`start_snapshot` with `repository_data_consistent`. The rely conditions of the other contracts that cite SIP guarantees hold
because the monolith is sequential (status.md, last section), not because of the SIP machine.

## Open questions

- Resolved by M3 (Java reading, `steps/M3-4-java-notes.md`): the `META_DATA` deletion state does not exist (two states, `WAITING`
  and `STARTED`); the cleanup is rejected and checks no snapshot entry and no delete entry; `repositoryStateId` re-basing happens in
  the commit task of `BlobStoreRepository.writeIndexGen`, which sets the entries' expected generation to the new one in the same
  task as the safe generation (it does not break a queued delete: a delete is only queued as `WAITING` and takes the generation
  of the repository data when it is picked); "finalization done" for scheduling is `onResponse` of the finalize context, and
  the entry is removed in the commit task, so SIP-G10 is right.
- Decided after the M2 review: SIP-G4 is about the repository cleanup operation only, and the finalize tail is outside SIP
  (SIP-G10). The tail is a record outside the machine; neither the Java nor the SIP machine has state for it.
- Redundant delete: when a `STARTED` delete already covers all targets the Java does nothing (`SDSB.java:384-395`). Done in M5.1: the rule
  `delete_snapshots_covered` leaves the state unchanged and the two rules that add targets require the request not to be covered
  (`delete_covered`). A request covered only in part still creates or joins a `WAITING` entry that repeats the covered targets, as
  the Java does ("D1 may fail but D2 must alone have deleted everything the item asked for"), so the entries need not be disjoint.
- A snapshot with no shards (all indices missing and partial, or no index) is completed on creation. A completed entry then
  appears while a delete executes, and the next write task still picks the delete first. Not modelled (the machine's entries
  always have shards).
- `PAUSED_FOR_NODE_REMOVAL` resume: answered (D121, D122): the same generation, on the new primary, no node id compared.
- Whether the delete's commit task and its entry-removal task, which are two master tasks in the Java, may be merged as the model
  does (`finish_delete_state`): safe while no step reads the state between them (the next write task is picked only after the
  removal). Check when abort is added.
- **Decided (M2 review, cut point accepted): `report_shard_generation` is the one event SIP and SH share.** It is a task that
  changes one shard's status and, in the same step, removes the data node's record. It is SIP's `shard_snapshot_result`
  and SH's completion message, one event seen from both sides. The SIP machine has it as `Receive_shard_result`
  (`update_shard_snapshot_status`), which does SIP's side only; joining the two sides is the system layer's job (M6). The failure outcome is `Shard_snapshot_failure`, the rule `update_shard_snapshot_failed` (M9.1): the INIT becomes `Shard_failed` and the shard is handed on with the INIT's generation (D110); `completed` means every shard terminal (success, failed or missing).

## Faults (M7.1)

New rules: `finalize_snapshot_failed` (event `Receive_finalize_response (Finalize_failed ...)`: the entry is removed, its shard generations are handed to the entries behind it and to the master's copy), `finish_delete_failed` (event `Receive_delete_failed`: the delete entry goes, the ids stay) and `resolve_safe_generation` (event `Receive_root_resolved`: the safe generation becomes the candidate, `rebase_entries` and `rebase_deletions` move the entries and deletions from the old safe generation, the copy is left alone). A write slot may therefore be stale: `write_slot_exclusion` is `generation <= safe_generation`, and `sip_g5_one_root_writer`, `at_most_one_root_writer`, `finalizes_serialised` and `sip_guarantee_write_task` are restated against it (D94). Create refuses the name of unresolved data (A14, JAVA-14 candidate).
