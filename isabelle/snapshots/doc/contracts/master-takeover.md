# Master takeover (MT)

Status: modelled; the four abstractions are closed (OPEN-4 and OPEN-5 by theorems, OPEN-6 and OPEN-7 by assumption A22; M12.1) (M11.2: the new master takes office at any point, with the old master's finalize, delete and root write possibly in flight; A21 excludes one interleaving). Subsystem layer. Per-row status: [status.md](status.md). Java notes: `steps/M11-1-java-notes.md`.

## Java

`SnapshotsService.applyClusterState` and the paths it takes when the local node becomes master
(`ClusterChangedEvent#localNodeIsNewMaster`), `SnapshotExternalChangesBatcher`, the handling of
`FailedToCommitClusterStateException` and `NotMasterException` in `SnapshotsService`, and
`initializeRepoGenerationTracking` for an unknown generation.

## Owns

Nothing of its own. It re-drives the entries that the previous master left in `SnapshotsInProgress`,
`SnapshotDeletionsInProgress` and `RepositoryCleanupInProgress`.

## The view from outside

The other half of a failover. A zombie master (the old session) is the old master still acting. The takeover is the
**new** master picking up the operations the old one left, not knowing how far the old master got.

## Events in

- **`new_master_elected`** on the winning node (`localNodeIsNewMaster`).
- **`full_cluster_restart`** (modelled, CS-G5, M16.1): a new master is elected in a cluster whose in-progress queues
  are empty but whose `RepositoryMetadata` and blobs are as the previous incarnation left them.
- The entries in cluster state, and the repository's blobs, as the old master left them.

## Events out

- **`finalize_start`**, **`delete_start`**, **`cleanup_start`** for the entries it resumes, and `shard` messages
  to the data nodes via SIP.

## Guarantees

- **MT-G1 (no duplicate snapshot).** Re-finalizing a snapshot whose root blob the old master already wrote does
  not add it twice: `add_snapshot` of an existing id returns the data unchanged (FN-G4). **Model (M11-C):** the re-run that
  rewrites the same `snap-` and `meta-` blobs is modelled (`metadata_clear`); the re-run that finds the snapshot already in
  the data it reads is modelled when the data lists the entry's shard generations (`results_listed`, guard of
  `finalize_read_existing_data`; D136); the guard always holds in a reachable state (`System_Data_Agreement.finalize_guard_implied`), so no execution is lost.
- **MT-G2 (any prefix is safe).** Resuming an operation from any prefix of the old master's effects is safe. A
  finalize may already have written the root blob while its entry is still present. A delete may have written the
  new root and removed some blobs. The new master resolves the root generation first (RP-G7), then re-runs, and
  the result keeps every earlier snapshot and removes no blob a remaining snapshot references. **Model (M11-C):** proved
  given A21 (`takeover_allowed`): the one interleaving of JAVA-16 (the new master finalizes an earlier entry on data that
  already lists a later snapshot) is excluded by assumption, because in the Java the sentence 'keeps every earlier snapshot'
  is false for it.
- **MT-G3 (abandoned tails).** The old master's finalize cleanup tail and a delete's removals that were not
  done are abandoned. They leave unreferenced blobs, which is a space matter and not a safety one. No claim is
  made that they are ever removed. **Model (M11-C):** the tails are not abandoned but over-approximated: they stay as removal
  records and may run, under the protected set (`zombie_removal_removes_only_unprotected`); a dropped finalize's or delete's
  blobs are orphans (`takeover_orphans`). The cleanup entry is ended by `Cleanup_done`.
- **MT-G4 (no stale create).** A create request that was retried across the session boundary does not recreate a
  snapshot that was created and deleted meanwhile. **This is the #167743 hazard and is not guaranteed today.**
- **MT-G6 (restart, proved at the system layer, M16.1: `restart_repository_never_corrupted`, `restart_no_published_snapshot_lost`, `restart_no_generation_lost`).** After a full-cluster restart the lost queues must not leave
  the repository corrupt or a published snapshot unrestorable: whatever was in flight is abandoned, the blobs it
  wrote are unreferenced orphans or already referenced and complete, and `pending_generation > generation` is
  resolved before the next write (RP-G7). The rule is `full_cluster_restart`; the Java findings are in `steps/M16-1-java-notes.md` (a delete's pending cleanup leaks; no safety problem).
- **MT-G5 (unknown generation).** If cluster state has no usable generation (full restart, re-registered
  repository), the generation is recovered by listing the root, and the pending generation still increases so a
  generation is never reused (A8).

## Rely conditions

- **MT-R1 (ambiguity ends the session).** A failed or ambiguous task is always followed by a master change.
  Discharged by: CS-G3.
- **MT-R2 (resolution).** The root generation is resolved before any write. Discharged by: RP-G7.
- **MT-R3 (entries are the truth).** The entries in cluster state describe the operations in progress.
  Discharged by: SIP, CS-G1.
- **MT-R4 (listing).** The listing used for an unknown generation is consistent. Discharged by: A8 (no theorem uses it: the resolution of the takeover and of the restart needs no consistent listing, M12.2, M16.1; it is what the Java's own first load after a restart or a re-registration assumes, `doGetRepositoryData` in best-effort mode lists the root; the recovery of an unknown generation from an existing store is not modelled, OPEN-13(a)).

## Independence

Takeover runs in a new session, so it is ordered after the old session's task steps by the register. The old
session's *blob* steps are not ordered: they can still land (zombie).

## Faults and zombies

Everything the zombie does after the takeover is covered by the guarantees of the subsystem it belongs to
(SH-G2, FN-G3, RP-G4, DC-R4).

## Existing model

`System_Steps` (`master_takeover`, `system_takeover`, `takeover_allowed`, `takeover_inflight`, `takeover_orphans`, `same_except_slot`), `System_Zombies.master_takes_office`,
`Finalizer_Contract` (`metadata_clear`, `metadata_overwritten`), `System_Chosen_Generations` (`copy_related`), `System_Listed_Steps` (`root_protects_takeover`), `System_Unresolved_Steps`
(`link_unresolved_copy_step`), `System_Store_Links` (`link_store_metadata_step`). Details in the sections M11.1 and M11.2 below and in `steps/M11-2-report.md`. The guard A21 is a rely of MT-G2 that
this document did not list: it is README A21, JAVA-16 candidate. Not modelled: the master's clone records and the data nodes' shard snapshots are kept (the Java removes a clone entry with no
shard statuses), and the old cleanup entry is ended by a local master step at any time.

## Open questions

- (Answered by M11.1: `steps/M11-1-java-notes.md` lists what a new master re-runs; the model's takeover resets exactly that.)
- Abstractions (status.md): OPEN-4 is closed (`finalize_guard_implied`: the guard `results_listed` of the idempotent re-run always holds), OPEN-5 is closed (`snapshot_metadata_whole`), OPEN-6 (clone records and shard snapshots at the takeover) and OPEN-7 (unissued writes of a dropped operation) are closed by assumption A22 with the Java reading of `steps/M12-1-report.md` (the new master re-runs the `INIT` clone shards; the dropped operations' late writes are idempotent rewrites or fresh-named orphans; a partial `snap-` blob is overwritten by the re-run, which the model refuses to start over).
- Whether stranded entries are always resumed (a liveness matter, out of scope).
- MT-G4: what in the Java rules out a stale create retry, and what the model must add to express it.
- MT-G6 and the full-cluster restart: modelled in M16.1 (JAVA-7).

## Open question for the takeover milestone: JAVA-10 across a master change (user, M5.6)

JAVA-10 (create reuses an index id that a delete is about to drop) is limited, in the happy path, by the fact that the start of a delete runs on the master-service thread at the end of the
cluster-state update that starts it, and creates need that thread to compute their ids (maintainer). A master change may reopen it:

1. The new master restarts an in-progress delete from the cluster state. If that restart does not run inside a master-service task, a create on the new master could resolve its ids before the
   restarted delete has read the data. To check in the Java: where and on which thread the new master restarts deletes, relative to the create tasks it processes.
2. The deposed master's delete can keep running as a zombie, and its tail can keep dropping containers while the new master accepts creates. The A11 guard reads the delete entries of the cluster
   state, which cannot see that tail. Needs the fencing question answered (what stops a deposed master's tail?) or an assumption.

Answered by M11 (M11-C): (1) the new master restarts a delete by the ordinary delete start (the A11 guard reads the entries, so a later create sees the delete), (2) the old delete's removal tail
stays as a removal record under the protected set (`zombie_removal_removes_only_unprotected`), so a deposed tail cannot drop a container that an entry or a restore needs. Cross-reference: `JAVA_ISSUES.md` JAVA-10, README A11.

## Delete carrying on through an ABA failover (maintainer: intentional, not an issue; JAVA-11)

A delete can start on master A, A can lose and regain mastership while the delete computes, and the delete's `writeIndexGen` then succeeds. This is intended (JAVA-11 in `JAVA_ISSUES.md`,
status not an issue). For the takeover milestone (M11) it is a **proof obligation**, not a defect: show that the delete's guarantees (DC-G4, DC-G5) hold for a delete whose master identity changed and
returned during its run, with its entry in the cluster state as the only link. **Discharged by M11 (M11-C):** the model has no master identity: the same node regaining mastership is an ordinary run, a different node is `master_takeover` plus a fresh start from the entry; DC-G4 and DC-G5 hold in every reachable state. Caveat: a second run after the first run's publication is not followed (status.md, 'M11-C'). The argument to formalise: while the entry exists, the other master's creates behave as in the single-master case
(shards queued while a delete executes, the A11 guard reads the cluster state), and the expected-generation check covers the other operations. Discharged as above.

## Best-effort data after a master change is JAVA-6 (maintainer, M5.6)

In `bestEffortConsistency` mode (unclean start after a master change, read-only, unknown generation) a create or other consistent update can read a written-but-uncommitted generation found by
listing, with no comparison against the metadata. This is the same problem as JAVA-6: a satisfactory committed baseline `RepositoryData` must be established before anything is done. The model
already assumes JAVA-6's fix from M7 (resolve the root generation before writes); the takeover milestone must also state that every operation starts from that committed baseline (`safe == pending`),
which makes the create's read of current safe data hold after a master change. See JAVA-12 (case b is subsumed) and `steps/M5-6-create-data-version.md`.

## M7.4: what the zombie model leaves for the takeover

Superseded by M11.2 below (A16 no longer exists). The guard of M7.4 was: the new master takes office only when no entry, deletion or cleanup of an older session exists. Interleavings (a) to (d) of the M7.4 brief: (a) a zombie root create against the resolution, (c) the retry of a finalize with the same snapshot uuid (overwrite of `snap-`, `meta-`: A9, JAVA-8, Q6) and (d) a claim that landed before the deposition all need the new master to act on the older entry, so they are takeover obligations (MT-G*); under the cut they cannot occur. (b) is proved (`zombie_removal_removes_only_unprotected`).

M7.4 (D105): a takeover must also decide what happens to the in-flight writes of the old session (`root_inflight`); M11.2 drops the root write from the root's operation into `root_inflight`, where it may still land.

## M7.5: what M11 had to add for ambiguous tasks (done by M11.2: the entry is re-run from the cluster state)

CS-G3 needs no rule (D106): an applied task reported failed is the step plus `master_deposed`. M11 must add: (1) the new master's resolution of an entry whose finalize task applied or not (the entry removed means the snapshot is in the data at the safe generation; the entry present means finish or fail it again), replacing A16; (2) a shard's report that applied but was reported failed is retried to the new master, so the status transition must be idempotent for the same result (a retried report finds its status already settled); (3) a retried client create after a takeover is an ordinary create (name check, fresh id, A3): the old session's snapshot is found by name in the entries or the data.

## M11.1: the takeover at a rest point (D127)

Java (`steps/M11-1-java-notes.md`): a newly elected master has no local state beyond the cluster state and the repository. `applyClusterState` submits one external-changes task and `runNextRepositoryDataWriteTask` then re-runs a STARTED deletion first and otherwise the first completed entry, from the entry, by the code of a fresh operation; the cleanup entry is removed (`TransportCleanupRepositoryAction`); a clone without shard statuses is removed; the old master's in-flight writes are not forgotten and a same-node re-election just continues them.

Superseded by M11.2 below. Model of the rest-point version: `master_takes_office` had the guard `takeover_at_rest` (write slot free or between writes, finalize, delete and root write at rest, no clone of the master in flight) and leaves the system alone. The new master's local state is then exactly what the old master's was at the rest point, so the entries, deletions and the cleanup entry are continued by `begin_finalize_snapshot`, `begin_delete_snapshots` and `Cleanup_done` of the ordinary system. Consequences:

- MT-R3 (entries are the truth): by construction, the only link between sessions is the cluster state.
- MT-G1 (no duplicate snapshot): FN-G4 (`fn_g4_add_snapshot_idempotent`) is the component fact; the second finalize of the same entry needs an in-flight old operation or an adopted root, so the case is M11.2.
- JAVA-11 (a delete through an ABA failover): the same node keeps the slot and the delete just continues; that is the ordinary delete step, covered by DC-G4, DC-G5 as proved.
- MT-G3 (abandoned tails): the old master's removal tails are not at issue at a rest point: they stay as records, run under the protected set (`zombie_removal_removes_only_unprotected`).
- Not done (M11.2): MT-G2 (any prefix of the old master's effects: a finalize or delete or root write in flight when the new master takes office), MT-G1 for a second finalize of the same snapshot, the old master's root write landing after the new master's resolution (A17 gives the root part), a clone of the old master, MT-G4, MT-G5 (the resolution RP-G7 already runs before every write), MT-G6.

## M11.2: the takeover with an operation in flight (D127 to D133)

Model: the rule `master_takeover` (`System_Steps`, premises `system_takeover` and `takeover_allowed`; participants Sip, Root, Finalize, Delete) and `System_Zombies.master_takes_office`. The write slot becomes `Write_idle`; the finalize and the delete of the old master are dropped (`system_finalize`, `system_delete` := None); the root write in flight is dropped from `root_operation` and joins `root_inflight` (it may still land: A17); the blobs the dropped finalize and delete may have written join `system_orphans` (`takeover_orphans`); `system_unresolved` gains the data of a dropped finalize or delete when `generation < pending` (`takeover_failed_data`). Entries, deletions, cleanup, register, store and the shard records stay. The new master then re-runs the entries by the ordinary rules.

- MT-G2 (any prefix is safe): proved by the invariants over every reachable state (`system_guarantee_holds_unconditional` and the headline theorems stand unchanged, no theorem restated except as listed in `steps/M11-2-report.md`). Evidence: `link_unresolved_copy_step` (the failed write's data keeps its relation to the master's copy, `copy_related`, including the new member from a takeover), `link_store_metadata_step` (the dropped finalize's blobs are orphans), `root_protects_takeover` and the `takeover` branches of `finalize_part` and `delete_part` (the dropped operation's blobs stay protected by the root's in-flight set and the orphans).
- MT-G1 for a second finalize of the same snapshot: the re-run rewrites the same `snap-` and `meta-` blobs with the same content (`metadata_clear`, `metadata_overwritten`: an overwrite is a write that changes the content). The re-run whose snapshot is already in the data it reads is modelled under the guard `results_listed` (D136): abstraction 3 below (closed in M12.1).
- A21 (`takeover_allowed`): JAVA-16, Q8.
- Abstractions (closed by A22, M12.1): (1) data nodes' shard snapshots and the old master's clone records are kept (the new master re-runs the `INIT` clone shards from the status's generation: the kept record is that re-run); (2) the not-yet-issued writes of a dropped finalize, delete or clone do not land later (only root writes in flight do): idempotent rewrites or fresh-named orphans; (3) the finalize whose snapshot is already in the data it reads proceeds only when the data lists the entry's shard generations (`results_listed`; the Java excludes the other case, because a delete does not start while a completed entry waits: `SnapshotsServiceUtils.isWritingToRepository`, `startReadyDeletions`, `SnapshotDeletionStartBatcher` 628-635; the model's `delete_snapshots_new_entry` and `finish_delete_state` have the same condition, and the agreement is a theorem: `System_Data_Agreement.finalize_guard_implied`, from `data_agreement`, which needs A21 at the takeover). Closed: an orphan's content is complete (`snapshot_metadata_whole`, `finalize_start_metadata_clear`). Abstractions 1 and 2 lose executions of a harmless kind.
