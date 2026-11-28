# Master takeover (MT)

Status: draft, not modelled. Subsystem layer. Built in M11. Per-row status: [status.md](status.md). **The least understood of the contracts: the Java has
not been read for it yet.**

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
- **`full_cluster_restart`** (deferred, CS-G5): a new master is elected in a cluster whose in-progress queues
  are empty but whose `RepositoryMetadata` and blobs are as the previous incarnation left them.
- The entries in cluster state, and the repository's blobs, as the old master left them.

## Events out

- **`finalize_start`**, **`delete_start`**, **`cleanup_start`** for the entries it resumes, and `shard` messages
  to the data nodes via SIP.

## Guarantees

- **MT-G1 (no duplicate snapshot).** Re-finalizing a snapshot whose root blob the old master already wrote does
  not add it twice: `add_snapshot` of an existing id returns the data unchanged (FN-G4).
- **MT-G2 (any prefix is safe).** Resuming an operation from any prefix of the old master's effects is safe. A
  finalize may already have written the root blob while its entry is still present. A delete may have written the
  new root and removed some blobs. The new master resolves the root generation first (RP-G7), then re-runs, and
  the result keeps every earlier snapshot and removes no blob a remaining snapshot references.
- **MT-G3 (abandoned tails).** The old master's finalize cleanup tail and a delete's removals that were not
  done are abandoned. They leave unreferenced blobs, which is a space matter and not a safety one. No claim is
  made that they are ever removed.
- **MT-G4 (no stale create).** A create request that was retried across the session boundary does not recreate a
  snapshot that was created and deleted meanwhile. **This is the #167743 hazard and is not guaranteed today.**
- **MT-G6 (restart, deferred and not asserted).** After a full-cluster restart the lost queues must not leave
  the repository corrupt or a published snapshot unrestorable: whatever was in flight is abandoned, the blobs it
  wrote are unreferenced orphans or already referenced and complete, and `pending_generation > generation` is
  resolved before the next write (RP-G7). **This guarantee is not claimed.** It is listed so that the case is not
  forgotten, and because the maintainer suspects Java bugs here (JAVA-7). It is not modelled until a much later
  milestone.
- **MT-G5 (unknown generation).** If cluster state has no usable generation (full restart, re-registered
  repository), the generation is recovered by listing the root, and the pending generation still increases so a
  generation is never reused (A8).

## Rely conditions

- **MT-R1 (ambiguity ends the session).** A failed or ambiguous task is always followed by a master change.
  Discharged by: CS-G3.
- **MT-R2 (resolution).** The root generation is resolved before any write. Discharged by: RP-G7.
- **MT-R3 (entries are the truth).** The entries in cluster state describe the operations in progress.
  Discharged by: SIP, CS-G1.
- **MT-R4 (listing).** The listing used for an unknown generation is consistent. Discharged by: A8.

## Independence

Takeover runs in a new session, so it is ordered after the old session's task steps by the register. The old
session's *blob* steps are not ordered: they can still land (zombie).

## Faults and zombies

Everything the zombie does after the takeover is covered by the guarantees of the subsystem it belongs to
(SH-G2, FN-G3, RP-G4, DC-R4).

## Existing model

None.

## Open questions

- The exact takeover paths. To be read at the milestone that builds it.
- Whether stranded entries are always resumed (a liveness matter, out of scope).
- MT-G4: what in the Java rules out a stale create retry, and what the model must add to express it.
- MT-G6 and the full-cluster restart: deferred until much later, on purpose (JAVA-7).

## Open question for the takeover milestone: JAVA-10 across a master change (user, M5.6)

JAVA-10 (create reuses an index id that a delete is about to drop) is limited, in the happy path, by the fact that the start of a delete runs on the master-service thread at the end of the
cluster-state update that starts it, and creates need that thread to compute their ids (maintainer). A master change may reopen it:

1. The new master restarts an in-progress delete from the cluster state. If that restart does not run inside a master-service task, a create on the new master could resolve its ids before the
   restarted delete has read the data. To check in the Java: where and on which thread the new master restarts deletes, relative to the create tasks it processes.
2. The deposed master's delete can keep running as a zombie, and its tail can keep dropping containers while the new master accepts creates. The A11 guard reads the delete entries of the cluster
   state, which cannot see that tail. Needs the fencing question answered (what stops a deposed master's tail?) or an assumption.

Not modelled before the takeover milestone. Cross-reference: `JAVA_ISSUES.md` JAVA-10, README A11.

## Stale delete write after re-election (maintainer, M5.6; candidate JAVA-11, not yet an issue entry)

The maintainer's view: a delete's fencing is not satisfactory. It does a long computation and then a RepositoryData write (`writeIndexGen`). The node can lose and regain mastership during
the computation (A, then B, then A again), and the write then succeeds, because the check is "I am master" and not "I am master in the same term as when I started".

What remains to protect the repository is the commit task's expected-generation check (`generation == expected`, `pending == new`). It does not cover a stale delete if the repository
generation did not change while the other master ran, for example because creates by the other master are in the cluster state but not yet finalized. The stale delete then commits data it
computed without those entries (it may drop an index id a queued create is about to use, the JAVA-10 shape, or the shard blobs of a snapshot that has since started).

To establish for the takeover milestone (M11): whether the delete re-checks its entry or the term before its final write, what the report back to the cluster state does when its entry no longer
matches, and whether the expected-generation check alone gives the intended safety. Model: zombie masters and ambiguous outcomes (M7 onward) and the A9 and RP-G6 conditions are the hooks. When the
Java is read, add the JAVA_ISSUES.md entry (next number) with the interleaving.
