# Subsystem contracts

Status: **draft, reviewed against the model at M2 to M6** (the fault milestones' list of rows to weaken is [fault-plan.md](fault-plan.md)) (see [status.md](status.md), which has one row for every
guarantee and rely condition, and `steps/M2-C-report.md`, `steps/M3-C-report.md`). The model is not built on these documents: it was built
first and the contracts are tested against it at the end of each milestone.

The snapshot machinery is a set of subsystems that mostly work independently and meet at narrow
interfaces. For example `doShardSnapshot` generates UUIDs and uploads blobs concurrently, which is many
steps, but the master only marks a shard `INIT` and later receives a completion message. Different
`doShardSnapshot` calls target different shard paths, or rely on randomly generated names, so they cannot
interfere. Data nodes react to `INIT` shard snapshot statuses and do not care how the master updated
`SnapshotsInProgress`.

This directory describes each subsystem by a **contract**, so that safety can be argued one subsystem at
a time and then composed. There is one document per subsystem. They depend on each other, and the
dependencies are explicit as rely conditions that name the guarantee which discharges them.

## What a contract is

Each document has the same sections:

- **Java**: the classes and methods the subsystem is.
- **Owns**: the state only this subsystem changes.
- **Events in** and **events out**: the whole of its interface to the rest. Everything else it does is
  internal, and no other subsystem may depend on it.
- **Guarantees** `XX-G<n>`: what the subsystem promises, as a statement about its events and the shared
  objects. A guarantee holds for every execution in which the subsystem's rely conditions hold.
- **Rely conditions** `XX-R<n>`: what the subsystem needs from its environment, each with
  **Discharged by**: the guarantee in another document (or an assumption of README.md section 5) that
  provides it. A rely condition with no discharger is an open obligation and is listed under
  **Open questions**.
- **Independence**: which other instances or subsystems it commutes with, and why.
- **Faults and zombies**: what changes when a step fails, is ambiguous, or runs late.
- **Existing model**: which theories of the Isabelle development implement it today.

## The three layers of proof

1. **Scheduling layer** (`snapshots-in-progress.md`): the master's state machine over snapshots, shards
   and deletions, with no blobs in it. It proves the exclusion rules. Most rely conditions of the other
   subsystems are discharged here.
2. **Subsystem layer**: each blob-level subsystem is shown to satisfy its guarantees under its rely
   conditions, using only local clauses. The detailed models (the in-flight records with positions, one
   effect per step) are the implementation models for this layer.
3. **System layer**: the composition, using each subsystem as its contract (its events, with the
   guarantee as the effect). It proves the cross-cutting claims of README.md section 4: protection of
   referenced blobs, no lost updates, restorability. These should be a handful of clauses.

A subsystem's contract is an abstract machine over the events in its interface. A subsystem's detailed
model is shown to *refine* the contract, under the rely conditions. The system layer never mentions the
detailed model.

## Index

The Isabelle machinery for stating a subsystem step is described in [framework.md](framework.md).

The status of every guarantee and rely condition, with the evidence, is in [status.md](status.md).

| Subsystem | Document | Id | Java | Layer |
| --- | --- | --- | --- | --- |
| Blob container | [blob-container.md](blob-container.md) | BC | `BlobContainer` | shared object |
| Cluster state | [cluster-state.md](cluster-state.md) | CS | cluster-state tasks, `RepositoryMetadata` | shared object |
| Snapshots in progress | [snapshots-in-progress.md](snapshots-in-progress.md) | SIP | `SnapshotsService`, `SnapshotsInProgress` | scheduling |
| Shard snapshotter | [shard-snapshotter.md](shard-snapshotter.md) | SH | `snapshotShard`, `SnapshotShardsService` | subsystem |
| Finalizer | [finalizer.md](finalizer.md) | FN | `finalizeSnapshot` | subsystem |
| Root protocol | [root-protocol.md](root-protocol.md) | RP | `writeIndexGen`, `getRepositoryData` | subsystem |
| Delete and cleanup | [delete-and-cleanup.md](delete-and-cleanup.md) | DC | `deleteSnapshots`, `cleanupOldMetadata`, `cleanup` | subsystem |
| Restore | [restore.md](restore.md) | RS | `RestoreService`, `restoreShard` | subsystem |
| Remote reader | [remote-reader.md](remote-reader.md) | RR | read-only repository registration | subsystem |
| Master takeover | [master-takeover.md](master-takeover.md) | MT | `SnapshotsService.applyClusterState` | subsystem |

Not yet covered, to be added when their milestone is planned: clone (`cloneShardSnapshot`), the
repository lifecycle (`RepositoriesService`), format versions and rolling upgrade.

**Excluded from the model until much later:** `index.latest`. A stuck master can overwrite it with an older
number, so it is not a sound way for a reader to find the root. Remote readers are assumed to find a valid root by
listing (assumption A10 in `../../README.md` section 5, blob-container.md, root-protocol.md, remote-reader.md).

**Deliberately deferred until much later:** the full-cluster restart, in which the cluster state keeps
`RepositoryMetadata` but loses the in-progress work queues, and which can only happen when a new master is
elected (cluster-state.md CS-G5, master-takeover.md MT-G6, JAVA-7). It is suspected to expose genuine Java bugs
and is left out of the model on purpose until the rest is in place.

## Dependency map

An arrow `A -> B` means A has a rely condition discharged by B.

- SH -> SIP (a shard snapshot's history blobs are not removed while its shard snapshot status exists, and shards are
  serialised), DC (a cleanup removes only unreferenced blobs), BC, CS. SH does not rely on FN.
- FN -> SH (shard results), RP (publication), BC, SIP (serialisation of operations).
- RP -> CS (claims, atomic final step), BC (create-if-absent, listing for resolution).
- DC -> SIP (no shard snapshot or finalize runs during a delete), RP (the new root is committed before
  removal), BC, RS (in-use protection), FN (snapshot id not recreated concurrently).
- RS -> SIP (in-use), DC (removal only of unreferenced blobs), BC.
- RR -> RP (no lost updates, resolution of the root generation), DC (removal only after the new root),
  BC.
- MT -> SIP, CS, RP, FN, DC.
- SIP -> CS (it is a part of cluster state).

There is a cycle (FN needs SIP, SIP needs FN's completion event). It is the usual rely/guarantee
circularity and is closed by one system-level induction over all subsystems at once, not by each
document in isolation.

## Conventions

- Guarantee and rely ids are stable. Other documents and Isabelle comments cite them (`SH-G2`,
  `DC-R3`).
- Event names follow the Java (`INIT` shard snapshot status, `shard_snapshot_result`, `write_index_gen`).
- A statement about "present" blobs means present in the blob container at that moment.
- A statement about "referenced" means in `reachable_blobs` of the data of a generation.
- Assumptions A1 to A9 are in `../../README.md` section 5. Java issues (JAVA-n) are in
  `../../JAVA_ISSUES.md`.

See also [multi-repository.md](multi-repository.md) (several repositories and projects).
