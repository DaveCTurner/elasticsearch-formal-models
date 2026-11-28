# Shard snapshotter (SH)

Status: partly modelled (failure outcomes and zombies are not). Subsystem layer. Per-row status: [status.md](status.md).

## Java

`BlobStoreRepository.snapshotShard` / `doSnapshotShard` (the data-node blob work) and
`SnapshotShardsService` (reacting to markers and reporting). Notes: `steps/M0-java-notes.md` section 1.

## Owns

Nothing in shared state except the blobs it writes in its own shard container
`indices/<index id>/<shard id>/`, and its local record of one shard snapshot in flight.

## The view from outside

From the master's point of view a shard snapshot is **an `INIT` marker followed later by a completion
message**. Everything between (reading the history, choosing and uploading files, writing the generation
blob) is internal. The contract below states the effect of the whole thing at that boundary.

## Events in

- **`INIT` marker(snapshot, index, shard, generation)** assigned to this node. `generation` is the
  previous shard generation or `_new` (SIP-G2).
- Abort or node-removal pause for that marker.

## Events out

- **`shard_snapshot_result(snapshot, shard, success(new generation) | failure)`**, sent to the master.
  The new generation is chosen by the data node (a fresh UUID, the master has no claim step).

**Alphabet** (`Boundary_Events.thy`). In: `shard_marker` (`Init_marker snapshot index shard generation`,
`Abort_marker snapshot index shard`). Out: `shard_snapshot_result` (`Shard_snapshot_result snapshot index shard
outcome`, with `outcome` = `Shard_snapshot_success generation` | `Shard_snapshot_failure`). `Shard_snapshot_failure`
is in the type and is not taken in the happy path; the later phase produces it from a failed upload or an abort. The
Java also sends the node; the model has no node identifier yet, so the event does not carry one.

**Shared event.** `shard_snapshot_result` is the one event that SH and SIP share. In the model it is the single step
`report_shard_generation`: one task updates the shard's status (SIP's side) and removes the data node's record (SH's
side). It is not two events. The contract of each side states what it needs of that step (SIP-G6 for the master,
SH-G1 and SH-G3 for the data node).
The SIP machine (`Snapshots_In_Progress`, `update_shard_snapshot_status`) has SIP's side only, as `Receive_shard_result`, and
its rely (SIP-R1) assumes the result is truthful; the monolith has both sides in one step. Joining them is the system layer's
job (`joint_event_step`, M6).

## Internal steps (not part of the interface)

In the order of the Java: read `index-<generation>` (unless `_new`; the Java LISTs the container when the generation is null and has a recovery path when the blob is missing, neither modelled); abort locally if the history already holds a snapshot with the same *name*; diff the files (local); write the new
`index-<new generation>` blob, **before any data blob**; write the new `__<uuid>` data blobs concurrently,
in any order; write the shard-level `snap-<snapshot uuid>.dat`; report. On failure of the upload or the
`snap-` write, delete the data blobs this shard snapshot uploaded, ignoring failure of that delete, and leave
the new `index-` blob as an orphan.

## Guarantees

- **SH-G1 (success).** If it reports success with generation `g'` for snapshot `S`, shard `k`, started with
  generation `g`: the blob `index-g'` is present and lists the history of `g` plus an entry for `S` (keyed by `S`'s name) with
  `S`'s files; every stored
  file of `S` is present, whether reused from the history or uploaded; the shard-level `snap-S` blob is
  present and names those files; and every history file it lists is present.
- **SH-G2 (confinement).** It writes only inside the container of shard `k`. Every blob it writes has a
  fresh UUID name, except `snap-S`, whose name is derived from `S` (BC name classes). It never writes to a
  blob named in the history, and never overwrites any blob. Its only deletes are of data blobs it uploaded
  itself in this shard snapshot.
- **SH-G3 (failure).** If it fails, the only blobs it leaves are unreferenced: new data blobs it did not
  delete, a new `index-g'` blob, perhaps `snap-S`. None is in the data of any generation, so none can make
  the repository corrupt. The failure reports the generation the master gave (`g`), not `g'`.
- **SH-G4 (independence).** Instances for different shards touch disjoint containers. Instances that touch
  the same container (two snapshots of one shard, or a zombie and its replacement) write disjoint fresh
  names, except possibly `snap-S` for the *same* snapshot, which A9 covers.
- **SH-G5 (no reads of others).** It reads only `index-g` (history) and nothing else in the repository.

## Rely conditions

- **SH-R1 (history stays).** From the start until the master accepts its result, the blob `index-g` and every
  data blob that the history lists are present: nothing removes them. Discharged by: SIP-G3 (no delete runs
  while a shard snapshot runs) and DC-G2 (a cleanup removes only unreferenced blobs, and these are referenced
  by the data of the safe generation that gave `g`).
- **SH-R2 (serial per shard).** No other shard snapshot of the same shard starts from the same generation
  `g` until this one completes. Discharged by: SIP-G1, SIP-G2.
- **SH-R3 (snapshot id not reused).** The id `S` is not being created, finalized or deleted concurrently by
  another actor, so `snap-S` is written only by this shard snapshot. Discharged by: SIP-G9, FN-R3.
- **SH-R4 (atomic reads).** A9. Discharged by: BC-G2.
- **SH-R5 (UUID freshness).** A3.

## Protected blobs it adds (DC-G2)

The protected set is owned by DC (delete-and-cleanup.md). SH adds to it, for each shard snapshot in flight: the
generation blob `index-g` that it reads and the data files that the history lists, from the start until the master
accepts its result; and, once it has reported, nothing more: the blobs it wrote are then referenced by the data of the
finalize or by no one (SH-G3).

## Independence

By SH-G2 and SH-G4 any two shard snapshots, in any interleaving, commute with respect to the blobs the
other relies on. A delete or cleanup does not commute with a shard snapshot that reuses a history blob:
SH-R1 and SIP-G3 are what separate them.

## Faults and zombies

A **zombie data node** (disconnected, replaced, aborted) goes on running and writes only what SH-G2 allows. Its
completion is rejected (SIP-G6), so what it wrote is an unreferenced orphan (SH-G3). An ambiguous blob write
makes the shard snapshot fail or succeed as if the write had landed. Partial new blobs (JAVA-4) are
unreferenced until the `snap-` blob names them, and the `snap-` blob is written after they are complete.

## Existing model

`Blob_Store_Repository.thy` (the record `shard_in_flight`, a map keyed by (index, shard), one record per shard of the
snapshot), `Blob_Store_Repository_Snapshot_Shard.thy` (the rules `read_shard_generation`,
`write_shard_generation_blob`, `write_data_blob`, `write_shard_snapshot_blob`), `Snapshot_Shards_Service.thy`
(`start_snapshot_shard`, `report_shard_generation`), and the clauses `shard_snapshot_integrity`,
`shard_record_own_shard` and `in_progress_integrity` (`Integrity_Invariants.thy`), the frame lemma
`System.shard_step_frame`, and the five theories `Shard_Generation_*` (`shard_generation_invariant`, which says the
generation blob lists the files of every recorded shard snapshot and only present data blobs). SH-G1, SH-G2, the
different-shard half of SH-G4 and the order of the writes (generation blob, then data blobs, then `snap-`) are
proved or built into the rules. SH-G3, the same-container half of SH-G4 and every zombie case are not modelled,
because no write has a failure outcome. The model's generation blob has one entry per snapshot, keyed by name
(status.md, SH-G1).

## Open questions

- The Java's recovery path when the history blob is missing (not modelled; SH-R1 says it cannot happen).
- Multi-part files and the verification read after upload (not modelled).
- Whether `snap-S` can be written by a zombie *after* the master has deleted `S` (SH-R3, JAVA-5, DC).
- SH-R1 is discharged in M2 only by construction (no delete) and by the finalize cleanup's protected set. A delete must
  keep the history files of an in-flight record out of its removal list (see delete-and-cleanup.md).
- The thread-pool limit on concurrent shard snapshots is not modelled (the shards of one snapshot run in any
  interleaving).
