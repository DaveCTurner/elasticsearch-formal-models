# Shard snapshotter (SH)

Status: partly modelled (a primary component proves G1, G2, G4; M9: the failure outcomes G3 are proved, including the node's departure; the zombie data node's late writes are assumption A19, not a step). Subsystem layer. Per-row status: [status.md](status.md).

## Java

`BlobStoreRepository.snapshotShard` / `doSnapshotShard` (the data-node blob work) and
`SnapshotShardsService` (reacting to statuses and reporting). Notes: `steps/M0-java-notes.md` section 1.

## Owns

Nothing in shared state except the blobs it writes in its own shard container
`indices/<index id>/<shard id>/`, and its local record of one shard snapshot in flight. The component also reads and answers
the `INIT` statuses (the report removes the status of its shard, which is SIP's side of the shared event) and carries two ghosts
(the used-UUID set, for A3, and the overwrite flag, for "never overwrites"). The ghosts are proof aids, not Java state.

## The view from outside

From the master's point of view a shard snapshot is **an `INIT` status followed later by a completion
message**. Everything between (reading the history, choosing and uploading files, writing the generation
blob) is internal. The contract below states the effect of the whole thing at that boundary.

## Events in

- **`INIT` status(snapshot, index, shard, generation)** assigned to this node. `generation` is the
  previous shard generation or `_new` (SIP-G2).
- Abort or node-removal pause for that status (not modelled).

In the component the `INIT` status is not a labelled event: the master adding a status is an environment step (a rely step), because the
framework labels local steps only (`framework.md`, proposals for M5.4).

## Events out

- **`shard_snapshot_result(snapshot, shard, success(new generation) | failure)`**, sent to the master.
  The new generation is chosen by the data node (a fresh UUID, the master has no claim step).

**Alphabet** (`Boundary_Events.thy`). In: `data_node_status` (`Init_shard_snapshot_status snapshot index shard generation`,
`Abort_shard_snapshot_status snapshot index shard`). Out: `shard_snapshot_result` (`Shard_snapshot_result snapshot index shard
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

## The shard clone (M10.1, D124)

`cloneShardSnapshot` is part of this component: the master runs it for a shard of a clone entry (the entry's `clone_source`; the
status `INIT` is published with `Clone_shard_status target source index shard`). Positions `Clone_write_snapshot` (history and
the source's `snap-` blob read, nothing written) and `Clone_write_generation` (target's `snap-` written, new generation blob
not yet), then `Report_result`. Rules `start_shard_clone`, `write_clone_snapshot_blob`, `write_clone_generation_blob`, with
failures that leave an orphan `snap-<target>` or an unreferenced `index-<new generation>` (nothing names them: SH-G3 and the
orphans of D81). No data blob is written or read, and the written generation lists the source's files for the target, so the
shared-blob safety of DC-G6 is the history's (`record_relied_blobs` for the positions). The clone is exclusive with a shard
snapshot of the same shard through the one record slot. SH-G1 to SH-G5 and SH-R1 to SH-R3 hold for the clone positions
(`Shard_Snapshotter_*` and the System_* footprint lemmas).

## Guarantees

- **SH-G1 (success), M7.3.** 'Present' in SH-G1 means complete: a data blob, a shard-level `snap-` blob or a uuid-named generation blob whose write failed may stay partial under its name (JAVA-4); it is not present, the shard does not report success for it, and no generation lists it.
- **SH-G1 (success).** If it reports success with generation `g'` for snapshot `S`, shard `k`: the blob `index-g'` is present and has an
  entry for `S` (keyed by `S`'s name) whose files are exactly `S`'s files; every stored
  file of `S` is present, whether reused from the history or uploaded; the shard-level `snap-S` blob is
  present and names those files (the same files as the entry in `index-g'`); and every file `index-g'` lists is present.
  **Where the other half lives.** That `index-g'` also lists the whole history of `g` (every earlier entry, unchanged) is not
  a statement about the record: the record does not keep `g`'s history after the write, so the component cannot say it. It is
  `shard_generation_invariant` (`shard_snapshots_listed`) of the monolith, a relation between SH's blob and the repository
  data, and belongs to the finalizer's and the root protocol's contracts (FN-G1, RP-G6: the data that lists `g'` is built on the
  safe data, whose shard generations are the ones the statuses handed over, SIP-G2).
- **SH-G2 (confinement).** It writes only inside the container of shard `k`. Every blob it writes has a
  fresh UUID name, except `snap-S`, whose name is derived from `S` (BC name classes). It never writes to a
  blob named in the history, and never overwrites any blob. Its only deletes are of data blobs it uploaded
  itself in this shard snapshot. The report step writes no blob and deletes none: it only sends the result and removes the
  status (the system-level lemma `shard_result_accepted` needs this).
- **SH-G3 (failure).** If it fails, the only blobs it leaves are unreferenced: new data blobs it did not
  delete, a new `index-g'` blob, perhaps `snap-S`. None is in the data of any generation, so none can make
  the repository corrupt. The failure reports no generation the master records: the Java's FAILED status carries the generation the INIT held (`g`, never `g'`)
  and nothing reads it (M9.1, D110, JAVA-1), so the model's failed status carries none (corrected in M9-C: the text said the master was given `g`).
  Modelled (`fail_shard_snapshot`: a failed read of the history, write of `index-g'`, upload, or write of `snap-S`; the record ends with `Shard_snapshot_failure`, no generation recorded, a failed write may leave a complete or a partial blob). The master's `update_shard_snapshot_failed` sets the shard failed and hands the shard on with the generation the INIT held (the Java's FAILED status carries that generation, nothing reads it: D110).
- **SH-G4 (independence).** Instances for different shards touch disjoint containers. Instances that touch
  the same container (two snapshots of one shard, or a zombie and its replacement) write disjoint fresh
  names, except possibly `snap-S` for the *same* snapshot, which A9 covers.
- **SH-G5 (no reads of others).** It reads only `index-g` (history) and nothing else in the repository.
- **SH-G6 (the history half of SH-G1, added after the M4 contract review).** The new generation blob it writes is exactly the
  history it read (the entries of the generation it was given) with one entry added, for `S`'s name, holding `S`'s files:
  nothing in the history is lost and nothing else is added. This is the half of SH-G1 that the component could not state, because the
  record did not keep the history it read. It needs a history ghost in the SH record. It is what the delete needs when it rewrites the
  blob (its absence is the debt DC-R7 and D65 name: `fault-plan.md`), and what the sound shard generation clause at the system layer cites. Not modelled yet; scheduled with the create use case (M6.1).
## Rely conditions

- **SH-R1 (history stays).** From the start until the master accepts its result, the blob `index-g` and every
  data blob that the history lists are present: nothing removes them. Discharged by: SIP-G3 (no delete runs
  while a shard snapshot runs) and DC-G2 (a removal tail, of a finalize or of a delete, never removes a protected blob, and the
  history blobs are in the shard snapshotter's own footprint `shard_protects`). System: `obligation_shard_history_stays`.
- **SH-R2 (serial per shard).** No other shard snapshot of the same shard starts from the same generation
  `g` until this one completes. Discharged by: SIP-G1, SIP-G2.
- **SH-R3 (snapshot id not reused; confinement).** Two parts. (a) The id `S` is not being created, finalized or deleted concurrently by
  another actor, so `snap-S` is written only by this shard snapshot, and a newly published status names a shard with no
  shard-level blob of that snapshot and an intact generation blob. Discharged by: SIP-G9, FN-R3 (A3, JAVA-8; system:
  `obligation_shard_snapshot_statuses`). (b) **Confinement (weakened by D19, D20).** The environment writes no snapshot blob or data blob
  inside a shard container and never overwrites a blob there; it may remove blobs. The one thing it may add is a shard generation blob with a
  fresh (used) UUID that no running shard snapshot reads: the delete writes one when it rewrites a shard. The earlier text
  forbade any new blob in a shard container, which the delete falsifies. System: `obligation_shard_confined`.
- **SH-R4 (whole contents or a clean failure).** Was A9 (atomic reads), restated in M12.2. The shard snapshotter reads blobs it never overwrites (the shard generation blob, a clone's source shard `snap-`); a failed read leaves the shard record where it is. Discharged by: BC-G2 (argument, no theorem).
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

**As modelled (M9.2).** The departure of the node is `abandon_shard_snapshot`, a sub-rule of `fail_shard_snapshot`: the record of the
shard ends at any position (or does not exist yet) with no blob effect, the published status is answered and the master's step is
`update_shard_snapshot_failed` (D116). What the zombie goes on to write is not a step of the model (assumption A19): data blobs and
shard generation blobs under fresh uuids, and `snap-<snapshot>` of its own failed shard snapshot, which no other writer uses because a
terminal status never starts again (`entry_settled`) and which no delete removes, because the failed shard is in no snapshot's data
(`failed_shard_not_claimed`).

## Existing model

**The component** (`Shard_Snapshotter_Contract`, `_Rely`, `_Steps`, `_Writes`, `_Guarantees`; imports data-level theories only). Positions
`Read_history`, `Write_generation`, `Upload_data`, `Report_result`; rules `start_shard_snapshot`, `read_shard_generation_blob`,
`write_generation_blob`, `upload_data_blob`, `write_shard_level_snapshot_blob`, `report_shard_result`. Under the rely `shard_rely`
(conjuncts `rely_shard_history_stays` = SH-R1, `rely_shard_confined`, `rely_shard_snapshot_statuses` = SH-R2 and SH-R3, `rely_shard_fresh` = SH-R5) it proves
`shard_guarantee` in every reachable state (`shard_guarantee_holds`): SH-G1 as `sh_g1_success_blobs` and `shard_result_accepted`,
SH-G2 as `sh_g2_confinement`, SH-G4 (different shards) as `sh_g4_independence`; SH-R1 as a fact about the record is `in_flight_history_present`.
SH-G5 is stated by the rule definitions (one named blob read, `index-<previous>`). SH-G3 is built (`fail_shard_snapshot_guarantee`: the failure keeps `shard_guarantee`, the failed shard's record ends, its status is answered and the blobs it left are unreferenced orphans; `shard_protects_fail`: the footprint shrinks; `fail_shard_snapshot_effect`: the shape of any failure). The same-container half of SH-G4 and the
zombie cases are not modelled. The report removes the status (the monolith's `Shard_init` to `Shard_success`); SIP's side must show the same
transition.

**The monolith** (still the evidence for the system-level theorems): 
`Blob_Store_Repository.thy` (the record `shard_in_flight`, a map keyed by (index, shard), one record per shard of the
snapshot), `Blob_Store_Repository_Snapshot_Shard.thy` (the rules `read_shard_generation`,
`write_shard_generation_blob`, `write_data_blob`, `write_shard_snapshot_blob`), `Snapshot_Shards_Service.thy`
(`start_snapshot_shard`, `report_shard_generation`), and the clauses `shard_snapshot_integrity`,
`shard_record_own_shard` and `in_progress_integrity` (`Integrity_Invariants.thy`), the frame lemma
`System.shard_step_frame`, and the five theories `Shard_Generation_*` (`shard_generation_invariant`, which says the
generation blob lists the files of every recorded shard snapshot and only present data blobs). SH-G1, SH-G2, the
different-shard half of SH-G4 and the order of the writes (generation blob, then data blobs, then `snap-`) are
proved or built into the rules. SH-G3 is proved (the four failures of the shard snapshot keep the guarantee). The same-container half of SH-G4 and every zombie case are not modelled. The model's generation blob has one entry per snapshot, keyed by name
(status.md, SH-G1).

## Open questions

- Answered by M4.1: SH-G1's history half is not SH's (see SH-G1); the report writes no blob (SH-G2).
- The two ghosts and the status reads are in the component's footprint though not in **Owns**. Text fixed; whether the ghosts should
  move into a shared basics record (FN carries the same two) is a framework proposal for M5.4.

- The Java's recovery path when the history blob is missing (not modelled; SH-R1 says it cannot happen).
- Multi-part files and the verification read after upload (not modelled).
- Whether `snap-S` can be written by a zombie *after* the master has deleted `S` (SH-R3, JAVA-5, DC).
- SH-R1 is discharged in M2 only by construction (no delete) and by the finalize cleanup's protected set. A delete must
  keep the history files of an in-flight record out of its removal list (see delete-and-cleanup.md).
- The thread-pool limit on concurrent shard snapshots is not modelled (the shards of one snapshot run in any
  interleaving).

## Assumptions and Java issues this contract depends on (M6-C)

A3 and **JAVA-8** (fresh snapshot ids and blob UUIDs: SH-R3, SH-R5, `rely_shard_fresh`), A9 (SH-R4), A6 (a shard upload is faithful or fails; the failure is SH-G3, modelled), **JAVA-10** and A11 through the delete's commit (SH-R1: an index container a delete drops is never written into again), SH-G6 is modelled since D71 (history ghost, duplicate-name abort).
