# Delete and cleanup (DC)

Status: modelled for the happy path (M6: `System_Delete_Safety`, `System_Sound_History` are evidence for DC-G1, DC-G2, DC-G4 to DC-G6 and discharge DC-R7): the snapshot delete (M5.1), the removal tails (M5.2) and the finalize cleanup are primary components, composed with the others in the system (`System_*`), where every rely row of this contract is discharged (status.md). Failure outcomes: the failed finalize and delete writes (M7.1) and the partial bulk delete of the tails (M7.2, `removal_abandon`). The repository cleanup operation is modelled as a list-fixing step of the removal tails (M10.2, D126: `repository_cleanup_list`, with the abstractions listed there). DC-G7 against an outside reader is M8. Subsystem layer. Per-row status: [status.md](status.md).

## Java

`BlobStoreRepository.deleteSnapshots` (the delete), `cleanupOldMetadata` (finalize's cleanup tail), `cleanup`
(the repository cleanup operation) and their helpers `cleanupUnlinkedRootAndIndicesBlobs`,
`cleanupUnlinkedShardLevelBlobs`, `staleRootBlobs`. Notes: `steps/M0-java-notes.md` section 2, and the
`runWithUniqueShardMetadataNaming` path of `deleteSnapshots`.

## Owns

The removal of blobs, and the rewriting of shard generation blobs (new names) that a delete does before it
publishes. It owns no cluster-state field except through SIP.

## The view from outside

An operation that removes a set of snapshots (or only stale blobs), reports **complete when the new root is
committed**, and **then** removes the blobs that nothing references. The removal is a tail that outlives the
report and runs from a list fixed earlier.

## Events in

- **`delete_start(snapshots, expected generation)`** (SIP, exclusive of other work, SIP-G3).
- **`cleanup_list(blobs)`** from the finalizer at its commit step (FN-G5).
- **`repository_cleanup_start`** (SIP-G4).

## Events out

- **`delete_done`**, reported after the new root is committed (the commit task also sets the master's safe generation and re-bases the entries, one joint
  step with RP's commit; the delete entry is removed after the response by a later task) and before the removals run (the Java calls
  `l.onResponse(newRepositoryData)` before `cleanupUnlinkedRootAndIndicesBlobs` and
  `cleanupUnlinkedShardLevelBlobs`).
- Removal tasks, one blob per step in any order, that only log failure. A bulk delete that fails part way has removed any subset of the blobs it was given (`Blob_Container`: `Delete_failed`); the task logs it and stops (`BlobStoreRepository.cleanupUnlinkedShardLevelBlobs`, `cleanupUnlinkedRootAndIndicesBlobs` catch the exception and do not retry), so the rest of its list is leaked (D81, D102): the record forgets the abandoned blobs and containers (`removal_abandon`).

**Alphabet** (`Boundary_Events.thy`). In: `delete_request` (`Delete_start snapshots expected_generation`). Out:
`delete_response` (`Delete_done generation shard_generations` | `Delete_failed`; `Delete_done` carries the new safe generation and the shard generations of the new data, as the Java's response carries the new repository data). `Delete_failed` is in the type and is not taken in the happy
path; after the root write it is possibly ambiguous, as for a failed finalize. Towards RP it uses `root_write_request`
and `root_write_result` (see RP). The cleanup list that the finalizer emits is the in event `cleanup_request` (`Cleanup_list blobs`). The repository cleanup start has no boundary type: the SIP events `Cleanup_repository` and `Cleanup_done` are local to the master, and the cleanup's list reaches the tails through `repository_cleanup_list` as a `Delete_list_received`.

## Internal steps of a delete

Compute the new data without the snapshots and the new shard generation blobs. Write the new shard generation
blobs (new names, without the removed snapshots; the sets of files that only they used drop out). Publish the
new data through RP. Report done. Remove, in parallel, the root and index blobs and the shard-level blobs that
the old data referenced and the new data does not.

## Guarantees

- **DC-G1 (removal set).** Every blob a removal task deletes is not referenced by the data of the safe
  generation after the new root is committed, and was not referenced by any in-flight operation's data when the
  list was fixed. The list is computed from the old and new data, locally, and is not recomputed later.
- **DC-G2 (protection).** A blob that is **protected** is never removed: the safe generation's root blob, every
  blob referenced by the safe data, every blob an in-flight finalize's or delete's data references, the generation
  blobs, history files and data blobs that in-flight shard snapshots read, the blobs of the closure of every running
  restore, and the blobs of every published shard snapshot status. A removal task (finalize tail or delete tail) never
  removes a protected blob, and a blob that a tail still has to remove never becomes protected (the rely, discharged by
  the live set).
  **The protected set is a system-layer clause owned by DC** (cut point accepted after the M2 review). It spans shard
  records, shard statuses and the finalize record, so it belongs to no single subsystem. SH and FN each name what they
  add to it (shard-snapshotter.md, finalizer.md), and DC states the whole set.
  **M5-C (text corrected).** The monolith's `protected_blobs` covered only the kinds the finalize cleanup removes (root and
  shard generation blobs). The system's protected set is `system_protected` (`System_Views`, D14): the union of the
  components' `protects` footprints (shard snapshotter, root protocol, finalizer, delete, restore) and the blobs of the published
  shard snapshot statuses. It covers data and `snap-` blobs, which several snapshots share. The guarantee is the clause
  `removal_unprotected` of the removal tails, proved in every reachable state by `system_guarantee_holds_unconditional`.
- **DC-G3 (completion before removal).** The report of completion happens before the removals, and the
  removals are not undone by anything later. Later operations may start while removals are pending, and are
  safe because of DC-G2.
- **DC-G4 and a partial blob (M7.3).** A failed write of a rewritten shard generation blob may leave a partial blob under its fresh uuid; the delete is abandoned (DC-G3), the blob is an orphan and no data references it. The removal tails remove a partial blob if a listing finds it in a dropped container (`stored_blobs`).
- **DC-G3, DC-G4 for a failed removal (M7.2).** A failed or partial removal removes only blobs of its own list, never a protected one (DC-G2), and removes them only by taking them out of the store; what it did not remove stays and is never removed by this tail again (an orphan). A record ends when its work is done or abandoned.
- **DC-G4 (publish before removal).** No removal of a blob that the old data referenced starts before the new
  root, without the deleted snapshots, is committed. If the publish fails (possibly ambiguously), nothing is
  removed; removal waits for the next successful root write, which may be another master's.
- **DC-G5 (all or nothing).** After a delete of a snapshot has started, in every readable generation the
  snapshot is either fully restorable or absent from the root data. No other snapshot is affected.
- **DC-G6 (shared blobs).** A data blob referenced by several snapshots is removed only if no remaining snapshot
  references it and it is not listed by the new latest shard generation blob. Index metadata blobs are shared by
  snapshots with identical metadata (`index_meta_data_generations`) and obey the same rule. **Index containers
  (M5-C, D38, D39):** a container dropped whole is the container of an index that the new data of the delete does not
  name and that no operation can name again: every index of `dropping` (the containers of a delete that has committed
  and of every removal record not yet finished) is not a live index and was minted (clause L3, `dropping_containers`).
  This holds because the delete's commit excludes from its drop list every index id that `SnapshotsInProgress` mentions
  at that moment (`preserved = entry_indices`, assumption A11, JAVA-10), a later create resolves against the data at the
  safe generation or mints a fresh id (A3, JAVA-12), and a reported finalize or delete names no index (D34).
- **DC-G7 (no retention window; exercised and proved in M8.1: `System_Remote_Reader.lives_on_step`, `reader_read_removed_root`).** No old root generation needs to be kept for safety (JAVA-3). A reader that
  reads a stale root only fails on blobs of snapshots that were deleted, which it is not owed, or is a writer that
  will fail because it is not master. Other masters never touch shard generation blobs.

## Rely conditions

- **DC-R1 (nothing running).** No shard snapshot, finalize or other delete runs on the repository while a
  delete reaches its removal and during the delete's own shard generation rewrite. Discharged by: SIP-G3
  (a delete executes only when there is no entry, and entries added meanwhile have every shard queued,
  `executing_queued`), SIP-G4. A finalize's cleanup tail and an earlier delete's tail can still run.
- **DC-R2 (publication).** The new root is committed when RP reports done, atomically. Discharged by: RP-G4.
- **DC-R3 (restores).** No restore reads a snapshot being deleted, and a restore in progress is not left without
  its blobs. Discharged by: SIP-G7. The finalize cleanup is separate: it removes kinds a restore never reads
  (RS-G3).
- **DC-R4 (snapshot id not reused).** A snapshot id whose derived-name blobs (`snap-S`, `meta-S`) are in a
  fixed removal list is not recreated before the list is exhausted. Discharged by: FN-R3, which is **not
  discharged across sessions**. This is the retry hazard of #167743: a retried create with the same id lands
  after the delete, writes `snap-S` and the removal then deletes it. Open obligation.
- **DC-R5 (blob container).** Deleting an absent blob is a no-op. Discharged by: BC-G4.
- **DC-R6 (uuid freshness).** A3.
- **DC-R7 (the data read has a sound shard history, added after M5.1).** For each snapshot in the data the delete reads, the shard
  generation blob of each of its shards has an entry that includes the files of that snapshot's shard-level `snap-` blob. The delete
  component takes this as a guard on its start rule. Discharged by: SH-G6 together with FN-G1 (the blob written for a snapshot is
  the history plus an entry with its files, and the data keeps earlier snapshots with their shard generations), and by DC-G5 for an
  earlier delete (the rewritten blob lists exactly the remaining entries). **M5-C:** it is *not* discharged at the system layer: the guard
  `delete_data_sound` of the delete's start stands for a system clause (`link_history_sound`) that no `System_*` theory states. It
  excludes no step of the model's own writers, but it is an assumption in the shape of a guard. To be proved with SH-G6 (M6.1, M6.2: `fault-plan.md`).

## Assumptions and Java issues this contract depends on (M5-C)

A3 for UUIDs, snapshot ids and **index ids** (DC-R4, DC-R6), **JAVA-8** (DC-R4: the retried create of #167743), **A11 with JAVA-10** (the delete's commit preserves every index id the entries name; L3) and **JAVA-12** (the create reads the current safe data), A9 (BC-G2, reads), JAVA-3 (no
retention window, DC-G7; confirmed by the delete proof only against the master), **JAVA-9** (RS-R5: the restore's guard), **JAVA-11** (a delete through an ABA failover: DC-G4 and DC-G5 must hold for it, M11). DC-R7's guard (`delete_data_sound`) is undischarged (status.md).

## Independence

A removal commutes with every operation that does not read or write the blob it removes. The finalize cleanup
tail, a delete's removals and a repository cleanup may delete the same blob: deleting an absent blob is a
no-op (BC-G4), so their lists need not be disjoint.

## Faults and zombies

A partial bulk delete is a subset of the removal set (BC), harmless. An ambiguous publish defers the removal
(DC-G4). A zombie master's removal list is stale: its blobs were unreferenced when fixed and, for generated
names, cannot become referenced (fresh UUIDs), but derived names can (DC-R4).

## Existing model

The finalize cleanup is built: `Blob_Store_Repository.thy` (the record `cleanup_in_flight`),
`Blob_Store_Repository_Finalize.thy` (`delete_old_metadata_blob`, and the list fixed at `set_safe_generation` in
`Blob_Store_Repository_Write_Index_Gen.thy`), `Blob_Container.thy` (`delete_blobs_ignoring_if_not_exists`),
`Repository_Data_Cleanup.thy` (`cleanup_old_metadata_blobs`, `restore_read_blob`, `cleanup_blob`,
`restore_read_blob_not_cleanup_blob`, `store_keeps_read_blobs`) and the `Protection_*` theories (clauses
`cleanup_blobs_removable` and `cleanup_blobs_superseded`, DC-G1, DC-G2). DC-G1 and DC-G2 are proved for it. DC-G3 is how
the record is built: the list is fixed in the commit step and the deletes run later, one blob per step in any order.
DC-G7 holds as written but only against the master, which reads the safe generation: it is exercised by no reader
until the remote reader (M8). The snapshot delete and DC-G4 to DC-G6 are built (below); the repository cleanup operation is built (M10.2, below: `repository_cleanup_list`; DC-G1 `repository_cleanup_list_unreferenced`, DC-G2 `repository_cleanup_containers_unprotected`).
The cleanup list is not a bulk call: a failed or partial bulk delete is not modelled.

**The delete component** (M5.1: `Repository_Data_Remove`, `Delete_Snapshots_Contract`, `_Rely`, `_Steps`, `_Writes`, `_Guarantees`; imports data-level theories only).
Positions `List_root_blobs`, `Read_old_data`, `List_index_containers`, `Rewrite_shards` (per shard: `Shard_to_list`, `Shard_listed`, `Shard_read`,
`Shard_rewritten`), `Await_publication`, `Report_deleted`, `Emit_removal_list`. Events: `Delete_start` in, `Write_index_gen` out, `Published` in,
`Delete_done generation shard_generations` out, `Delete_cleanup_list blobs containers` out (a new boundary type: the index containers are dropped whole,
by index). Rely `delete_rely`: `rely_delete_expected_stays`, `rely_delete_references_stay`, `rely_delete_blobs_write_once`, `rely_delete_fresh`. The delete
writes only shard generation blobs with fresh UUIDs and removes nothing (`delete_step_store`). Proved in every reachable state (`delete_guarantee_holds`):
DC-G4, DC-G5 and the list of DC-G1 and DC-G6 (see status.md). The delete takes as a guard of its start that the data of the expected generation has unique
snapshot names and a sound history (`history_sound`: the shard generation blob has, for each snapshot the data records for the shard, an entry that includes the
files of the snapshot's `snap-` blob). That is the system-level sound shard generation clause (D7), proved by no component yet.

**In the system** (M5.5, M5.6, M5-AC; `doc/system-digest.md`). The delete and the tails are two of the seven components of `System_State`. The commit of a delete is the joint step `root_publish_delete` (Root, Delete and SIP: the register's commit, the master's re-basing of entries and deletes and the safe generation, one cluster-state task, D68); the delete entry is removed by the later step `delete_report`. The protected set `system_protected` instantiates the tails' parameter. DC-R1 to DC-R6 are theorems of `System_Discharge`, `System_Listed_Blobs`, `System_Closure` and `System_Removal_Obligations`.

**The removal tails component** (M5.2: `Removal_Tails_Contract`, `_Rely`, `_Steps`, `_Guarantees`; imports data-level theories only). Local state: the removal records (several at once: the list as received,
fixed, and the blobs and containers still to do) and a ghost of the lists received. Shared state: the blob store and an opaque view. The **protected set is a parameter** of the locale `removal_tails`
(`protected_blobs`, a function of the shared state), instantiated by the composition. Rules: receive a finalize list (`Cleanup_list`) or a delete list (`Delete_cleanup_list`), remove one blob, list one container
(the container drop is a listing effect followed by removals of what was found), finish a record. No events out. Rely `removal_rely`: `rely_removal_listed_blobs_unprotected`,
`rely_removal_container_blobs_unprotected`, `rely_removal_containers_unwritten`; the parameter is assumed to shrink when blobs are removed. Proved in every reachable state (`removal_guarantee_holds`): DC-G1 (local), DC-G2
(against the parameter), DC-G3 and the independence of overlapping records (DC-G6, local), and that a record's list never changes. The delete's failed write (DC-G3, a failed shard generation write or `Publish_failed`) is proved for the component in `Delete_Snapshots_Faults` (layered, not in `system_step`). Not modelled: failed or retried removals, tails across a master change, DC-G7 (phase F).

## Open questions

- **Decided for M5.1:** the delete rewrites a shard only if a removed snapshot recorded it; the Java rewrites every shard below the shard count, which for a shard no
  removed snapshot covers writes an identical blob. The shard-state identifier is still not modelled.
- The removal tails must take the list as the delete emits it: blobs one by one, index containers whole (they list when they run, so the tail also needs index ids
  not to be reused, A3 for index ids).

- The exact lists of `cleanupUnlinkedRootAndIndicesBlobs` and `cleanupUnlinkedShardLevelBlobs`, and how a
  shard generation blob is rewritten when only some snapshots are removed.
- **Decided: the shard generation blob is per-snapshot, keyed by snapshot *name*, as in the Java.** It is a list of
  entries, one per snapshot of the shard, each with the snapshot's name, its data files and a shard-state
  identifier (`new SnapshotFiles(snapshotId.getName(), indexCommitPointFiles, ...)`, `BlobStoreRepository` line 3683
  at the pinned commit; clone uses `withClone(source.getName(), target.getName())`). **Done in M3.1:** the model represents snapshot names
  (`snapshot_name_of`, unique in the data of a generation: `repository_data_consistent`) and the blob is a map from name to
  file set (`shard_snapshot_files`, `with_added_snapshot`, `listed_files`), with the lower bound per snapshot
  (`shard_snapshots_listed`, an inclusion; nothing needed equality) and `shard_names_recorded` bounding the names. What remains
  for the delete (M5): a removal counterpart of `with_added_snapshot`, `shard_names_recorded` restated for a rewritten blob,
  and the shard-state identifier (not modelled).
- DC-R4 across sessions.
- The old finalize cleanup deletes roots from `max(expected - 1, 0, new - 1000)` to `new - 1`, which normally is just the
  previous root. The 1000 window is the Java's, and the model keeps it. JAVA-3 (no retention window needed for safety)
  was extended by M2.4 and needs the remote reader to be a real claim (DC-G7).
- The overlap of two cleanup records (the next finalize's list may name blobs of the one still pending) is safe because
  deleting an absent blob is a no-op (BC-G4). The protected set was shown to cover it only for the two kinds.
- A finalize's cleanup tail abandoned by a master change (MT-G3) leaves obsolete blobs forever. Not a safety matter.

## Faults (M7.1)

The shard generation write may fail (`delete_write_shard_generation_failed`) and the root's answer may be `Publish_failed` (`delete_receive_publish_failed`); the position ends (DC-G3, `dc_g3_failed_delete_ends`) and the written generation blobs are orphans (leaked, D81). A failed publish is the joint `root_fail_answer_delete` (D93): the delete's new data joins `system_unresolved` and the master's `finish_delete_failed` keeps the delete's ids and starts queued shards from the unchanged data. While the delete runs, `link_delete_retained` and `link_delete_unheld` (D101) say that its fresh shard generations are used, hold the retained listing and are named by no entry; if the delete's root blob landed and is adopted (Q3, accepted leak), the data of the delete becomes the data at the safe generation without the delete having reported done.

## M7.4: a removal tail that outlives its master

The tail is the one operation that survives the removal of its deletion entry, so it is the one a deposed master still runs after the new master has started operations. DC-G2 holds because every step is checked against the protected set of the state it runs in (`zombie_removal_removes_only_unprotected`), and the list was fixed from data differences (L3, K2, K3).

M7.4 (D105): the removal tails skip `inflight_blobs` (the references of a root write reported failed that may still land); DC-G2 holds for them through `root_protects`.

## The repository cleanup operation (M10.2)

Java: `TransportCleanupRepositoryAction.cleanupRepo` and `BlobStoreRepository.cleanup` (`steps/M10-2-java-notes.md`). The entry (SIP-G4) excludes snapshots, clones, deletes and other cleanups. The operation lists the root and the index containers, reads the data at the safe generation, writes the same data under the next generation (JAVA-6 resolves a pending generation first and the write then fails, so nothing is deleted), and then removes the stale root blobs and drops the containers the data does not name. **Model** (`System_Steps.repository_cleanup_list`): the list is fixed when the entry is open, the finalize and the delete are at rest, no root write is in flight and `pending = generation`; the tails remove it (a partial bulk delete is `removal_abandon`). **DC-G1:** the list is unreferenced by the data it read (`repository_cleanup_list_unreferenced`). **DC-G2:** no tail removes a protected blob (`removal_unprotected`); the containers of the list hold no protected blob (`repository_cleanup_containers_unprotected`). Abstractions: the identity rewrite of the root, containers of held indices kept, the entry may end before the tails finish, no temp blobs (D126).

**OPEN-1 closed.** That the list never names the `snap-S` or `meta-S` of a snapshot S that a running restore reads is a theorem: `System_Restore_Safety.link_restore_snapshot_in_data` (a running restore's snapshot is in the data at the safe generation) and `System_Headline.repository_cleanup_list_keeps_restore_snapshot_blobs` (the list holds only snapshots absent from that data). The guard of `removal_create_record` is no longer what carries it. DC-G1 and DC-G2 are stated for the finalize and delete tails above; the cleanup's own statements are the theorems named here. Late blobs of a departed node (A19) are in no footprint, so the cleanup may collect them where they sit under an unnamed container; this is not a DC-G2 violation.
