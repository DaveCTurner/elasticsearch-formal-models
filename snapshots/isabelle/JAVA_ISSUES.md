# Java issues found or suspected while modelling

Entries here are places where the Elasticsearch snapshot code may break a
safety property the Isabelle proofs target. The workflow is in section 4 of
[CONVENTIONS.md](CONVENTIONS.md). The proofs assume every entry below is fixed. The
model encodes the fixed behaviour. The unfixed behaviour is described by
the entry's trace and is not kept as a separate model.

Nothing below is a confirmed bug yet. The entries marked *candidate* are
questions raised while reading the code for the plan. Each is settled when the milestone that exercises it arrives (README section 6)
as confirmed, model artefact, or not an issue, and this file must be updated
at that point.

Elasticsearch commit examined: `305a80f1d289cbe341f93bd2719ffbc873b6b5ce` (2026-11-27, branch `reviews/2026/11/27/lkts/fix_166034`; snapshot code identical to `main` at `0fe71f7576f302c7f66259efcbbf91cc71c7f7f0`).

## Status values

- **candidate**: suspected from reading, no trace yet.
- **trace found**: a concrete model trace exists, Java not yet checked.
- **confirmed**: trace checked against the Java (reading or a test).
- **model artefact**: the model was too permissive. No Java bug. Kept here as a note, then closed.
- **not an issue**: investigated, code is safe for a reason recorded below.
- **filed**: reported upstream, with the link.
- **fixed upstream**: with the commit. The proofs then no longer depend on it.

## Template

```
### JAVA-<number>: <short title>

- Status: <status>
- Property affected: <which headline theorem or invariant>
- Java location: <file, method, lines>
- Trace: <minimal sequence of model steps, in model rule names, that violates the property>
- Why it matters: <what an operator would see: unrestorable snapshot, missing blob, ...>
- Proposed fix: <what behaviour the model assumes instead>
- Model: <theory and the `fix_java_<number>` hypothesis>
- Notes: <evidence, test, upstream link>
```

## Candidates

### JAVA-1: Shard generation recorded after a failed shard snapshot

- Status: candidate
- Property affected: DESIGN.md section 8, property 2 (a failure during one snapshot must not break another snapshot).
- Java location: `SnapshotsServiceUtils` failure paths ("node left the cluster during snapshot", "shard is unassigned") build a `FAILED` `ShardSnapshotStatus` with `shardStatus.generation()`, and `SnapshotShardsService.notifyUnsuccessfulSnapshotShard`.
- Trace: a data node writes a new shard `index-<shard generation>` blob, then is disconnected before reporting. The master records `FAILED` carrying the previous generation. The question is whether any path can instead record the unacknowledged generation, or fail to carry the previous one forward into the next snapshot of that shard.
- Why it matters: a later snapshot would build on a shard generation that does not match what the repository root references.
- Proposed fix: none yet. The model assumes the last acknowledged generation is carried forward.
- Notes: verify what generation the failed status holds in every path, including the aborted-while-paused case.

### JAVA-2: Late status from a replaced or disconnected data node

- Status: candidate
- Property affected: DESIGN.md section 8, property 3.
- Java location: update processing in `SnapshotsService` around the "out-of-order status update" handling (about line 1790).
- Trace: a shard goes `PAUSED_FOR_NODE_REMOVAL`, is resumed on a second node, and a delayed success report arrives from the first node while the second is active.
- Why it matters: the master could accept a result for a shard snapshot that the cluster state says another node owns.
- Proposed fix: none yet. The model accepts a report only from the node the cluster state currently names for that shard. The existing check only rejects updates for shards that are already complete.
- Notes: determine whether the node id or a shard-snapshot identity is compared on the update path.

### JAVA-3: Retention of the previous root generation

- Status: not an issue (maintainer's reasoning, to be confirmed by the proof at M5 and M7)
- Property affected: `repository_never_corrupted` for generations a reader could still use.
- Java location: stale-blob selection in `BlobStoreRepository` (the TODO about keeping the previous index generation).
- Question: is retaining only the previous generation sufficient when a root write fails ambiguously and a second write follows.
- Resolution: it does not need to be sufficient, and the model does not have a retention window. A master reading a stale root can only go on to read a deleted blob if the blob belongs to a deleted snapshot, and we do not require those reads to succeed. Otherwise the stale master is in the middle of a write operation that will ultimately fail because it is no longer the master. Other masters do not touch shard generation blobs, and every other blob stays in place until no snapshot references it. So an old root blob is not needed for safety.
- Model consequence: no retention parameter. The delete proof (README section 6, M5) must establish exactly this argument: a delete removes only blobs referenced by no snapshot in the latest generation (see DESIGN.md sections 10 and 16). If the proof cannot, this entry reopens.
- Notes: whether the Java keeps the previous root generation is an implementation detail the model does not need.
- Note: finalize itself removes the obsolete shard generation blobs, and the previous root generation, after the new root is written. Those blobs are unreferenced by every snapshot in the latest generation, so this is consistent with the argument, and the proof must cover this removal as well as a delete's.
- Checked at the finalize cleanup: `Protection_Invariants.thy` proves that no blob of a pending cleanup (previous root generations, obsolete shard generation blobs) is the safe generation's root, referenced by the data of the safe generation or by the data a finalize is writing, or named by a shard snapshot record or a snapshot in progress. No retention window was needed, and nothing in the proof needed more than the maintainer's argument. The proof relies on shard generation UUIDs being fresh (a new snapshot's generation differs from every UUID a cleanup lists) and on the safe generation only growing.

### JAVA-4: Completeness of partially written blobs

- Status: candidate
- Property affected: write-before-reference ordering (DESIGN.md sections 6 and 8).
- Java location: data blob uploads in `BlobStoreRepository.snapshotShard` and the blob-container implementations used by each repository type.
- Trace: a `write_blob` fails part-way and leaves a partial blob under its final name. A retry or a later snapshot that deduplicates by name treats it as complete.
- Why it matters: a snapshot could reference a truncated data blob and fail on restore.
- Proposed fix: none yet. The model treats a blob as complete only once its writer has been told the write succeeded.
- Notes: depends on which repository types can produce partial blobs. Possibly confined to the file-system repository.

### JAVA-5: Overwriting writes of blobs named after the snapshot id

- Status: not an issue under assumption A9 (maintainer's decision)
- Property affected: `created_snapshot_restorable`, content identity for blobs whose names come from a snapshot id (README section 3).
- Java location: `ChecksumBlobStoreFormat.write` (lines 356-366) passes `failIfAlreadyExists=false, atomic=false`. It writes root `meta-<snapshot uuid>.dat` and `snap-<snapshot uuid>.dat` in `BlobStoreRepository.finalizeSnapshot` (about 2005-2102) and the shard-level `snap-<snapshot uuid>.dat` in `doSnapshotShard` (about 3799). The comment at 1991-1994 relies on tolerating a second finalizer.
- Trace: an old master (zombie) and the new master both finalize the same snapshot. Each writes `meta-<snapshot uuid>.dat` with the cluster metadata it saw, to the same name. A generation already committed by one of them references the blob, and a reader sees the other's content.
- Resolution: overwriting writes must be atomic, so a reader sees either the old content or the new, never a torn blob. It is acceptable for a stale write to land: it still captures a valid copy of the index and cluster metadata, because the metadata was captured after the snapshot became ready to finalize. The change can be observable (two restores of the same index may see different metadata). That is accepted.
- Model consequence: assumption A9 (README section 5). For blobs with names derived from a snapshot id, a referenced blob may be replaced, but only by a valid capture for the same snapshot. The model keeps their content abstract and requires only presence, so `restorable` is unaffected. "Referenced blobs never change content" holds for generated names only (data blobs, shard generation blobs, `index-<generation>`). A9 does not cover JAVA-4 (a partial blob under a freshly generated name) and does not cover the retry hazard of DESIGN.md section 17.
- Notes: whether every supported repository type gives atomic overwrites is not checked here.

### JAVA-6: Root generation resolved before writes

- Status: confirmed upstream (https://github.com/elastic/elasticsearch/issues/165731, reproduced there by `BlobStoreRepositoryTests.testWriteAfterIndeterminateRootBlobWriteFailure`)
- Property affected: `no_lost_updates`, `remote_observed_snapshot_restorable`, each root generation claimed by at most one actor (DESIGN.md section 6), `index_blobs_write_once`.
- Java location: `BlobStoreRepository.writeIndexGen`. Line 3093, `final long nextPendingGen = metadata.pendingGeneration() + 1;`, reads the repository object's cached metadata inside a task that otherwise reads `currentState`. More importantly the first step only logs when `pendingGeneration > generation` (the "Trying to write new repository data over unfinished write" message) and `ensureSafeGenerationExists` checks only `index-<generation>`, so a later write builds on the safe generation's `RepositoryData` over a possibly existing `index-<generation + 1>`.
- Trace: a write of `index-<g+1>` reports failure but lands (an ambiguous write, or a master failover part-way through). Safe generation stays `g`, pending is `g+1`. A reader of another cluster observes `index-<g+1>` and its snapshot. The next write builds on `g` and writes `index-<g+2>` without that snapshot, so the snapshot the other cluster saw is lost.
- Why it matters: another cluster that observed a snapshot can no longer restore it, although it was never deleted.
- Proposed fix (from the issue): before any write, when `pending > safe`, resolve the root generation. List the root for the set of generations having a blob. Take the greatest, check it lies in `[safe, pending]`, read it and make it the safe generation. While safe < pending, copy the `RepositoryData` for generation `safe` to `safe + 1` with `failIfAlreadyExists`, advancing safe each time, restarting on a conflict. Generations above pending, or other inconsistencies, mean corruption and block writes. Other failures abort the waiting write.
- Is it necessary for the model? Today the model reads the pending generation from the cluster state inside the task, which is the fixed behaviour: with a reliable store and no failover `pending == generation` whenever no operation is in flight, and a finalize or a delete expects the safe generation (`link_expected_safe`, `link_root_data`, FN-R2, DC-R2). So the theorems of the model's steps depend on JAVA-6 as an assumption of the model, not as a hypothesis (there is no locale hypothesis group, D66). It becomes necessary as a rule once ambiguous root writes and zombie masters exist (M7): without the resolution step, which runs before any write when `pending > generation` and uses `list_blobs_by_prefix` on the root (a user of the listing guarantee of A8, DESIGN.md section 11), `no_lost_updates` and the remote reader theorem are false.
- Notes: the initial reading of this entry (the cached `metadata.pendingGeneration()` at line 3093) is subsumed. The issue is open upstream, so the theorems carry this dependency until it is fixed.

### JAVA-7: Work lost in a full-cluster restart

- Status: candidate (the maintainer suspects genuine bugs). **Deliberately not modelled until a much later milestone.**
- Property affected: `repository_never_corrupted`, `created_snapshot_restorable`, `no_lost_updates`, absence of reads of removed blobs, and the orphan-only claim for abandoned work.
- Java location: not yet read. The full-cluster restart keeps `RepositoryMetadata` in the persistent cluster state and loses the ephemeral in-progress work queues (`SnapshotsInProgress`, `SnapshotDeletionsInProgress`, `RepositoryCleanupInProgress`, `RestoreInProgress`). It can only happen when a new master is elected, so the code is in the new-master path of `SnapshotsService` and in `BlobStoreRepository` (`initializeRepoGenerationTracking`, `writeIndexGen`).
- Trace: none yet. Shapes to examine: a restart with `pending_generation > generation` (an ambiguous root write was in flight, JAVA-6); a delete whose new root was committed but whose removal list was pending, so its unreferenced blobs are never removed; a finalize whose root landed but whose entry is lost; a restore in use that no longer blocks a delete; `repositoryStateId` of queued operations lost; a snapshot create retried by a client after the restart (the #167743 shape).
- Why it matters: a published snapshot could become unrestorable, a generation could be lost, or in-use protection could vanish.
- Proposed fix: none yet.
- Model: contracts `doc/contracts/cluster-state.md` (CS-G5) and `doc/contracts/master-takeover.md` (MT-G6). The model's step for it replaces the queues with empty ones in a single step and keeps the metadata and blobs.
- Notes: the maintainer asked that this not be modelled until much later, so that the rest of the model exists first.

### JAVA-8: Stale create retry with the same snapshot UUID

- Status: confirmed by the maintainer's review of https://github.com/elastic/elasticsearch/pull/167743. **The model assumes the fixed behaviour:** the snapshot UUID is generated afresh each time the create task executes, as it was before #110216. The theorems depend on this Java change.
- Property affected: `created_snapshot_restorable`, `repository_never_corrupted` (a snapshot present in the data whose root `snap-<uuid>.dat` blob is gone), DESIGN.md section 17, contracts FN-R3, DC-R4, SH-R3, MT-G4.
- Java location (pinned commit): `SnapshotsService.createSnapshot` (line 324) builds `new SnapshotId(snapshotName, request.uuid())` at line 336, so the UUID comes from the request and is fixed before the cluster-state task runs. The task is `createSnapshot(task, taskContext, state, snapshotsInProgress)` (about line 2119). Before #110216 the UUID was generated when the task ran. Compare the clone path, which still does `new SnapshotId(snapshotName, UUIDs.randomBase64UUID())` (line 446).
- Trace: a create fails with `FailedToCommitClusterStateException` although the new master accepted the state containing the entry. A retry with the same UUID is issued. Before the retry lands the snapshot is created, finalized and **deleted**. The delete's cleanup holds a fixed list that includes the derived-name blob `snap-<uuid>.dat` (and `meta-<uuid>.dat`). The retried create then writes `snap-<uuid>.dat` for the same id, and the earlier delete's cleanup removes it as unreferenced. The snapshot is in the data of the safe generation but its root blob is missing. The maintainer notes a narrow version of this exists even without #167743, through the `FailedToCommitClusterStateException` retry, and that #167743 would make it much easier to trigger.
- Why it matters: repository corruption. A snapshot in `repository_data` is unrestorable.
- Proposed fix (the maintainer's): generate the UUID when the `CreateSnapshotTask` runs, not up front, so a retry gets a new id. The cost is the one #110216 addressed: a retry after an ambiguous commit can meet the name-in-use check against the entry the earlier execution left, and fail with a name conflict. That is not a safety problem and is accepted.
- Model consequence: a snapshot id is fresh at each execution of the create task (encoded in the system as `system_created`, a guard of the create rule `sip_alone`; there is no locale hypothesis group any more, D66). A retried create gets a new id and does not reuse the derived-name blobs of an earlier one, so the derived names `snap-<uuid>.dat` and `meta-<uuid>.dat` are collision-free (A3). The retry may still fail on the snapshot *name*, which the model does not represent. Contracts FN-R3, DC-R4, SH-R3 and MT-G4 are discharged by this assumption.
- Notes: this is a Java change the theorems depend on, alongside JAVA-6.

### JAVA-9: A restore can fail when a delete races its reads

- Status: genuine issue (maintainer), reported upstream: https://github.com/elastic/elasticsearch/issues/167976. Found by M5.3 (decision D17), first recorded as a benign observation; the model's restore guard (D42) now assumes it fixed.
- Property affected: RS-G2 (reads succeed) as stated for an in-use snapshot; no safety property.
- Java location: `RestoreService.restoreSnapshot` reads the repository data and the snapshot's blobs on the master before `RestoreInProgress` is set in cluster state. The in-use marker therefore does not cover the master's reads (see `steps/M5-3-report.md`).
- Trace: a restore of snapshot `S` starts and the master reads. A delete of `S` is started before `RestoreInProgress` is set (a delete only checks the marker), publishes a new root without `S`, and its tail removes `S`'s blobs. The restore's later reads find a blob missing and the restore fails.
- Why it matters: the repository is not corrupted, and a failed restore is the permitted outcome of "restorable until a delete of it starts" (README section 4). But it fails in the wrong way (maintainer): the restore has already created the shards, whose recoveries then fail, leaving the cluster in `red` health. It should fail before those shards are created.
- Proposed fix: setting the marker before the reads closes the window; independently, the restore should fail before any shard is created (for instance by checking, in the cluster-state task that sets the marker, that the data it resolved is still the current safe data).
- Model consequence: the restore component sets the in-use marker at its start (as the contract says), so it does not model this window. The system layer guards the restore start (`restore_starts_safe`, D42): a new restore holds the data of the master's safe generation at that step, which is what a fix in the style of the create's (JAVA-12: the data must match the repository metadata when the cluster-state task sets the marker) would give. The guard hides the failure outcome from the model, so the theorems depend on this fix. A phase-F step could model the failure outcome.
- Notes: not investigated beyond reading.

### JAVA-10: A create can reuse the index id of a container that a delete is about to drop

- Status: trace found (M5.7, by reading the Java at the pinned commit; not run). Reported upstream: https://github.com/elastic/elasticsearch/issues/167974, confirmed by the user (an Elasticsearch maintainer) and by a bot comment on the issue
- Property affected: DC-G2 and DC-G6 (a tail removes only unprotected blobs, and only blobs no operation still needs), hence `created_snapshot_restorable` and `repository_never_corrupted`; the removal rely conjuncts `rely_removal_container_blobs_unprotected` and `rely_removal_containers_unwritten`; A3 for index ids (D13).
- Java location (pinned commit): `SnapshotsService.createSnapshot`, `SnapshotsService.java:2236-2244`, resolves the index ids of the new snapshot with `RepositoryData.resolveNewIndices` (`RepositoryData.java:584-598`): an index whose name is in the repository data **of the safe generation** keeps its id, whether or not a delete that is running is about to remove it. `SnapshotsServiceUtils.shards` (line 999) only queues the shards while a delete executes (`readyToExecute`, line 1014). The delete drops a container by id from the data **it computed**: `BlobStoreRepository.java:1644-1664` takes `newRepositoryData.getIndices()` as the surviving ids and calls `BlobContainer.delete` on every other container of `originalIndexContainers`, with no look at in-flight snapshots.
- Trace: index `I` is in the data of generation `g` only through snapshot `S1`. (1) A delete of `S1` starts; it reads `g`. (2) A create of `S2` of the same index runs while the delete executes; `I` is in the data of `g`, so `S2` gets the existing id `I`; its shards are queued. (3) The delete commits `g+1` without `I`, reports done (the master removes the delete entry, and `S2`'s shards start), and hands its tail the list of containers to drop, `I` among them (SIP-G10: nothing waits for the tail). (4) The shard snapshot of `S2` writes `snap-S2.dat`, a shard generation blob and data blobs into `indices/I/<shard>/`; the finalize of `S2` writes `indices/I/meta-S2.dat` and puts `I` back into the data. (5) The tail lists `indices/I/` and deletes what it finds, including `S2`'s blobs, which are protected by the shard snapshot's footprint. Model steps: `create_snapshot`, `begin_delete_snapshots`, delete run to `Delete_done`, `delete_list`, `shard_alone` (write into `I`), `removal_alone` (`removal_list_container`, `removal_remove_blob`). The model reaches (2) because the create rule only checks the snapshot name against the entries.
- Why it matters: a snapshot whose blobs are removed under it: `S2` is in the data of a later generation with a missing blob (unrestorable snapshot, or a failed finalize), and for a snapshot of the same index running in other shards the loss of its shard generation blob.
- Proposed fix: an index id that a delete in flight is going to remove must not be reused: the create resolves such an index as new (a fresh id). The fix cannot be on the delete side (maintainer, M5.7 review): the drop process has no way to validate that no conflicting create-snapshot operation exists, so only the create can avoid the race.
- Model (superseded by the chosen fix below; M5-C): the assumption is named A11 in `README.md`. A3 for snapshot ids is `system_created`. The create-side guard of M5.8 (`delete_dropped_indices`, `removal_dropped_indices`) was removed by D39. **Current encoding:** the delete's commit event carries `preserved = entry_indices` and the delete's drop list excludes those indices (`delete_removals`); the create's guard is `create_indices_ok` (an id of the safe data, of an entry, or never minted); the clause `dropping_containers` (L3) is proved on that basis.
- M5.6: the guard of A11 covers the whole interval in which a delete is executing, including the interval between the master's start of the delete (its entry is STARTED) and the delete's request: a create in that interval also resolves its index ids against the safe data (`started_delete_dropped_indices`, D35). The Java comment on the fix applies to the create as a whole: reuse an index id only if it stays live.
- M5.6 (checked at the pinned working tree, files under `server/src/main/java/org/elasticsearch/snapshots/`): the interval between the start of a delete and its execution **exists**. The delete entry is added in one cluster-state task, `SnapshotDeletionStartBatcher.Executor.execute` (`SnapshotDeletionStartBatcher.java:518-650`; the entry is created `STARTED` when no snapshot is writing and no delete is running, lines 630-650, and the task sets `triggerRepositoryDataWriteTask`). The delete runs only after that state is published: the batch completion calls `ensureRepositoryDataWriteTaskRunning` (`SnapshotsService.java:2766-2772`), which calls `runNextRepositoryDataWriteTask`; that reads the safe `RepositoryData` (`getSafeRepositoryData`, line 2790s) and starts `beginDeleteSnapshots` (lines 989-1011, `deleteSnapshots(snapshotIds, repositoryData.getGenId(), ...)`) asynchronously. A create is a separate cluster-state task that resolves its index ids in `createSnapshot` (`SnapshotsService.java:2236-2244`, `resolveNewIndices`) against the repository data it holds; a create task can therefore run between the two points, with the `STARTED` entry already in the cluster state (its shards are queued, `SnapshotsServiceUtils.shards` line 999-1014, so the create is accepted). The model's guard now covers that interval (`started_delete_dropped_indices`, D35).
- M5.6 fix wording: the minimal condition is "while the cluster state has a `STARTED` delete entry for the repository, an index whose id the delete will drop is resolved as new". The simplest Java form, which needs only the cluster state, is to resolve an index as new (fresh id) whenever the repository has **any** delete entry in the cluster state, started or waiting: this is conservative (it gives a new id to indices that would stay) and also covers a waiting delete, which later starts with the data of its time. A waiting delete does not need it for safety in the model, because the delete only starts once no snapshot is writing, and an entry created in the meantime then finalizes into the data before the delete reads it.
- Notes: M5.2 recorded A3 for index ids as confirmed by `resolveNewIndices` for the case "the index name has left the data". That is the right argument after the delete committed, but not for a create that resolved its ids before. Not investigated beyond reading, and the shard-queueing code might delay the shard writes behind the tail in practice (the tail is not ordered after the delete's report in the model, nor in the code read).

- Correction (M5.6, D36, from an Elasticsearch maintainer): the interval described above between the master starting a delete and the delete receiving its request is **not** open to creates. The start of the delete runs on the master-service thread at the end of the cluster-state update that starts it, and a create needs the master-service thread to compute its ids, so a create cannot run between the two. The window of JAVA-10 is from the delete's asynchronous read of the repository data to its commit, as in the trace above; the "any delete entry" wording of the fix is not needed for the interval. The M5.6 note above about the interval and about `started_delete_dropped_indices` (D35) is superseded.

- Alternative fix (maintainer, M5.6; a delete-side fix): re-check the cluster state during the `RepositoryData` write in the middle of the delete, and **preserve** every index id mentioned in `SnapshotsInProgress` at that moment, meaning remove it from the set of containers to be dropped. The write runs as a cluster-state task, so the check is atomic with respect to creates (which need the master-service thread). This leaks the objects under those paths (accepted). A create that reused the index id before the commit is covered because its entry mentions the id at the commit; a create after the commit resolves against the new data, which no longer holds the index, and gets a fresh id. This supersedes the remark above that the fix cannot be on the delete side: that holds for the drop tail, which cannot see creates, but not for the commit task. The two fixes differ in the traces they allow (the create-side fix forbids the reuse, this one allows it and keeps the containers). To check when modelling it: the model's create rule would need `resolveNewIndices` against the safe data (it currently carries arbitrary ids with the A11 guard), and the interval between the register commit and the master's update of the safe generation (the model has them as two steps).
- Assumption on creates (maintainer): the create resolves its index ids against the safe `RepositoryData` at the time its cluster-state task runs. The Java may not guarantee this today (the create reads the data before its task); if so that is a separate bug, not part of JAVA-10, to be recorded when confirmed. The delete-side fix depends on this assumption.
- Chosen fix (D38, maintainer): this delete-side fix is the one the model assumes. The maintainer prefers it and sees problems with checking at create time. A11 is rewritten accordingly. The earlier create-side proposal above is kept as history.

### JAVA-11: A delete can carry on through a loss and regain of mastership (not an issue)

- Status: **not an issue** (maintainer: intentional). Recorded because the model's takeover proof must establish why it is safe. Not modelled before M11.
- Observation (maintainer): a node can start a delete as master, lose and regain mastership during its long computation (A, then B, then A), and the delete's `writeIndexGen` write then succeeds, because the check is "I am master" and not "I am master in the same term". This is intended: the delete carries on through the ABA failover.
- Why it is safe, as the proof has to show (M11): the delete is identified by its entry in the cluster state, which survives B's term. While the entry exists, creates handled by B are treated as in the single-master case: their shards are queued (`SnapshotsServiceUtils.shards`), and the delete's commit (JAVA-10's fix: it preserves the index ids the entries name) reads the cluster state, which B sees. The commit's expected-generation check covers the other operations. So a delete that continues through an ABA failover is not distinguishable, for creates and finalizes, from one that ran uninterrupted. The model obligation is that the delete's guarantees (DC-G4, DC-G5) hold for a delete whose master identity changed and returned during its run, with its entry as the only link.
- Not claimed: that the expected-generation check alone suffices (the earlier candidate trace relied on that). The argument is the entry, as above. If M11 cannot prove it, return to the Java.

### JAVA-12: The RepositoryData a create (or other consistent update) uses is not checked against the RepositoryMetadata

- Status: candidate, maintainer confirms it is a genuine issue (M5.6, from a reading of the Java at a local checkout `0fe71f7576f3`; not run, not yet reported upstream)
- Property affected: the assumption that a create resolves its index ids against the safe `RepositoryData` current when its cluster-state task runs (README A11, the JAVA-10 delete-side fix depends on it), hence DC-G2 and DC-G6 and `created_snapshot_restorable`.
- Java location: `SnapshotsService.submitCreateSnapshotTask` (captures `repository.getMetadata()`, then `repository.getRepositoryData(...)`) and `SnapshotTaskExecutor.execute` (runs the task if `Objects.equals(task.initialRepositoryMetadata, repoMeta)`, otherwise resubmits); the same pattern in `SnapshotsService.executeConsistentStateUpdate`. `BlobStoreRepository.getRepositoryData` and `updateState` supply the data and the generation. Detail in `steps/M5-6-create-data-version.md`.
- Gap: nothing checks that `repositoryData.getGenId()` equals the generation of the captured `RepositoryMetadata`. The guarantee that they agree rests on `latestKnownRepoGen` being derived from the same metadata. Two ways it fails: (a) `BlobStoreRepository.updateState` assigns `metadata` and, a few lines later, `latestKnownRepoGen`; a create on another thread between them captures the new metadata and loads the old generation's data, and the equality check at execution then passes, so the create resolves against data one commit behind; (b) in `bestEffortConsistency` (unclean start, read-only, unknown generation) the data is found by listing root blobs and can be a written-but-uncommitted generation, with no comparison against the metadata. **Case (b) is the JAVA-6 problem** (maintainer): the root of the fix is to establish a satisfactory committed baseline `RepositoryData` before doing anything (resolve the root generation, `safe == pending`); once JAVA-6's fix is in, (b) cannot arise, so it is not a separate defect. Only case (a), the in-memory ordering race, is JAVA-12 proper.
- Why it matters: a create resolving index ids against stale data can reuse an id whose index a delete has already committed away (the JAVA-10 shape, past the delete-side filter's guarantee), or miss an index added by a finalize.
- Scope note: JAVA-12 is case (a). Case (b) is covered by JAVA-6's fix (a committed baseline before any operation).
- Proposed fix (maintainer): check that the `RepositoryData` matches the `RepositoryMetadata` (the data's generation equals the metadata's generation) before the task is submitted or executed, and retry or resubmit if not.
- Model: A11's assumption that the create reads the current safe data is exactly the property this fix establishes. Nothing in the model changes; the status of the assumption is now "a Java change" (as for JAVA-6 and JAVA-8).

### JAVA-13: A restore can start on data that an ambiguously failed delete has already superseded, and a later delete then drops an index under it

- Status: candidate, found by the model in M7.1 (not run against the Java, not reported upstream, not confirmed by the maintainers). Related to JAVA-6 and Q1 to Q3 in `doc/questions-for-maintainer.md` (Q4).
- Property affected: the in-use rule (RS-G2: the blobs of a snapshot being restored are not removed), `delete_is_all_or_nothing`, `created_snapshot_restorable` for a snapshot with a running restore.
- Java location: `RestoreService.restoreSnapshot` (reads the safe repository data when it starts), `BlobStoreRepository.writeIndexGen` and the JAVA-6 resolution (the next write adopts the greatest written generation in `[safe, pending]`), the delete's failure path in `SnapshotsService` (a delete whose write landed but reported failure is dropped from the cluster state), the in-use check in `SnapshotDeletionStartBatcher` (a snapshot with a restore is not a delete target; blobs shared with other snapshots are not checked).
- Trace: (1) a delete of snapshot `s` fails ambiguously: its new root `index-N+1` landed (without `s`) but the failure was reported, so the master drops the deletion and the safe generation stays `N`. (2) A restore of `s` starts: it reads the safe data (generation `N`, which still contains `s`) and sets `RestoreInProgress` (s is not a delete target any more). (3) The next root write resolves the generation (JAVA-6): it adopts `index-N+1`, the delete's data, which lacks `s`. (4) A later delete of the last other snapshot `t` of an index `I` that `s` uses removes `I` from the data and, at its tail, drops the container of `I` (it is the delete's own removal list; `s` is not a snapshot of the data any more, so nothing protects its blobs in `I`); the running restore of `s` then reads blobs that are gone. The restore fails (the red-health effect of JAVA-9) or, if the failure is not detected, restores a damaged shard.
- Why it matters: a restore of a snapshot that was deleted by an ambiguous delete reads blobs that a later delete removes. The repository is not corrupted (the data of every readable generation stays intact) but a running restore can fail, and the in-use rule does not hold for blobs the restore needs.
- Proposed fix (the model assumes the first): a restore must not start while a root blob above the safe generation exists (`pending = safe`: resolve the root generation first, as every write now does), or the delete that adopts must not remove blobs reachable from a running restore.
- Model: named assumption A13 (README section 5): `restore_starts_safe` also requires `pending = generation` (no unresolved root). Without it `link_restore_rows` is false after the adoption.

### JAVA-14: The snapshot name is checked when a create starts and not when it finalizes, so two snapshots of one name can reach the repository data after an ambiguous finalize

- Status: candidate, found by the model in M7.1 and checked against the Java by reading (not run, not reported upstream, not confirmed by the maintainers). Related to JAVA-6 and Q1, Q3, Q5 in `doc/questions-for-maintainer.md`.
- Property affected: unique snapshot names in the repository data (`inj_on snapshot_name_of (snapshots data)`, used by `delete_data_sound`); a delete by name; `created_snapshot_restorable` is not affected (each snapshot stays restorable).
- Java location (checkout `0fe71f7576f3`): `SnapshotsServiceUtils.ensureSnapshotNameAvailableInRepo` (line 133) is called from `SnapshotsService.createSnapshot` (lines 457 and 2132), against the `RepositoryData` captured with the create task and the entries of `SnapshotsInProgress` (`ensureSnapshotNameNotRunning`, line 96). `RepositoryData.addSnapshot` (line 351) is idempotent by snapshot UUID only (line 358) and checks no name. Nothing in the finalize path rechecks the name against the data it is about to extend.
- Trace: (1) a create of name `N` finalizes; its root write lands but reports failure (an ambiguous write), the finalize fails and the entry is removed; the safe generation stays `g`. (2) A second create of name `N` is admitted: `N` is not in the safe data and no entry has it. (3) The next root write resolves the generation (JAVA-6) and adopts the first create's root, whose data contains `N`. The second create's entry is re-based onto the adopted generation. (4) The second create finalizes: `addSnapshot` adds its snapshot (a different UUID) to the data that already contains the first `N`. The data holds two snapshots named `N`.
- Why it matters: a repository with two snapshots of one name: deleting or restoring by name is ambiguous (the Java resolves a name to the snapshot ids that match it), and the model's `delete_data_sound` fails. Not a loss of data.
- Proposed fix: check the name against the data when the finalize builds the new data (fail the finalize if a snapshot of that name exists), or make the create refuse a name that an unresolved root may adopt.
- Model: assumption A14 (README section 5): `create_name_ok` also refuses the name of a snapshot in `system_unresolved` (the data of a root blob above the safe generation). Candidate fix on the Java side is the second proposal above.

### JAVA-15: A root generation number can be re-created with different content after its blob was removed, so a remote reader can read data that its listing did not show

- Status: candidate, found by the model in M8.1 (not run against the Java, not reported upstream, not confirmed by the maintainers). Related to JAVA-4 (late and partial writes), JAVA-6, JAVA-3 (no retention window) and Q7 in `doc/questions-for-maintainer.md`. Only on object stores whose clients can complete a request after reporting it failed (cloud containers, M7.4); the file-system container is not affected.
- Property affected: RR-G2 (a snapshot the remote reader observed stays restorable), the write-once property of root generation names as seen by an outside reader (`index_blobs_write_once` is a property of what the writing cluster does and holds in the model).
- Java location: `BlobStoreRepository.writeIndexGen` (the create-if-absent write of `index-<generation>`), the JAVA-6 resolution (copy-forward of the safe data to every generation in `(safe, pending]` with `failIfAlreadyExists`), the cleanup of old root generations after a successful write, and `getRepositoryData` of a read-only repository (best-effort mode: lists the root and takes the highest `index-<generation>`).
- Trace: (1) a write of `index-g` (a failed finalize's data, which includes a snapshot `S2`) times out and is reported failed; the request is still in flight. (2) The next write resolves the generation (JAVA-6): the write has not landed, so it copies the safe data forward to `index-g` and adopts it. (3) A remote reader lists the root, takes the highest `index-g` and (4) a later successful write's cleanup removes `index-g`. (5) The failed write now lands: create-if-absent finds `index-g` absent and creates it with `S2`'s data, which was never committed and whose blobs were never kept. (6) The reader reads `index-g`: it gets `S2`'s data, not the safe data its listing showed. A restore of `S2` fails (the blobs are gone) or, if the blobs remain, restores a never-committed snapshot.
- Why it matters: an outside reader can observe a snapshot that is in no committed generation. The writing cluster's own theorems are not affected (a root below the safe generation is never adopted).
- Proposed fix: none designed. Candidates: do not remove an old root blob that an in-flight write may re-create (keep the roots), or a reader checks the data it reads against the commit it listed.
- Model: assumption A18 (README section 5): the reader's read finds the data its listing showed, or fails. Alternatives: restate the theorem for a read atomic with the listing, or forbid a late landing below the safe generation.

