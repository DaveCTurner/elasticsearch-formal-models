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

- Status: not an issue (maintainer's reasoning, to be confirmed by the proof at M3 and M5)
- Property affected: `repository_never_corrupted` for generations a reader could still use.
- Java location: stale-blob selection in `BlobStoreRepository` (the TODO about keeping the previous index generation).
- Question: is retaining only the previous generation sufficient when a root write fails ambiguously and a second write follows.
- Resolution: it does not need to be sufficient, and the model does not have a retention window. A master reading a stale root can only go on to read a deleted blob if the blob belongs to a deleted snapshot, and we do not require those reads to succeed. Otherwise the stale master is in the middle of a write operation that will ultimately fail because it is no longer the master. Other masters do not touch shard generation blobs, and every other blob stays in place until no snapshot references it. So an old root blob is not needed for safety.
- Model consequence: no retention parameter. The delete proof (README section 6, M3) must establish exactly this argument: a delete removes only blobs referenced by no snapshot in the latest generation (see DESIGN.md sections 10 and 16). If the proof cannot, this entry reopens.
- Notes: whether the Java keeps the previous root generation is an implementation detail the model does not need.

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
- Is it necessary for the model? Not for M1 to M4: with a reliable store and no failover, `pending == generation` whenever no operation is in flight, and the model computes the pending generation from cluster state inside the task, so the cached-metadata question does not arise. It is necessary from M5, which introduces ambiguous root writes and zombie masters: without the resolution step `no_lost_updates` and the remote reader theorem are false. The model therefore encodes the fixed behaviour from M5 as a rule that runs before any write when `pending > generation`, in a hypothesis group `fix_java_6` (CONVENTIONS.md section 4). It uses `list_blobs_by_prefix` on the root, so it is a user of the listing guarantee of A8 (DESIGN.md section 11).
- Notes: the initial reading of this entry (the cached `metadata.pendingGeneration()` at line 3093) is subsumed. The issue is open upstream, so the theorems carry this dependency until it is fixed.

### JAVA-7: Atomic reads of overwritable blobs

- Status: candidate, needs a Java change (maintainer's requirement). The model assumes the fixed behaviour.
- Property affected: `created_snapshot_restorable` and every read of a blob whose name is derived from a snapshot id (README section 3, assumption A9, JAVA-5).
- Background: a single overwrite is atomic, and a single read does not see the effect of an overwrite. But the cloud repository input streams resume a read that fails part-way, from the offset where it stopped. If the blob was overwritten between the two attempts, the result is a mixture of two versions.
- Java location (pinned commit): `common/blobstore/RetryingInputStream.java` resumes by calling `blobStoreServices.getInputStream(currentStream.getVersion(), start + offset, end)` in `openStreamWithRetry` (about line 125). A version mismatch throws `BlobVersionMismatchException` (about line 140), so the stream already refuses to resume on a changed blob, where the repository type supplies a version (S3, GCS and Azure have `RetryingInputStream` subclasses). The metadata readers (`ChecksumBlobStoreFormat.read`, line 125, which calls `blobContainer.readBlob(purpose, blobName)`) rely on that.
- Not yet checked: which repository types give a version on resume (the file-system and any other container may not), whether every resuming read of an overwritable blob goes through a version-checked path, and what happens on a mismatch: the read fails today. The requirement is that a read of a small overwritable blob is an *atomic read*: it returns one version's whole content, restarted from scratch if it fails part-way (including after a version mismatch).
- Resolution: introduce an atomic-read operation and use it for every read of a small, overwritable blob (the root `snap-` and `meta-`, the shard-level `snap-`, and any per-index `meta-` blob named after a snapshot id). Large blobs, the data blobs `__<uuid>`, keep resuming their reads and must never be overwritten. Restarting a read from scratch is acceptable only for small blobs.
- Model consequence: DESIGN.md section 4 defines two read operations. `read_blob_atomic` returns the content of one version (one step) or fails. `read_blob_resumable` is used only for blobs that are never overwritten. The model must prove that every blob read resumably is never overwritten (an invariant, since generated names are write-once), and that the rules read overwritable blobs only atomically. The theorems depend on this Java change (hypothesis group `fix_java_7`).
- Notes: a mismatch on resume that fails the read, instead of restarting it, is safe but makes a restore fail when it races a rare overwrite. Restarting makes it succeed.
