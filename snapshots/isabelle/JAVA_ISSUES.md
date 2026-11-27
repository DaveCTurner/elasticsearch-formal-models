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

- Status: candidate
- Property affected: `repository_never_corrupted` for generations a reader could still use.
- Java location: stale-blob selection in `BlobStoreRepository` (the TODO near line 1705 about keeping the previous index generation).
- Trace: none yet. Question: is retaining only the previous generation sufficient when a root write fails ambiguously and a second write follows.
- Why it matters: cleanup could delete blobs still referenced by a generation another cluster, or a stale master, reads.
- Proposed fix: none yet. The model will parameterize the retention window and the proof will report the smallest sufficient value.
- Notes: this may turn out to be a note on the design and not a bug.

### JAVA-4: Completeness of partially written blobs

- Status: candidate
- Property affected: write-before-reference ordering (DESIGN.md sections 6 and 8).
- Java location: data blob uploads in `BlobStoreRepository.snapshotShard` and the blob-container implementations used by each repository type.
- Trace: a `write_blob` fails part-way and leaves a partial blob under its final name. A retry or a later snapshot that deduplicates by name treats it as complete.
- Why it matters: a snapshot could reference a truncated data blob and fail on restore.
- Proposed fix: none yet. The model treats a blob as complete only once its writer has been told the write succeeded.
- Notes: depends on which repository types can produce partial blobs. Possibly confined to the file-system repository.
