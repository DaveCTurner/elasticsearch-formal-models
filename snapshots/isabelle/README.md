# Snapshots in Isabelle/HOL: plan

This directory will hold an Isabelle/HOL model of the Elasticsearch snapshot
state machine, with machine-checked proofs of its key safety properties. This
file is the plan. No theories exist yet. It records what we will model, what we
will prove, in what order, and how we will check that the model matches the
code.

The Java under study is in `server/src/main/java/org/elasticsearch/`:

| Area | Classes |
| --- | --- |
| Repository layout and root-blob protocol | `repositories/blobstore/BlobStoreRepository.java` and its `package-info.java`, which is the best prose spec |
| Repository contents | `repositories/RepositoryData`, `ShardGenerations`, `ShardGeneration`, `IndexMetaDataGenerations`, `IndexId` |
| Snapshot lifecycle and concurrency rules | `snapshots/SnapshotsService`, `SnapshotShardsService`, `InFlightShardSnapshotStates`, and `snapshots/package-info.java` |
| Cluster-state fields | `cluster/SnapshotsInProgress`, `SnapshotDeletionsInProgress`, `RepositoryCleanupInProgress`, `cluster/metadata/RepositoryMetadata` |
| Restore | `snapshots/RestoreService`, `FileRestoreContext` |

Record the Elasticsearch commit we compare against in this file's header once
work starts, as `ZenWithTerms/isabelle/README.md` does.

## Naming conventions

- **Names follow the Java.** A model type, function or field carries the Java
  concept's name in Isabelle's `snake_case` (or `Camel_Case` for theories and
  types): `repository_data`, `shard_generations`, `index_id`, `snapshot_id`,
  `snapshot_info`, `repository_metadata` with fields `generation` and
  `pending_generation`, `snapshots_in_progress`, `snapshot_deletions_in_progress`,
  `repository_cleanup_in_progress`. Operations are named after the methods they
  model: `write_index_gen`, `finalize_snapshot`, `snapshot_shard`,
  `delete_snapshots`, `clone_snapshot`, `cleanup`, `ensure_safe_generation_exists`,
  `mark_repo_corrupted`. Blob-store operations are named after `BlobContainer`:
  `read_blob`, `write_blob`, `write_blob_atomic`,
  `delete_blobs_ignoring_if_not_exists`, `list_blobs_by_prefix`, `blob_exists`.
- **Deliberate deviations are noted.** If a model name differs from the Java
  name (for example because Isabelle already uses it), the traceability table
  in section 8 says so.
- **No single-character variables.** Use `repository_data`, `snapshot_id`,
  `index_id`, `shard_id`, `generation`, `blob_name`, `blob_store`, `state`,
  and so on. This includes the prose below: the root blob is written as
  `index-<generation>`, never `index-N`.

## 1. Goals

Prove, for all executions of the model under the stated assumptions:

1. **Repository integrity.** The repository is never corrupted (defined in
   section 3).
2. **Snapshot restorability.** Every snapshot that was successfully created is
   restorable from the moment its creation is acknowledged until a delete of
   that snapshot is started. No other operation can break it.
3. **Delete and cleanup safety.** Delete, clone and cleanup remove only data
   that nothing live references. This holds even when a snapshot is writing at
   the same time, and even after a master failover (the old master's late writes and the new
   master's resumption of its operations).
4. **Write-once root blobs.** No `index-<generation>` blob is ever overwritten,
   so a stale master cannot clobber a newer one.

Non-goals:

- Liveness (every snapshot eventually finishes). This is a possible later phase.
- Lucene-level correctness of what a shard snapshot contains.
- Authorization, throttling, metrics, and the read path of searchable
  snapshots (only their "snapshot in use" protection is modelled, see 4.7).
- Legacy numeric shard generations and the pre-`index-<generation>` repository
  formats. Mixed-version operation of *supported* formats is in scope (4.9).
- Space reclamation. Orphan blobs left by failed shards or ambiguous writes
  are only required not to hurt safety. We do not prove they are eventually
  cleaned up.
- Whether a restore *succeeds*, as opposed to being readable (section 3).
- Cluster coordination. Cluster-state updates are assumed to behave sensibly
  (section 4.2). There is no existing snapshot model in this repository to
  build on, and this one does not depend on the coordination models either.

## 2. Modelling approach

A labelled transition system, proved with inductive invariants, in the style of
`ZenWithTerms/isabelle-simple`:

- A `datatype` or `record` for the global state.
- An `inductive` step relation, one rule per atomic action.
- An `inductive reachable` predicate, or equivalently executions as sequences.
- Safety proved by showing an invariant holds initially and is preserved by
  every rule, then deriving the headline theorems from it.

Before proving any candidate invariant we run Nitpick and Quickcheck on it
against the step relation. Most wrong invariants die in seconds that way. That
is much cheaper than discovering the flaw mid-proof.

HOL-Library (finite maps and sets) is enough. No AFP dependency is planned.

## 3. What "corrupted" and "restorable" mean

These must be written down as Isabelle definitions first. Everything else
depends on them. The package documentation gives the structure.

**Repository layout.** A blob store is a map from path to immutable content.
The paths are:

- Root: `index-<generation>`, `index.latest`, `snap-<snapshot uuid>.dat`,
  `meta-<snapshot uuid>.dat`.
- Per index and shard, under `indices/<index id>/<shard id>/`:
  - `index-<shard generation>`
  - `snap-<snapshot uuid>.dat`
  - data blobs `__<uuid>`
- Per index, under `indices/<index id>/`: `meta-<identifier>.dat`.

**Reference graph.** The root blob `index-<generation>` holds a
`repository_data`. It names:

- the snapshots (`snapshot_id`) and their indices (`index_id`);
- the `shard_generations`;
- the `index_meta_data_generations`.

The graph then continues:

- A shard generation blob (`BlobStoreIndexShardSnapshots`) lists the shard
  snapshots and their data blobs.
- The shard-level `snap-<snapshot uuid>.dat` (`BlobStoreIndexShardSnapshot`)
  lists data blobs.
- The root `snap-` and `meta-` blobs hang off the snapshot id.

`reachable_blobs repository_data` is the closure of this graph.

**Definitions to formalise:**

- `intact blob_store generation` holds when `index-<generation>` exists,
  parses, and `reachable_blobs` of its contents are all present in
  `blob_store`.
- `restorable blob_store generation snapshot_id` holds when `snapshot_id` is in
  the `repository_data` of `index-<generation>`, and for each of its indices
  and shards that completed successfully, the shard generation, the shard
  `snap-` blob and every referenced data blob are present. The metadata blobs
  for the snapshot are present too. A `PARTIAL` snapshot is restorable for its
  successful shards only. Failed shards are recorded as failed
  (`snapshot_shard_failure`) and are never claimed restorable.
- **Corrupted** means that some `intact` obligation fails for a generation a
  reader could use. The generations are the safe generation (the
  `generation` field of `repository_metadata`), and any written but not yet
  committed pending one, which another cluster may read. Operationally this
  is the state in which `ensure_safe_generation_exists` and `mark_repo_corrupted`
  fire (`BlobStoreRepository.java` around lines 2823-2900 and 3330-3350, which
  set `RepositoryData.CORRUPTED_REPO_GEN`). We will prove those code paths are
  unreachable when the environment assumptions hold. They are a fault
  detector, not a normal outcome.
- **Content identity.** Blob names are fresh UUIDs, so we model file content as
  a function of the name. We prove "write once": no live blob is ever rewritten
  with different content. This is what lets "the blob exists" stand for "the
  restored bytes are the snapshotted bytes".
- **Scope of "restorable".** It is a statement about the repository's blobs:
  everything a restore must read is present and was written by the snapshot.
  It does not say that a restore *succeeds*. Version compatibility,
  snapshots marked incompatible, metadata transformation on restore
  (`IndexMetadataRestoreTransformer`) and allocation of the restored shards
  are outside it. Every statement of the theorem in the README must repeat
  this caveat.

## 4. Model layers

This section describes the model as it will stand when complete. It is **not**
the build order (section 7 is). The final model must read as a model of the
production system and carry no trace of how it was reached. Three rules
enforce that. Only the *end state* has to be clean: intermediate models are
allowed to be simpler than the final one.

1. **Theories are the production system's components, not features.** The
   theory structure is fixed by section 10 and mirrors the Java
   (`BlobContainer`, `RepositoryData`, cluster state, `BlobStoreRepository`,
   `SnapshotShardsService`, `SnapshotsService`, `RestoreService`,
   `RepositoriesService`). No theory is named after a feature or a milestone,
   and none is added to bolt a feature on. A new feature is new rules, fields
   and invariant clauses *inside* the theory of the component that owns it.
2. **Types are refined as needed.** We do not try to get the types right up
   front. The first models use the simplest state that carries the rules (for
   example the state of a single repository, with no format version or node
   set), and a milestone adds a field, a component or a type parameter when a
   rule needs it. The change is made in place and rewrites the earlier rules
   and proofs that touch it, so the result is the type that would have been
   written had it been known. The one constraint is that a refinement
   replaces the earlier form and never wraps it: no adapter layers, no
   "simple" and "full" versions side by side.
3. **Refine in place.** Each milestone edits the existing theories: it adds
   rules, strengthens the invariant and rewrites proofs as needed. Theorem
   statements are stated at M1 and do not change shape. Git tags mark
   milestones, and history is the only record of the intermediate models. No
   phase flags, no special-case single-repository versions of a rule, no
   comments about milestones remain in the theories. A milestone is not done
   until the theories read as if they had been written in one go.

### 4.0 Boundaries between theories

`SnapshotsService` (master side) and `BlobStoreRepository` both take part in
updating `RepositoryData`, so the line between `Snapshots_Service.thy` and
`Blob_Store_Repository.thy` needs care. The model is one transition system with
one invariant over all rules, so the split affects grouping and traceability,
not soundness. Three decisions keep it clean:

1. **Pure `RepositoryData` transformations live in `Repository_Data.thy`.**
   Adding a snapshot, removing snapshots and updating shard generations are
   pure functions in the Java (`RepositoryData.addSnapshot`, `removeSnapshots`,
   and the shard-generation updates), with no effects, so they belong to
   neither the service nor the repository.
2. **The boundary is the Java `Repository` interface.** The service decides
   what runs and updates cluster state. It calls `finalizeSnapshot`,
   `deleteSnapshots`, `cloneShardSnapshot` and `cleanup`, and handles their
   completion. The repository runs each as a sequence of effects. Model each
   in-flight operation as an explicit record with a position in its sequence.
   A service rule starts it, repository rules advance it one effect at a time,
   and a service rule consumes its completion. This record is also where a
   zombie master's pending effects live.
3. **The Java file is the tie-break.** A rule belongs to the class that
   contains the code. `BlobStoreRepository.writeIndexGen` updates
   `RepositoryMetadata` in cluster state itself, so those steps are repository
   rules even though they touch cluster state.

If the split proves awkward at M3 or M4, merging the two theories is cheap
because theories are refined in place.

### 4.0.1 Composition: how the components form one state machine

The global state machine is built from actors and shared objects, in the style
of a concurrent program with explicit program counters.

- **Shared objects.** The blob container (4.1) and the cluster-state register
  (4.2) are global. Each offers a small interface of operations. A step may
  change a shared object only through that interface, so properties of the
  object (write-once blobs, compare-and-set, the pending-generation
  discipline) are proved once at the interface and every actor relies on them.
- **Actors.** Masters (as sessions), data nodes and remote readers each have
  local state. The relevant local state is a set of **in-flight operation
  records**, each with a position in the operation's sequence of effects (see
  4.0, decision 2). Operations that the Java runs in parallel, such as a
  delete's root and index cleanup alongside its shard-level cleanup, hold a
  set of outstanding sub-tasks and each step consumes one of them in any
  order.
- **One effect per step.** A global step is "one actor takes one local step".
  A local step may perform at most one effect on a shared object, with an
  outcome chosen nondeterministically from: took effect; failed without
  effect; took effect but reported failure. All other actors stutter, which
  function update (`state(actor := local')`) gives as the frame condition by
  construction. Process-internal subdivisions, such as the phases of a delete,
  are positions of its record.
- **Asynchrony comes from interleaving.** A zombie's write landing late is the
  zombie taking its next step late. A stale read is a value read into local
  state earlier and used later. A node's stale view of cluster state is a view
  index into the sequence of states (A2). No separate network is needed for
  these.
- **A small network only where the Java really has messages.** Shard status
  updates from data nodes to the master, and re-delivered create requests, can
  be delayed, duplicated or lost. They are modelled as a set of pending
  messages that the receiving rule consumes, which is what the late-report
  rules of 4.4.1 and the retry of 8.2 need.
- **Invariants.** Local invariants of an actor are proved against its own
  steps, relying on the shared-object interfaces. Only clauses that span
  components (the protection invariant of 4.6, the scheduling exclusions) need
  the whole system. They quantify over all in-flight records, including those
  of dead sessions.
- **Multiple repositories** (4.8) key the shared objects and records by
  `project_repo` using the same mechanism.

The composition style touches every rule, so it is fixed at M1 in its minimal
form (one shared-object interface, one in-flight record) and then extended in
place.

#### Step granularity

Step size affects both fidelity and cost, so it is decided by a rule and
recorded, not by taste.

**The test.** An action needs its own step only if another actor's step can
land just before it, or just after it, and change what it observes or depends
on. Purely local computation (diffing files, computing the new
`repository_data`) cannot be interfered with and merges into the neighbouring
effect. The default is therefore **one shared-object effect per step**: the
finest granularity that adds no purely local steps.

**Why not coarser.** Merging steps hides bugs. The retry hazard of 8.2 exists
only because a cleanup computes its list in one step and deletes in a later
one. A coarser model would prove its theorems and make that bug
unrepresentable.

**Why not finer.** Extra steps add interleavings the Java cannot produce, and
cost proof effort and Nitpick time.

**Decisions:**

1. **Cluster-state tasks are atomic, and nothing around them is.** A task
   submitted to the master service runs `execute(currentState)` atomically, so
   it is one step: read, compute and write. When the Java reads
   `clusterService.state()` and later submits a task that assumes what it saw,
   that is two steps with a possibly stale value in between. The boundary
   comes from the Java's real atomicity, not from the model.
2. **Blob reads are effects.** A read can fail or find the blob gone, and it
   does not commute with a delete. Reads of write-once blobs commute with
   writes, but not with deletes.
3. **Bulk operations are per-blob steps.** A bulk delete is a sequence of
   single-blob deletes in arbitrary order that may stop part-way. Parallel
   sub-tasks (the delete cleanup, per-shard writes) each take one step.
4. **A partial write is one step with an outcome** (complete, failed with no
   effect, or a partial blob left behind) until a scenario needs a reader to
   see a write in progress, at which point it is split into begin and finish.
   In the protocol a blob is referenced only after its write completes, so one
   step should suffice at first.
5. **Below the effect level, nothing is modelled.** Thread-pool scheduling,
   reference counting and other implementation machinery are assumed to work.

**Record and revisit.** The traceability table (section 8) carries one line
per step giving the Java reason for its atomicity ("master-service task",
"separate thread-pool task", "local, merged into the following write"). If
proofs get heavy, add commutation lemmas (a fresh-name write commutes with any
other actor's step) to justify merging steps, and only then. A step decision
that a proof or a failure shape (8.2) contradicts is changed in place, like any
other refinement.

### 4.1 Blob container (`Blob_Container.thy`)

A map from blob path to content, with the operations of `BlobContainer`:
`read_blob`, `write_blob`, `write_blob_atomic`,
`delete_blobs_ignoring_if_not_exists`, `list_blobs_by_prefix`, `blob_exists`.
The fault model is the important part, because the design claims to work on
stores with weak guarantees. Initially:

- Any operation may **fail with its effect applied or not applied**. A
  `write_blob` can succeed on the store and still report failure. This is what
  the comment above `writeIndexGen` says.
- `delete_blobs_ignoring_if_not_exists` can **apply a subset of the deletes**
  before failing.
- **No external modification and no bit rot.** This is an explicit assumption
  (A1 below). Violating it is the only way the model may reach the corrupted
  state.

Then weaken in stages, proving the theorems again each time:

- `list_blobs_by_prefix` may return a stale view: any set between the set
  before and the set after. A stale list must not matter for correctness.
  Where it might (root stale-blob cleanup), that is a finding.
- `write_blob` of a name that already exists is not atomic. The docs say the
  design never needs this to be, because `index-<generation>` names are never
  reused.

Weakening one assumption at a time shows which proof steps need which store
guarantee. The README should end up with a table of "guarantee needed vs. where
used".

### 4.2 Cluster state and masters (`Cluster_State.thy`)

The master's blob-store work races with other masters, so model:

- **Cluster state** as a linearizable register holding the repository's
  `repository_metadata` (`generation`, `pending_generation`) plus
  `snapshots_in_progress`, `snapshot_deletions_in_progress` and
  `repository_cleanup_in_progress`. Updates are compare-and-set on the current
  state, applied atomically in a single global order. This is assumption A2,
  which also allows a submitter to be told an update failed although it later
  takes effect. Such a response is only ever delivered together with a master
  change (`masterChanged`, `localNodeIsNewMaster`): the model has a master
  session end whenever one of its updates fails with `NotMasterException` or
  `FailedToCommitClusterStateException`, so a master never retries an
  ambiguous update within the same session.
  The model contains no elections, terms, publication or quorums, only this
  register.
- **Master sessions.** Every master has an id and a view of the cluster state.
  Any number of **zombie masters** can issue blob-store operations at arbitrary
  later times, after a new master has been elected. Their cluster-state CAS
  fails, but blob operations already in flight still land. All the subtle
  safety arguments are about this. The model must make "an operation started
  in an old master session keeps running after the session is dead" a first
  class feature, not an afterthought. This is the *old* master's side of a
  failover (M5). The *new* master's side, resuming the operations the old one
  left in cluster state, is separate and is in 4.6.1 (M9).
- **Data nodes.** A data node writing shard data is also an in-flight actor
  that outlives the master's interest in it (for example after an abort, or
  because it was disconnected or its shard was reassigned). Nodes can join,
  leave, crash and be disconnected, and the master reacts to node membership
  through cluster-state updates. The failure rules are in 4.4.1.

### 4.3 Root-blob protocol (`Blob_Store_Repository.thy`)

The `writeIndexGen` protocol, abstracted over what `repository_data` contains:

1. Update the cluster state: `pending_generation := pending_generation + 1`.
   Call the result `new_generation`.
2. `write_blob` `index-<new_generation>`.
3. Best-effort `write_blob` of `index.latest`.
4. Update the cluster state: `generation := new_generation`.

**Key invariants to prove:**

- Each `new_generation` is claimed by at most one actor, because the cluster
  state update in step 1 serializes claims.
- `index-<new_generation>` is written at most once. It is never written below
  the pending generation.
- `index-<new_generation>` is only written after every blob it references is
  present (write-before-reference ordering). This is the root of integrity.
- Reader correctness: the highest `index-<generation>` that
  `list_blobs_by_prefix` finds, or the one named in `index.latest` for a
  read-only repository, is an `intact` generation. The proof must handle a
  written but not yet committed `index-<generation>`.

This theory is small and should be fully proved before anything else is added.
It validates the whole approach and exercises the zombie-master machinery on
the simplest protocol.

### 4.4 Shard snapshot (`Blob_Store_Repository.thy`, `Snapshot_Shards_Service.thy`)

The data-node steps of `BlobStoreRepository.snapshotShard`, from the package
documentation:

1. Read the current shard generation blob.
2. Diff the commit's files against it.
3. Write new `__<uuid>` data blobs.
4. Write the shard-level `snap-<snapshot uuid>.dat`.
5. Write a new shard `index-<shard generation>` blob. This is the new
   `shard_generation`.
6. Report the new shard generation to the master
   (`shard_snapshot_result`).

Properties: only fresh names are written, and nothing already referenced is
modified. A shard generation blob only lists data blobs that exist.
Deduplication (reusing a data blob named by the previous generation) is
modelled explicitly. It is the main hazard in section 4.6.

### 4.4.1 Shard failure, node failure, disconnects and reassignment (`Snapshot_Shards_Service.thy`, `Snapshots_Service.thy`)

Shard snapshots are the part of the system most exposed to the environment, so
failures are first-class rules of the step relation and not exceptions to it.
They are introduced in M7 (the simple cases and reassignment under
concurrency), and every headline theorem must hold with them enabled.

**Failure sources to model:**

- **Shard-level failure.** A data node can fail a shard snapshot at *any*
  point of the six steps in 4.4, for example because it finds a corrupted
  segment file or hits an I/O error. The shard goes to `FAILED`
  (`notifyUnsuccessfulSnapshotShard`, with a `snapshot_shard_failure` reason).
  Failure after some writes leaves orphan blobs: some `__<uuid>` data blobs,
  perhaps the shard-level `snap-` blob, perhaps even a new shard
  `index-<shard generation>` blob that the master never hears about. None of
  these is referenced by the `repository_data`, so none may make the
  repository corrupt, and each is a candidate for cleanup (4.6).
- **Non-atomic blob writes.** Add to the 4.1 fault model: a `write_blob` that
  fails or whose writer crashes may leave a *partial* blob under its final
  name, on stores where that is possible. The protocol must therefore never
  treat the existence of a blob as proof it is complete. Completeness comes
  only from the ordering: a blob is referenced only after its writer has
  been told the write succeeded. Prove it, and name any step that relies on
  atomic writes instead.
- **Node failure.** A data node can crash at any step. The master observes
  this only through cluster state: the node leaves and, in
  `SnapshotsServiceUtils`, its non-complete shard snapshots are set to
  `FAILED` with the reason "node left the cluster during snapshot". The code
  carries a TODO to restart such shards on another node, and the model
  matches the code today: the failure is terminal for that snapshot.
- **Node disconnect.** The node is alive but cut off from the master, so the
  master treats it as departed while it keeps writing blobs. To the
  repository this is a zombie data node, the data-node analogue of a zombie
  master in 4.2. It can write data blobs and a shard generation blob for a
  shard the master has already marked `FAILED`, and can later try to report
  success. It can also rejoin. The status update from such a node must be
  rejected (the Java drops out-of-order updates for shards whose status is
  already complete, in the update-processing code around line 1790 of
  `SnapshotsService.java`), and the model needs a rule that says so and a
  proof that nothing depends on the zombie's writes.
- **Master fails a shard then reassigns it.** The master changes a shard's
  status and may later hand the shard to another node. The cases in the code
  are:
  - `WAITING` (primary relocating or initializing) becomes an active shard
    snapshot on whichever node the primary starts on, or `FAILED` if the shard
    goes unassigned;
  - `PAUSED_FOR_NODE_REMOVAL` (node being shut down) resumes on the node that
    next holds a started primary;
  - `MISSING` (primary not allocated, or being restored from a snapshot) is
    final;
  - `ABORTED` and `FAILED` are final, and a concurrent pause plus abort
    resolves to `FAILED` ("snapshot aborted").

  In every reassignment case the old node may still be running a shard
  snapshot for the same shard, from before the master's decision, so two data
  nodes can write under the same shard directory at once. The invariants to
  prove are that they never write the same blob name (A3 and fresh-UUID
  naming), that only the node the cluster state currently names can have its
  result accepted, and that the loser's blobs are unreferenced orphans.

**Properties these rules must satisfy** (added to the section 5 theorems):

1. A shard recorded `FAILED`, `ABORTED` or `MISSING` never contributes a
   `shard_generation` to the finalized `repository_data` as a success and is
   never claimed restorable. The snapshot is `PARTIAL`, or the whole snapshot
   fails if `partial` was not requested.
2. A shard failure, node failure or disconnect during snapshot `A` cannot
   make any *other* snapshot, or any earlier generation, non-intact or
   non-restorable. The orphan blobs it leaves are never shared with the
   references of other snapshots, because the shard generation recorded for
   the next snapshot of that shard is the last *acknowledged* one, not the one
   the failed writer may have written.
3. A late or duplicated report from a node that has already been failed,
   aborted or replaced is ignored, and does not change the recorded shard
   generation.
4. The data-node ghost state (`blobs_still_referenceable`, 4.6) includes
   zombie data nodes, so the delete and cleanup proofs already cover them.

**Corruption of local data (refines A6).** Corruption in a data node's own
Lucene files is outside repository integrity, but its effect on snapshots is
in scope. We assume the data node either writes bytes faithfully from the
commit or fails the shard (checksum verification before upload). Then
"restorable" means "restores what the commit contained". A data node that
uploads corrupt bytes and reports success is explicitly outside the
guarantee, and the README must say so next to the theorem.

### 4.5 Snapshot finalization (`Blob_Store_Repository.thy`)

Master-side `finalizeSnapshot`: write root `meta-<snapshot uuid>.dat`, the
per-index `meta-` blobs, root `snap-<snapshot uuid>.dat`, then run the 4.3
protocol with the new `repository_data` containing the snapshot and the
updated `shard_generations`.

The first headline theorem lands here: with a single sequential operation and
masters that can fail over, the repository is intact at every step, and a
finalized snapshot is restorable.

### 4.6 Delete, clone, cleanup, and concurrency (`Blob_Store_Repository.thy`, `Snapshots_Service.thy`)

This is where most of the risk and most of the value is, so the concurrent
snapshot and delete rules are built early (M4, before any fault model) and get
the most time. Clone and cleanup follow at M8.

- **Delete** (`deleteSnapshots`). Compute a new `repository_data` without the
  snapshot, write new shard generation blobs, write the root via 4.3, and only
  then delete unreferenced blobs. Prove that the blob set it deletes is
  unreachable from every generation a reader or a stale master could still
  use. That includes the previous generation, which the code deliberately
  keeps (see the TODO near line 1705 of `BlobStoreRepository.java`). The proof
  will tell us exactly why that retention is needed and whether it is
  sufficient.
- **Failure of the root write.** A failed `write_index_gen` may have
  succeeded. The code therefore defers cleanup to after the next successful
  root write. Model it that way.
- **Clone** (`cloneSnapshot`). Master-only. Writes new shard generations that
  share data blobs with the source snapshot.
- **Cleanup** (`cleanup`). Stale root-level and shard-level blobs found by
  listing. Prove it never removes data referenced by an in-flight snapshot
  that is not yet visible in `repository_data`. This is the case that
  `repository_cleanup_in_progress` guards.
- **Concurrency.** Model `snapshots_in_progress` (snapshot `State`: `INIT`,
  `STARTED`, `SUCCESS`, `FAILED`, `ABORTED`; `ShardState`: `INIT`, `SUCCESS`,
  `FAILED`, `ABORTED`, `MISSING`, `WAITING`, `QUEUED`,
  `PAUSED_FOR_NODE_REMOVAL`), `snapshot_deletions_in_progress` (`State`:
  `WAITING`, `STARTED`, `META_DATA`) and the per-shard queueing rule: one
  shard snapshot at a time per shard, in start order, with the shard
  generation handed from one to the next through cluster state, not the root
  blob (`in_flight_shard_snapshot_states`). The rules to capture are the ones
  in `snapshots/package-info.java`:
  - deletes wait until no shard snapshot or finalization is running;
  - a delete that applies to an in-progress snapshot aborts it in the same
    cluster-state update;
  - a snapshot that arrives while a delete exists does no shard work until
    the delete has run.

  **The hazard to prove absent:** a snapshot deduplicates against a data blob
  named in the shard's previous generation, while a delete removes that blob
  because the snapshot it belonged to is gone. The ordering of shard
  generations in cluster state is what prevents this. The invariant that
  captures it is likely a statement of the form "every data blob reachable
  from a shard generation that any in-flight actor may still read or write on
  top of is protected from every deleter".

  **Shared metadata blobs.** Data blobs are not the only shared objects.
  `index_meta_data_generations` lets several snapshots share one index-metadata
  blob when the metadata is identical, and a shard generation blob lists files
  used by many shard snapshots. So delete must reason about *reference
  counts*: a metadata or shard-level blob may be removed only when no
  remaining snapshot, and no in-flight or cloning operation, references it.
  Model the sharing explicitly and prove the same "no deleter removes a
  protected blob" invariant for these blob kinds as for data blobs.

We expect this layer to need ghost state. For example, each in-flight actor
carries `blobs_still_referenceable`, the set of blobs it may still reference.

### 4.6.1 New-master takeover and generation recovery (`Snapshots_Service.thy`, `Blob_Store_Repository.thy`)

Zombie masters (4.2, M5) are the old master still acting. This section is the
other half, and is deliberately a later milestone (M9): the *new* master picking up what the old one left in cluster
state, and the repository coming up when cluster state does not know its
generation.

- **Takeover of in-flight operations.** On becoming master
  (`ClusterChangedEvent#localNodeIsNewMaster`), the new master
  re-drives the entries it finds in `snapshots_in_progress`,
  `snapshot_deletions_in_progress` and `repository_cleanup_in_progress`.
  The outcome of the old master's last blob-store step is unknown. A
  finalize may already have written the root blob while its cluster-state
  entry is still present. A delete may have written the root and removed some
  blobs. The new master must re-run both safely. Model takeover as a rule that
  starts from any prefix of an operation's effects and prove that completing
  it again is idempotent: no duplicate snapshot in `repository_data`, no
  blob deleted that the first attempt's root write left referenced. Check
  the exact takeover paths in `SnapshotsService.applyClusterState` at M9.
- **Unknown generation.** After a full cluster restart, a re-registered
  repository, or a repository emptied outside Elasticsearch, cluster state may
  hold no usable generation (`RepositoryData.UNKNOWN_REPO_GEN`,
  `EMPTY_REPO_GEN`, and the `bestEffortConsistency` path in `writeIndexGen`).
  The first read then finds the generation by listing the blob container.
  Model this path, including the rule that the pending generation still
  increases so a generation is never reused, and state precisely which store
  guarantee it needs (it is the main user of a consistent
  `list_blobs_by_prefix`). This is the case where assumption A2 alone is not
  enough, hence A8.

### 4.7 Restore (`Restore_Service.thy`)

A read-only operation (`RestoreService`, `FileRestoreContext`): choose a
snapshot from a generation, read the blobs under `restorable`. Its content is
mostly the theorem that `restorable` really does imply every `read_blob` the
restore performs succeeds, plus the claim that the restore can run
concurrently with any other operation, including a delete of a different
snapshot. A restore racing a delete of the *same* snapshot is prevented in the
Java by cluster-state checks (`restore_in_progress` and the snapshot-in-use
protection in `RestoreService` and `SnapshotsService`), so model the
protection and prove that a snapshot being restored, or backing a mounted
searchable snapshot, cannot be deleted. The mount case is the same
protection with a longer lifetime, and is modelled only as "this snapshot is
in use". The searchable-snapshot read path itself is not modelled. Remote restore reads (from another
cluster's repository) will need `index.latest`. The remote read-only case is
modelled as its own actor and proved in 5.2.

### 4.8 Multiple repositories and projects (all theories; `Repositories_Service.thy`)

A cluster can hold many repositories, and with multiple projects each project
has its own set (`ProjectRepo` pairs a `ProjectId` with a repository name;
`BlobStoreRepository` carries its `projectId`). The per-repository
rules are written first as rules about one repository's state. That is the
natural shape of the production code, and every rule is already
repository-local. At M11 the model is refined in place:

- **The global state becomes a map from `project_repo`** (`project_id`,
  `repository_name`) to the per-repository record (blob container,
  `repository_metadata`, the three `*_in_progress` collections, restore state
  and ghost state).
- **The step relation of `System.thy` is rewritten as a per-repository step
  lifted to the map.** The **frame property** (a step on one `project_repo`
  leaves every other entry unchanged) then holds by construction, and the
  invariant of section 5 becomes a per-entry statement whose pointwise lift
  gives the whole-system theorems. A rule that must touch two repositories
  needs a justification in the traceability table.

Because the earlier rules were already repository-local, the lift should be
mostly a change to `System.thy` and the theorem statements in `Safety.thy`. If
a rule turns out to depend on state outside its repository, that is a finding.

The rest of M11 is the part that was genuinely absent before:

1. **Isolation across projects.** Nothing a project's operations do (including
   a zombie master or data node acting for that project) can write or delete a
   blob in another project's repository, and a restore in one project reads
   only that project's blobs. This follows from the frame property together
   with disjoint storage (A7), and the work is to state it for the actors
   (master sessions, data nodes, remote readers) that reach the blob store.
2. **Disjoint storage (assumption A7).** Two repositories never share a
   blob namespace. Shared-bucket setups with different base paths are fine.
   Overlapping paths are the multi-repository form of A4 and are what the
   existing "repository already in use" and verification checks exist to
   catch. A7 is an explicit locale hypothesis. As a stretch goal, model one
   overlapping case to show which theorem breaks first.
3. **Shared resources.** Data nodes and the master service are shared across
   repositories and projects, so concurrency limits and queueing are shared.
   The model is expected to treat them as scheduling only, with no effect on
   safety. Confirm this by checking that no proof uses a fairness or capacity
   fact. Anything that does is a candidate cross-repository interaction to
   examine.
4. **Lifecycle** (`Repositories_Service.thy`, `RepositoriesService`).
   Registering, updating and deleting a repository, including a repository
   being unregistered or re-registered at the same location while operations
   are in flight. This is the likeliest place for a genuine cross-repository
   or cross-project problem, so give it explicit rules instead of assuming it
   away. The theory is the component that owns these rules, and is introduced
   when they are.

The cluster-state register of section 4.2 stays a single register: the
per-project cluster state (`ProjectMetadata`) is a partition of it, and
assumption A2 applies to each partition. We make no claim about ordering
across projects.

### 4.9 Repository format versions and rolling upgrade (all theories)

The repository records a format version (`repositoryFormatIndexVersion`), and
behaviour depends on it (for example `useIndexGenerations`, and which root
and shard blobs a write produces). During a rolling upgrade, masters and data
nodes of different versions work on the same repository.

This is introduced at M12 by refining the existing types in place:
`repository_metadata` gains a `repository_format` field, every rule that writes
a blob reads it, and each master and data node gains a supported range. The
earlier rules, which assumed the single current format, are rewritten to be
parametric in it, not kept beside a versioned copy. M12 then adds the
behaviours that differ between formats and the rule for the version bump, and
proves the headline theorems with nodes of mixed versions, and that a format
upgrade never leaves a generation that an older, still-supported reader cannot
use. No theory is added.

## 5. Headline theorems

Stated once in `Safety.thy` and referenced from this file:

```
theorem repository_never_corrupted:
  reachable state ⟹
    ∀generation ∈ readable_generations state. intact (blob_store state) generation

theorem created_snapshot_restorable:
  reachable state ⟹ finalized state snapshot_id ⟹ ¬ delete_started state snapshot_id ⟹
    restorable (blob_store state) (latest_generation state) snapshot_id

theorem index_blobs_write_once:
  reachable state ⟹ ¬ index_blob_written_twice state
```

Both theorems are stated for executions that include every failure rule of
4.4.1 (shard failure, node failure, disconnect, reassignment) and the blob
store faults of 4.1. A third theorem covers failed shards:

```
theorem failed_shard_not_claimed:
  reachable state ⟹ shard_state state snapshot_id index_id shard_id ∈ {FAILED, ABORTED, MISSING} ⟹
    ¬ shard_restorable (blob_store state) (latest_generation state) snapshot_id index_id shard_id
```

and every other snapshot's `restorable` status is unaffected by the failure
(4.4.1, property 2).

A fourth covers an ambiguous delete. After a delete of a snapshot has started,
including one whose outcome the master never learned, the snapshot is either
still fully `restorable` or absent from the root `repository_data`, and never
present but unrestorable, and no *other* snapshot is affected:

```
theorem delete_is_all_or_nothing:
  reachable state ⟹ delete_started state snapshot_id ⟹
    (∀generation ∈ readable_generations state.
       snapshot_id ∈ snapshots_in generation ⟶
         restorable (blob_store state) generation snapshot_id)
```

Every statement of the restorability theorems carries the scope caveat in
section 3.

### 5.1 Further safety properties

Headline (stated in `Safety.thy`):

```
theorem no_lost_updates:
  reachable state ⟹ finalized state snapshot_id ⟹ ¬ delete_started state snapshot_id ⟹
    ∀generation ≥ finalization_generation state snapshot_id.
      generation ∈ written_generations state ⟶ snapshot_id ∈ snapshots_in generation

theorem generation_monotonic:
  step state state' ⟹
    generation (repository_metadata state) ≤ generation (repository_metadata state') ∨ reset_step state state'
  (and pending_generation ≥ generation in every reachable state)

theorem scheduling_exclusion:
  reachable state ⟹ at_most_one_active_shard_snapshot state ∧ no_delete_overlap state ∧
    cleanup_exclusive state ∧ at_most_one_root_writer state
```

- **No lost updates.** A finalized snapshot appears in every later generation
  until a delete of it starts, and a completed delete is never undone. A
  stale writer building on an old `repository_data` would otherwise drop
  snapshots while every blob still looked intact. Also prove: successive reads
  by one cluster never see the generation go backwards.
- **Scheduling invariants.** At most one active shard snapshot per shard; no
  delete overlaps a shard snapshot or finalization in the same repository;
  cleanup excludes everything else; at most one writer of the root blob. The
  Java has `assertConsistentWithClusterState` and the consistency assertions
  in `SnapshotsInProgress` and `InFlightShardSnapshotStates`. Lift them into
  the model as the starting invariants, and list each in the traceability
  table, since they are also a fidelity check.

Supporting invariants (needed by the proofs anyway, so named and proved):

- **`repository_data` is internally consistent.** Every index a snapshot lists
  has an `index_id`. `shard_generations` covers exactly the shards of the
  listed indices. Snapshot ids and names are unique (the
  `SnapshotNameAlreadyInUse` guarantee).
- **Shard generation blobs are *sound*, not exact.** A shard generation blob
  may list *more* shard snapshots than `repository_data` does. This is the
  normal case, not an anomaly: the shard generation blob is written in step 5
  of 4.4 before the snapshot is finalized, and orphans or pending-deletion
  entries can remain after failures and ambiguous writes. So the invariant is
  weaker than equality:
  1. it lists every shard snapshot that `repository_data` records for that
     shard (lower bound), and
  2. every data blob it lists exists, including those of the extra entries,
     so deduplication against it is safe (upper bound on danger), and
  3. the extra entries never need to be restorable.

  The companion theorem is that extras *never block progress*:
  restore, snapshot, clone and delete are all enabled and preserve every
  invariant with a superset shard generation exactly as they do with an exact
  one. In the proof this means the preservation lemmas are stated against the
  weak invariant only, never against equality. At M2, confirm in the Java when
  extras arise and when they are removed (the shard generation is rewritten by
  the next snapshot or delete of that shard), and that none of the four
  operations treats an unknown extra entry as an error.
- **Snapshot immutability.** Once finalized, the set of files a snapshot
  references per shard never changes, so restoring twice gives the same
  bytes. A clone leaves its source untouched and shares content with it.
- **Accurate snapshot result.** `SnapshotInfo` state is `SUCCESS` only if
  every shard succeeded; `PARTIAL` lists exactly the failed shards; shard
  counts add up. Complements `failed_shard_not_claimed`.
- **Frame properties for read-only paths.** A read-only repository is never
  written (the `isReadOnly` checks). Restore and any reader write no blob.

### 5.2 Remote cluster with the repository registered read-only

Another cluster can register the same repository read-only and restore from
it, with no access to our cluster state. This is the case A4 permits, and it
is the strongest external promise the repository makes. Model it as a
`remote_reader` actor with no cluster-state interaction and only read
operations on the blob container, with an arbitrarily stale view:

- It finds the generation either by `list_blobs_by_prefix` (stale lists
  allowed) or from `index.latest`. `index.latest` is best-effort and a stuck
  master can overwrite it with an older generation, so the model lets it
  return any generation that was ever written, not only the latest.
- It reads `index-<generation>`, may keep that `repository_data` for an
  arbitrary time, and later reads the blobs of a snapshot in it.

```
theorem remote_observed_snapshot_restorable:
  reachable state ⟹
    remote_observed state remote snapshot_id generation ⟹
    ¬ delete_started state snapshot_id ⟹
      restorable (blob_store state) generation snapshot_id
```

Plain reading: if a read-only remote cluster has successfully read a
generation containing a snapshot, then it can restore that snapshot at any
later time as long as no delete of it has started. A remote that read a
stale generation is covered, because `no_lost_updates` puts the snapshot in
every later generation while the snapshot is not being deleted, and the
cleanup rules (4.6) never remove a blob that any such generation references.
Once a delete has started the remote may fail, and the theorem says nothing,
because that is the permitted outcome. What must still hold in that case is
that the remote's read *fails* (a blob or generation is missing) and never
returns wrong data, which is a corollary of write-once blobs and
content identity (section 3). A remote read of a generation that has already
been cleaned up is likewise a clean failure.

This theorem is why the retention rule for the previous generation matters
(JAVA-3), and the proof should report how far back a remote's stale view can
safely reach.

`finalized` and `delete_started` are ghost predicates over the execution
history. `finalized` records that the creating master saw
`finalize_snapshot` complete. `readable_generations` is the safe generation
plus any written pending one.

## 6. Assumptions (the explicit list)

Each one is a hypothesis in a locale, so the theorems are only as strong as
this list. Keep it short, and add to it only when a proof demands it.

| Label | Assumption | Why it is reasonable |
| --- | --- | --- |
| A1 | Nobody outside Elasticsearch modifies, deletes or corrupts blobs in the repository, and a successful `write_blob` stays durable. | A repository altered externally is outside any guarantee. The code detects some cases and refuses to continue. |
| A2 | Cluster-state updates are linearizable compare-and-set. An update made by a master that has been superseded fails, and every node's view is some past state of that single sequence. The *response* to a submitter may be ambiguous: it may be told the update failed with `NotMasterException` or `FailedToCommitClusterStateException` although it later takes effect. It is never told it succeeded when it did not. Such a failure always accompanies a master change: it triggers a new election, observable on every node as `ClusterChangedEvent#masterChanged`, and on the winner as `ClusterChangedEvent#localNodeIsNewMaster`. The submitting master's session therefore ends, and any retry runs in a later session (possibly on the same node after re-election, with a new term). | Cluster coordination internals are out of scope. This is the guarantee it is designed to give, plus the ambiguous response the Java already has to handle. |
| A3 | UUIDs *generated* for blobs and shard generations never collide. This covers only names generated fresh at write time. It does **not** cover names derived from a `snapshot_id` (root `snap-<snapshot uuid>.dat`, `meta-<snapshot uuid>.dat`, shard-level `snap-<snapshot uuid>.dat`): those are collision-free only if a `snapshot_id` is never reused, which the model does not assume (section 8.2). | Probabilistic, standard, for generated names only. |
| A4 | A single repository is written by one cluster. | Documented requirement. Other clusters mount it read-only. |
| A5 | Snapshot and index names resolve to ids through the repository data, with no name-based aliasing. | Keeps the model keyed by `snapshot_id` and `index_id`. |
| A6 | A data node either uploads bytes faithfully from the Lucene commit or fails the shard snapshot. Local corruption is detected, not uploaded as success. | Checksum verification on upload. The correctness of the commit itself is out of scope. See 4.4.1. |

| A7 | Distinct repositories, in the same or different projects, have disjoint blob namespaces. Becomes a hypothesis at M11 (section 4.8), when isolation is proved. | Required for repositories to be independent. Violating it is a form of A4. |
| A8 | Cluster state may be lost (full restart, repository re-registered). When it is, the generation is recovered from the blob container, which must then give a consistent view of `index-<generation>` blobs. See 4.6.1. | Needed only for that recovery path. Everywhere else the store's list may be stale. |

A4 is worth challenging in a later phase: a model with two writer clusters
would show what the system does when it is violated.

## 7. Milestones

The aim is to reach the headline theorems immediately, on a deliberately tiny
model, and then keep them true while the model grows. Every milestone from M1
on ends with:

- the headline theorems of section 5 (those whose rules exist so far) proved
  over the current model, `isabelle build` clean, no `sorry`;
- the traceability table extended with the new rules;
- a short update to this README.

Growing the model means adding rules and fault modes and strengthening the
invariant. It never means rewriting the theorem statements. If a new feature
makes an earlier proof fail, that is the finding, and the change is reviewed
before moving on. We read the Java for each increment at the start of that
increment, not all up front.

**Step size.** A milestone is a sequence of small steps, and the steps are the
unit of work. Each step:

- adds exactly one rule, or weakens exactly one assumption (one fault mode).
  If a step needs two, split it;
- leaves `isabelle build` green with no `sorry`, and is a commit, so the last
  commit is always a complete smaller model and a stall costs one step;
- proves the specific statement for the new rule first and only then folds it
  into the invariant;
- should take days, not weeks. A step stuck for longer is split.

The steps listed under a milestone below are a first cut, and are revised as
the model teaches us where the real joints are.

1. **M0, setup (a day or two).** Pinned Isabelle (2025-2 is already in
   `/Applications`), `ROOT`, a trivial theory so the build works, and a first
   reading of just the code M1 needs: `snapshotShard`, `finalizeSnapshot`,
   `writeIndexGen`, `getRepositoryData`, and restore's reads.
2. **M1, thin slice: one snapshot, then restore.** The smallest model that
   states and proves the headline theorems:
   - the simplest state that carries the rules: a reliable blob container
     (no fault rules), one master, one data node, one repository, one index
     with one shard, and no cluster-state machinery beyond
     `repository_metadata` (`generation`, `pending_generation`). Types gain
     fields and parameters as later milestones need them (rule 2 of
     section 4);
   - rules: `snapshot_shard` (4.4 steps), `finalize_snapshot` including the
     `write_index_gen` steps (4.3 and 4.5), and a read-only `restore_snapshot`;
   - definitions of `intact` and `restorable` (section 3);
   - theorems: `repository_never_corrupted`, `created_snapshot_restorable`
     and `index_blobs_write_once`, in their section 5 form. They are close to
     trivial at this size, and that is the point: the statements, the
     invariant structure and the `ROOT` session are in place, and every later
     milestone is a delta inside the existing theories.

   Steps:
   1. Session, `Identifiers`, `Transition_System`, and `Blob_Container` with
      its operation interface and `intact` defined over a trivial repository.
      Prove the interface-level lemmas (a blob is never changed except through
      an operation, written blobs keep their content) before any actor uses
      the container.
   2. The root protocol alone (`write_index_gen`, a reader finding the latest
      generation), with `repository_never_corrupted` for a repository that
      has no snapshot contents.
   3. Shard blobs and `finalize_snapshot` as one in-flight operation record
      whose positions are the effects of the Java method in order, with
      write-before-reference ordering. This is the first test of the
      composition style in 4.0.1: the record, the one-effect-per-step rule,
      and the actor frame.
   4. Restore and `restorable`, then `created_snapshot_restorable` and
      `index_blobs_write_once`.
3. **M2, several snapshots in sequence.** More than one snapshot, more than
   one index and shard, data-blob deduplication against the previous shard
   generation, the shard generation chain, shared index-metadata blobs
   (`index_meta_data_generations`). Adds `no_lost_updates`,
   `generation_monotonic`, snapshot immutability, internal consistency of
   `repository_data`, and the *sound* shard generation invariant (5.1).
4. **M3, delete.** Sequential `delete_snapshots`: write the new root, report
   completion, then remove unreferenced blobs from the fixed list computed
   earlier (8.2, requirements 1 and 2), with reference counting for shared
   metadata and data blobs. Adds `delete_is_all_or_nothing` and the stale-blob rules
   (retention of the previous generation, JAVA-3).
5. **M4, concurrent snapshots and deletes (no faults).** The hard core of the
   protocol, proved on a reliable store with one master before any fault
   model exists. Several snapshots and deletes in flight on one repository:
   `snapshots_in_progress` and `snapshot_deletions_in_progress` (their states
   and transitions), the per-shard queueing rule with the shard generation
   handed on through cluster state (`in_flight_shard_snapshot_states`), delete
   waiting for running shard snapshots and finalizations, a delete aborting an
   in-progress snapshot in the same cluster-state update, a snapshot arriving
   while a delete exists, and the restore-in-use protection (4.7).
   Concurrency does not need failures to be interesting: an *aborted* shard
   snapshot keeps writing on its data node until it learns of the abort, so
   data nodes are already actors that outlive the master's interest in them.
   Adds `scheduling_exclusion` and the central dedup-versus-delete invariant
   (4.6), and re-proves everything from M1 to M3 against interleavings.
   Budget most of the remaining time here and expect to revise the
   invariants repeatedly. A stall here still leaves M1 to M3 as a complete
   result.

   Steps, one per rule of `snapshots/package-info.java`:
   1. The per-shard queueing rule for two snapshots, with the shard generation
      handed on through cluster state, and no deletes.
   2. A delete that waits for running shard snapshots and finalizations.
   3. A snapshot that arrives while a delete exists, and does no shard work
      until it has run.
   4. A delete aborting an in-progress snapshot in the same cluster-state
      update, with the aborted data node's late writes.
   5. Concurrent deletes: a new delete joining a `WAITING` one, and a new
      delete queued behind a running one.
   6. The restore-in-use protection (4.7).
6. **M5, store faults and zombie masters.** The blob container fault model
   (ambiguous success, partial `delete_blobs_ignoring_if_not_exists`, partial
   blobs, 4.1), cluster state as a compare-and-set register and zombie masters
   (4.2), the full `write_index_gen` protocol invariants, and deferred cleanup
   after an ambiguous root write. First real use of `no_lost_updates` against
   a stale writer. This milestone models only the *old* master's side of a
   failover. After the master changes, the in-flight entries it left in
   cluster state are stranded: the model does not yet let the new master
   resume them, which waits for M9 (4.6.1). The new master can still start
   fresh operations. The M4 invariants are strengthened, not replaced: each
   fault adds a way for an old actor to act late, which the M4 abort case has
   already modelled in miniature.

   Steps: (1) an ambiguous `write_blob` (success reported as failure) with
   deferred cleanup; (2) a partial `delete_blobs_ignoring_if_not_exists`;
   (3) a partial blob under its final name; (4) the compare-and-set register
   and a zombie master whose blob writes land late; (5) a cluster-state update
   whose response says it failed although it took effect, which ends the
   submitting master's session and starts a new one, and a snapshot create
   request retried by the new session with the same `snapshot_id` after an
   earlier execution and delete (8.2, requirements 3 and 4). Step 5 is where the
   delete-protection invariant of M3 and M4 has to cover names derived from a
   `snapshot_id`, and is expected to need strengthening.
7. **M6, remote read-only cluster** (5.2). The `remote_reader` actor with
   stale views and `index.latest`. Cheap after M5 and one of the strongest
   external promises, so it comes early.
8. **M7, shard failure, node failure, disconnects and reassignment** (4.4.1).
   Shard failure at any step, partial snapshots, orphan blobs, terminal
   failure of a shard on a departed node, `failed_shard_not_claimed`,
   accurate `SnapshotInfo` result. Then zombie data nodes (disconnects),
   `WAITING` and `PAUSED_FOR_NODE_REMOVAL` reassignment, and two nodes
   writing the same shard directory, all under the M4 concurrency rules.

   Steps: (1) shard failure at each step of `snapshot_shard`; (2) partial
   snapshots and `failed_shard_not_claimed`; (3) node failure; (4) a
   disconnected node that keeps writing; (5) `WAITING` and
   `PAUSED_FOR_NODE_REMOVAL` reassignment; (6) two nodes writing the same
   shard directory.
9. **M8, clone and cleanup** (4.6). `clone_snapshot` and the cleanup
   operation, including cleanup versus an in-flight snapshot's not-yet-visible
   data, both added to the concurrency model.
10. **M9, new-master takeover and generation recovery** (4.6.1), including
    idempotent re-run of operations from any prefix of their effects, and the
    unknown-generation path with A8.
11. **M10, store-weakening sweep.** Redo the proofs under the weakest store
    fault model that still works (stale `list_blobs_by_prefix`, non-atomic
    overwrites), and record the table of "guarantee needed vs. where used".
12. **M11, multiple repositories and projects** (4.8). Refine the global
    state into a map keyed by `project_repo` and the step relation into a
    lifted per-repository step, prove the frame property, lift the invariant
    and headline theorems, then add the isolation theorem for all actors,
    assumption A7, and the `RepositoriesService` lifecycle rules (register,
    update, unregister, re-register at the same location while operations are
    in flight).
13. **M12, repository format versions and rolling upgrade** (4.9). Add the
    `repository_format` field and node version ranges, make the existing write
    rules parametric in them, add the version bump rule, and prove the
    theorems with mixed-version nodes.
14. **M13, optional.** Liveness, a two-cluster misuse model for A4, or an
    overlapping-namespace model for A7.

Candidate Java issues in `JAVA_ISSUES.md` are resolved when their milestone
arrives, not before: JAVA-3 at M3 and M5, JAVA-4 at M5, JAVA-1 and JAVA-2 at M7.

If M1 to M3 turn out painful, change the abstraction before continuing. They
are the cheapest place to discover that it is wrong.

## 8. Fidelity: how we know the model matches the code

The model proves things about itself, so the risk is a model that is correct
but not Elasticsearch. Mitigations:

- **Traceability table** per layer, as in `ZenWithTerms/isabelle/README.md`:
  one row per model rule giving the Java method and the line range it
  abstracts, the Java reason for the rule's step atomicity (see Step
  granularity in 4.0.1), and noting any deliberate name deviation (see Naming
  conventions). Updated at every milestone. Rows whose abstraction we cannot
  defend are listed as open questions.
- **Faithful ordering.** The thing that matters is the *order* of blob-store
  and cluster-state effects. Model each Java method as the exact sequence of
  atomic effects in the code. Do not merge steps unless a lemma shows the
  merge is sound.

### 8.2 Modelling requirements from known failure shapes

Some bugs have a shape the model can only expose if it has the rules to
express them. A model that is faithful to the *outcomes* of the Java but not to
its *interleavings* would prove the theorems and miss them. The following are
requirements on the model, each tied to a case we already know about.

The first worked example is the retry hazard in
[elastic/elasticsearch#167743](https://github.com/elastic/elasticsearch/pull/167743)
(review by the repository's maintainer): a snapshot create is retried with the
same UUID after the snapshot has already been created and deleted, and the
retried create writes `snap-<uuid>.dat` while the earlier delete's cleanup is
still about to remove it as unreferenced. The snapshot is then in
`repository_data` but its root blob is gone. For the model to be able to
express this, it must have:

1. **Delete completion before cleanup completion.** In `deleteSnapshots` the
   delete is reported complete as soon as the new `RepositoryData` is written
   (`runWithUniqueShardMetadataNaming`, the `l.onResponse(newRepositoryData)`
   before the cleanup calls). The delete's cluster-state entry can therefore be
   removed, and later operations can start, while cleanup is still running.
   Model completion and cleanup as separate steps in that order.
2. **Cleanup works from a list fixed earlier.** Cleanup deletes by name from
   a set of stale blobs computed from the repository contents at an earlier
   time (`staleRootBlobs`, `originalRootBlobs`). A blob that is unreferenced
   when the set is computed can be recreated before the delete lands. The
   state of an in-flight cleanup carries that fixed set, and the protection
   invariant (4.6) is stated for **every blob name a later write can
   recreate**, not only for data and metadata blobs reachable from a shard
   generation. Names derived from a `snapshot_id` are exactly such names.
3. **Snapshot ids can be reused by a retried request.** Do not assume a fresh
   `snapshot_id` per create. The create request is an actor that can be
   re-delivered or retried after an earlier execution, with the id fixed
   either when the request is made or when the cluster-state task runs, as
   the code at the pinned commit does. The two variants are different rule
   sets, and the pinned one is the one we model. A3 is correspondingly
   limited to generated names.
4. **Ambiguous cluster-state outcome tied to a master change.** The retry in
   the Java is triggered by a cluster-state update that reports failure
   (`NotMasterException` or `FailedToCommitClusterStateException`) but took
   effect. Because that failure triggers a new election, the retry runs in a
   *new* master session, which starts from `localNodeIsNewMaster`. The old
   session's in-flight blob operations, including a delete's cleanup, can
   still land. This is covered by the relaxed A2 and the corresponding step
   in M5, and is what lets the retried create and the earlier delete's
   cleanup interleave.

The property that notices this class is `intact`, in particular its
requirement that every blob a snapshot in `repository_data` references,
including the root `snap-` and `meta-` blobs, is present. Because the
counterexample is a deep interleaving, expect to find it from a stuck
proof goal (8.1) and not from Nitpick.

When further failure shapes are found, add them here with the requirement they
impose on the model, as a checklist to review at each milestone.

**Deferred, not planned for now.** The model is first of all a working
artefact, so the following checks are left for later work and no milestone
depends on them:

- Seeded bugs: adding plausible mutants of each rule to confirm the proofs
  fail.
- An executable model (`export_code`) with generated traces replayed against
  the Elasticsearch snapshot tests.
- A search of issues and git history for past snapshot-repository corruption
  bugs, to check the model reproduces them when the fix is removed.

## 8.1 When the Java blocks a proof: the bug workflow

We accept that the code may have bugs that make a safety property false. When
a proof cannot be completed because of one, we do not weaken the theorem, and
we do not stop. Instead:

1. **Establish that it is a real bug.** Reduce the failed proof goal to a
   concrete trace of model steps, then check that trace against the Java by
   reading the code and, where possible, writing a test. Distinguish three
   outcomes and record which one applies: a **confirmed bug** (the trace is
   reachable in the Java), a **model artefact** (the model is too permissive,
   so fix the model, which is not a Java bug), and **unresolved** (we cannot
   tell yet).
2. **Document it** as an entry in [`JAVA_ISSUES.md`](JAVA_ISSUES.md) using the
   template there: the property it breaks, the minimal trace, the Java
   location, a proposed fix, and its status.
3. **Model the fixed behaviour.** The main theories encode the code *as it
   would be once fixed*, and say so at the point of deviation with a comment
   `(* FIX JAVA-<number> *)` and a row in the traceability table. Every
   theorem is therefore a claim about the fixed system, and the README must
   state that next to the headline theorems, along with the list of fixes they
   depend on.
4. **Mark dependence.** Each fix is a named hypothesis group in a locale
   (`fix_java_<number>`) rather than being scattered through the rules, where
   that is possible. Then "the theorems hold given fixes 1 to n" is literally
   a theorem statement, and a fix that is found unnecessary, or rejected by
   the Java owners with a different remedy, can be revisited in one place.
5. **Report out.** Entries go back to the Elasticsearch repository as issues,
   once the user agrees they should be filed. Until an entry is resolved in
   the Java, the theorems carry its dependency.

Milestones are not blocked by an open entry. A milestone is done when its
theorems are proved *relative to the recorded fixes*, with the entries
listed in the README's status line.

## 9. Risks

- **Concurrency invariants are hard to find.** M4 may need several attempts.
  Mitigate with Nitpick first and small bounds, and by proving the sequential
  milestones with an eye to which facts will generalize.
- **Model too faithful, proofs intractable.** Prefer abstracting the *contents*
  of blobs (sets of ids) and keeping the *ordering* of effects exact.
- **Model too abstract, proofs vacuous.** The main guard is fidelity: the
  Java mostly works, so a model that follows the code's ordering of effects
  closely should be able to prove its properties, and a proof that goes
  through easily on an over-simplified model is a warning. We deliberately do not add separate
  reachability lemmas for now. Revisit if a theorem looks suspiciously easy.
- **The code changes.** Pin a commit. Treat drift as a re-validation task and
  keep the traceability table current.
- **The properties as stated are false.** Possible, and it would be a result:
  the failing Isabelle goal is a candidate counterexample to take back to the
  code. Follow the bug workflow in 8.1: record it in `JAVA_ISSUES.md`, model
  the fix, and keep going. Never weaken the claim to make it pass without
  noting it.
- **Over-reliance on fixes.** If the list of required fixes grows long, the
  theorems say little about the system as it ships. Keep the list visible,
  and prioritize reviewing entries that affect the headline theorems.

## 10. Layout and conventions

```
snapshots/isabelle/
  README.md               this plan, later the results and traceability tables
  JAVA_ISSUES.md          suspected and confirmed Java bugs the proofs depend on (section 8.1)
  ROOT                    session Snapshots = HOL + sessions "HOL-Library", theories in dependency order

  Identifiers.thy         snapshot_id, index_id, shard_id, node_id, fresh UUID supply (A3)
  Transition_System.thy   generic locale: step relation, reachable, invariant-by-induction rule
  Map_Utilities.thy       map restriction, update and domain lemmas (only if shared by several theories)

  Blob_Container.thy      BlobContainer: blobs, operations and their outcomes
  Repository_Data.thy     RepositoryData, ShardGenerations, IndexMetaDataGenerations, SnapshotInfo,
                          blob layout, reference graph, intact and restorable
  Cluster_State.thy       RepositoryMetadata, SnapshotsInProgress, SnapshotDeletionsInProgress,
                          RepositoryCleanupInProgress, RestoreInProgress, node membership,
                          the compare-and-set register, keyed by project_repo
  Blob_Store_Repository.thy   BlobStoreRepository: getRepositoryData, writeIndexGen, snapshotShard,
                          finalizeSnapshot, deleteSnapshots, cloneSnapshot, cleanup
  Snapshot_Shards_Service.thy SnapshotShardsService: the data-node side, including abort and failure
  Snapshots_Service.thy   SnapshotsService: the master side, scheduling, node events, takeover
  Restore_Service.thy     RestoreService, FileRestoreContext, restore from a read-only repository
  Repositories_Service.thy    RepositoriesService: register, update, unregister (introduced at M11)
  System.thy              global state, actors (masters, data nodes, remote readers), environment
                          steps, the per-repository step lifted to the whole system
  Generation_Invariants.thy, Integrity_Invariants.thy, Shard_Generation_Invariants.thy,
  Scheduling_Invariants.thy, Protection_Invariants.thy
                          the invariant, factored by property family (see below). This
                          family list is a first guess, and is revised when M3 and M4
                          show where the real boundaries are.
  System_Invariant.thy    the conjunction of the families and its preservation by every step
  Safety.thy              the headline theorems of section 5, derived from System_Invariant
```

The list is the end state and is fixed now. A theory is created when its
component first has content (so `Repositories_Service.thy` appears at M11), but
its name and role are decided here, and no theory is ever added for a feature
that belongs to one of these components.

- **Basics theories are few and created on need.** `Identifiers.thy` and
  `Transition_System.thy` are expected at M1, `Map_Utilities.thy` only if the
  same lemmas appear in more than one theory. Each is named for what it
  contains, with no catch-all `Utils`. Types that belong to a component
  (`repository_data`, `repository_metadata`, and so on) stay in that
  component's theory, and a basics theory exists only for things used by
  theories that cannot import each other.
- **Invariants are factored by property family, not by component or
  milestone.** Each family theory holds its clauses and one preservation lemma
  per rule, and each lemma assumes the clauses it depends on in the pre-state.
  The dependencies form a DAG that sets the theory order. Clauses that need
  each other are proved together as one family. Families are named for what
  they say (generations, integrity, shard generations, scheduling, protection
  of referenceable blobs). `System_Invariant.thy` is only the conjunction, and
  `Safety.thy` only derives the section 5 theorems from it, split by the
  groups in sections 5.1 and 5.2 if it grows. Cross-component clauses, such
  as the dedup-versus-delete invariant, live in the family they belong to and
  import the component theories they mention.
- Build from the repository root with Isabelle2025-2:
  `isabelle build -D snapshots/isabelle -o quick_and_dirty=false`.
  No `sorry` is allowed to be committed.
- This is a standalone session. `ZenWithTerms/isabelle-simple/ROOT` is a
  convenient template for the file layout, and `format_isabelle.py` there can
  be copied for formatting, but nothing is imported from it.
- Keep theories layered along the component dependencies above, so a failing
  proof does not invalidate unrelated ones. Do not split a component only to
  isolate a feature. Mention the model in the top-level `README.md` once M1 lands.
- No TLA+ model is planned. Nitpick and Quickcheck give the early
  counterexample search. If those prove too weak at M4, a small TLC model of
  the concurrency rules is a reasonable stopgap, and it can sit beside the
  Isabelle sources in `snapshots/tla/`.
