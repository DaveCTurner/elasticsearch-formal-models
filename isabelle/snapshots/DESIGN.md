# Snapshot model: design

How the Isabelle model of the snapshot state machine is built. The plan,
definitions, headline theorems and milestones are in [README.md](README.md),
and naming, layout and fidelity conventions are in
[CONVENTIONS.md](CONVENTIONS.md). Sections here describe the model as it will
stand when complete; the build order is README.md section 6.

## 1. Rules for the model

This document describes the model as it will stand when complete. It is **not**
the build order (README.md section 6 is). The final model must read as a model of the
production system and carry no trace of how it was reached. Three rules
enforce that. Only the *end state* has to be clean: intermediate models are
allowed to be simpler than the final one.

1. **Theories are the production system's components, not features.** The
   theory structure is fixed by CONVENTIONS.md section 2 and mirrors the Java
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

## 2. Boundaries between theories

`SnapshotsService` (master side) and `BlobStoreRepository` both take part in
updating `RepositoryData`, so the line between the master's and the repository's
components needs care (the monolith's `Snapshots_Service.thy` and `Blob_Store_Repository.thy`, kept by tag `m3`). The model is one transition system with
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

If the split proves awkward at M5 or M6, merging the two theories is cheap
because theories are refined in place.

## 3. Composition: how the components form one state machine

The global state machine is built from actors and shared objects, in the style
of a concurrent program with explicit program counters.

- **Shared objects.** The blob container (4) and the cluster-state register
  (5) are global. Each offers a small interface of operations. A step may
  change a shared object only through that interface, so properties of the
  object (write-once blobs, compare-and-set, the pending-generation
  discipline) are proved once at the interface and every actor relies on them.
- **Actors.** Masters (as sessions), data nodes and remote readers each have
  local state. The relevant local state is a set of **in-flight operation
  records**, each with a position in the operation's sequence of effects (see
  section 2, decision 2). Operations that the Java runs in parallel, such as a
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
  rules of section 8 and the retry of section 17 need.
- **Invariants.** Local invariants of an actor are proved against its own
  steps, relying on the shared-object interfaces. Only clauses that span
  components (the protection invariant of section 10, the scheduling exclusions) need
  the whole system. They quantify over all in-flight records, including those
  of dead sessions.
- **Multiple repositories** (13) key the shared objects and records by
  `project_repo` using the same mechanism.

The composition style touches every rule, so it is fixed at M1 in its minimal
form (one shared-object interface, one in-flight record) and then extended in
place.

### 3.1 Step granularity

Step size affects both fidelity and cost, so it is decided by a rule and
recorded, not by taste.

**The test.** An action needs its own step only if another actor's step can
land just before it, or just after it, and change what it observes or depends
on. Purely local computation (diffing files, computing the new
`repository_data`) cannot be interfered with and merges into the neighbouring
effect. The default is therefore **one shared-object effect per step**: the
finest granularity that adds no purely local steps.

**Why not coarser.** Merging steps hides bugs. The retry hazard of section 17 exists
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

**Record and revisit.** The traceability table (CONVENTIONS.md section 3) carries one line
per step giving the Java reason for its atomicity ("master-service task",
"separate thread-pool task", "local, merged into the following write"). If
proofs get heavy, add commutation lemmas (a fresh-name write commutes with any
other actor's step) to justify merging steps, and only then. A step decision
that a proof or a failure shape (17) contradicts is changed in place, like any
other refinement.

## 4. Blob container (`Blob_Container.thy`)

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
- An **overwriting write** of an existing blob is atomic, and **reads are
  atomic** (assumption A9): a read returns the content of one version, never a
  mixture, even if the Java resumes it after a partial failure. Torn reads are
  not modelled, and neither is the `BlobVersionMismatchException` case in which a
  resumed read finds the blob changed and fails: only atomic reads are
  considered. A write that creates a new blob can leave a partial blob under
  its final name if it fails (JAVA-4).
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

## 5. Cluster state and masters (`Cluster_State.thy`)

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
  failover (M7). The *new* master's side, resuming the operations the old one
  left in cluster state, is separate and is in 11 (M11).
- **Data nodes.** A data node writing shard data is also an in-flight actor
  that outlives the master's interest in it (for example after an abort, or
  because it was disconnected or its shard was reassigned). Nodes can join,
  leave, crash and be disconnected, and the master reacts to node membership
  through cluster-state updates. The failure rules are in section 8.

## 6. Root-blob protocol (historical monolith theories: `Blob_Store_Repository.thy`; tag `m3`; the component theories replace them)

The `writeIndexGen` protocol, abstracted over what `repository_data` contains.
It is read from the Java at the pinned commit (steps/M0-java-notes.md section 3):

0. Local check: the `repository_data` being built on has generation equal to
   `expected_generation`, else fail with no effect.
1. Cluster-state task: `pending_generation := pending_generation + 1`. Call the
   result `new_generation`. The task also fails if the repository is read-only,
   and in the special cases of an unknown or empty generation it also resets
   `generation` (section 11).
2. On a snapshot thread, in order: `ensure_safe_generation_exists`, a
   `blob_exists` check of `index-<expected_generation>` that, if the blob is
   missing, marks the repository corrupted (the fault detector of README section
   3) and fails. Then `write_blob` of `index-<new_generation>`, create-if-absent.
   (The Java then does a best-effort overwrite of `index.latest`, whose failure
   is ignored. **The model excludes that step until much later**, because a
   stuck master can overwrite it with an older number: assumption A10.)
3. Cluster-state task, atomically: require `generation == expected_generation`
   and `pending_generation == new_generation` (else fail, which is how a late
   zombie master is rejected), then `generation := new_generation`, apply the
   caller's state filter (for a finalize, this completes the snapshot in
   `snapshots_in_progress`), and re-base the expected generation of other
   in-flight operations. The `finalized` ghost predicate is set in this step.

**Resolving an indeterminate root generation (JAVA-6, issue #165731).** A write
of `index-<new_generation>` that reports failure may have landed, and a master
failover can also leave `generation < pending_generation`. A later write must not
build on the safe generation's `repository_data` in that state. The fixed
behaviour, modelled from M7 and not before, runs before any write whenever
`pending_generation > generation`:

1. List the root for the set of generations having an existing blob, take the
   greatest, check it lies in `[generation, pending_generation]`, read it, and
   set `generation` to it. (An empty set means the virtual empty
   `repository_data` of `empty_repo_gen`.)
2. While `generation < pending_generation`, copy the `repository_data` for
   `generation` to `generation + 1` with create-if-absent, advancing `generation`
   each time, and restart from step 1 on a conflict.
3. A generation above `pending_generation`, or any other inconsistency, is
   corruption and blocks writes. Other failures abort the waiting write.

Until M7 the store is reliable, so `pending_generation == generation` whenever no
operation is in flight and the step is not needed.

**Key invariants to prove:**

- Each `new_generation` is claimed by at most one actor, because the cluster
  state update in step 1 serializes claims.
- `index-<new_generation>` is written at most once. It is never written below
  the pending generation.
- `index-<new_generation>` is only written after every blob it references is
  present (write-before-reference ordering). This is the root of integrity.
- Reader correctness, for two kinds of reader. (a) The elected master in normal
  (consistent) mode reads exactly the safe `generation` from cluster state. It
  never lists blobs and never reads `index.latest`, and that generation is
  `intact`. (b) Readers outside the cluster, and the master in best-effort mode,
  take the highest listed `index-<generation>` (A10: they find a valid root by
  listing, and `index.latest` is not modelled). Their generation is `intact`
  too, which must handle a written but not yet committed `index-<generation>`.
  (b) is proved with the remote reader (section 16).

This protocol is small and is proved first (README.md section 6, M1 step 2,
for reader (a)). It
validates the whole approach and, from M7, exercises the zombie-master
machinery on the simplest protocol.

## 7. Shard snapshot (historical monolith theories: `Blob_Store_Repository.thy`, `Snapshot_Shards_Service.thy`; tag `m3`; the component theories replace them)

The data-node steps of `BlobStoreRepository.snapshotShard`, in the order the
code performs them (steps/M0-java-notes.md section 1). This differs from the
order in the package documentation:

1. Read the previous shard generation blob `index-<generation>`, where
   `generation` was supplied by the master. A first snapshot of a shard has the
   `_new` generation and reads nothing. (A null generation means a listing
   instead. The recovery path for a missing blob is not modelled.)
2. Diff the commit's files against it (local). New files get a fresh `__<uuid>`
   name. Virtual `v__<uuid>` files carry their content in the metadata and are
   never stored.
3. Write the new shard `index-<new shard generation>` blob, listing the history
   plus this snapshot. The data node picks the new generation, a random UUID.
   **This is written before any data blob.** It is simply unreferenced if
   anything later fails.
4. Write the new `__<uuid>` data blobs, concurrently and in any order.
5. Write the shard-level `snap-<snapshot uuid>.dat`.
6. Report the new shard generation to the master (`shard_snapshot_result`).

If steps 4 or 5 fail, the data node deletes the data blobs it uploaded in this
shard snapshot, ignoring failure of that delete. The new `index-` blob of step 3
is left behind as an orphan.

Properties: only fresh names are written, and nothing already referenced is
modified. A *referenced* shard generation blob lists only data blobs that exist.
It is not true of every shard generation blob in the store, because step 3 puts
the blob in place before the data blobs it lists. Deduplication (reusing a data blob named by the previous generation) is
modelled explicitly. It is the main hazard in section 10.

## 8. Shard failure, node failure, disconnects and reassignment (historical monolith theories: `Snapshot_Shards_Service.thy`, `Snapshots_Service.thy`; tag `m3`; the component theories replace them)

Shard snapshots are the part of the system most exposed to the environment, so
failures are first-class rules of the step relation and not exceptions to it.
They are introduced in M9 (the simple cases and reassignment under
concurrency), and every headline theorem must hold with them enabled.

**Failure sources to model:**

- **Shard-level failure.** A data node can fail a shard snapshot at *any*
  point of the six steps in section 7, for example because it finds a corrupted
  segment file or hits an I/O error. The shard goes to `FAILED`
  (`notifyUnsuccessfulSnapshotShard`, with a `snapshot_shard_failure` reason).
  Failure after some writes leaves orphan blobs: some `__<uuid>` data blobs,
  perhaps the shard-level `snap-` blob, perhaps even a new shard
  `index-<shard generation>` blob that the master never hears about. None of
  these is referenced by the `repository_data`, so none may make the
  repository corrupt, and each is a candidate for cleanup (10).
- **Non-atomic blob writes.** Add to the 4 fault model: a `write_blob` that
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
  master treats it as departed while it keeps writing blobs. To the repository
  this is a zombie data node, the data-node analogue of a zombie master in section 5. It
  can write data blobs and a shard generation blob for a shard the master has
  already marked `FAILED`, and can later try to report success. It can also
  rejoin. The status update from such a node must be rejected (the Java drops
  out-of-order updates for shards whose status is already complete, in
  `SnapshotsService`'s processing of shard status updates, the out-of-order
  update handling), and the model needs a rule that says so and a proof that
  nothing depends on the zombie's writes.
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

**Properties these rules must satisfy** (added to the README.md section 4 theorems):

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
4. The data-node ghost state (`blobs_still_referenceable`, 10) includes
   zombie data nodes, so the delete and cleanup proofs already cover them.

**Corruption of local data (refines A6).** Corruption in a data node's own
Lucene files is outside repository integrity, but its effect on snapshots is
in scope. We assume the data node either writes bytes faithfully from the
commit or fails the shard (checksum verification before upload). Then
"restorable" means "restores what the commit contained". A data node that
uploads corrupt bytes and reports success is explicitly outside the
guarantee, and the README must say so next to the theorem.

## 9. Snapshot finalization (historical monolith theories: `Blob_Store_Repository.thy`; tag `m3`; the component theories replace them)

Master-side `finalizeSnapshot` (steps/M0-java-notes.md section 2). It first
obtains the existing `repository_data`. Then, concurrently and in any order, it
writes root `meta-<snapshot uuid>.dat`, the per-index `meta-` blobs, and root
`snap-<snapshot uuid>.dat`. An index metadata blob is deduplicated: if the
existing `repository_data` already maps its identifier to a blob, nothing is
written and the new snapshot references the earlier snapshot's blob. Only after
all of these does it run the root-blob protocol of section 6 with the new
`repository_data` containing the snapshot and the updated `shard_generations`.
`addSnapshot` leaves the data unchanged if the snapshot id is already present.

After success the Java reports the finalization done and then deletes the
previous root generation and obsolete shard generations. That cleanup is part
of the model from the second snapshot of a shard (README section 6, M2), so the
store does not only grow from then on: the obsolete shard generation blobs are
deleted by snapshot creation, not only by a delete.
In the model the cleanup is a separate record holding the list of blobs fixed when
the safe generation moves (`set_safe_generation`), and a rule `delete_old_metadata_blob`
removes one listed blob per step, in any order, in steps that may overlap the next snapshot.
The Java deletes the whole list in one bulk call that only logs a failure; the model is finer
and does not represent a failed or partial bulk delete. The proved clauses say that no listed
blob is one that a reader or an operation in flight still needs.

Failure of any of these writes fails the finalize with no cleanup. Failure of
the root protocol does not imply the root blob was not written.

The first headline theorem lands here: with a single sequential operation and
masters that can fail over, the repository is intact at every step, and a
finalized snapshot is restorable.

## 10. Delete, clone, cleanup, and concurrency (historical monolith theories: `Blob_Store_Repository.thy`, `Snapshots_Service.thy`; tag `m3`; the component theories replace them)

This is where most of the risk and most of the value is, so the concurrent
snapshot and delete rules are built early (M6, before any fault model) and get
the most time. Clone and cleanup follow at M10.

- **Delete** (`deleteSnapshots`). Compute a new `repository_data` without the
  snapshot, write new shard generation blobs, write the root via the protocol of
  section 6, and only then delete unreferenced blobs. Prove that the blob set it
  deletes is referenced by no snapshot in the latest generation. This is the
  maintainer's argument for JAVA-3, and it is what the proof must establish: a
  master reading a stale root can only go on to read a deleted blob if it
  belongs to a deleted snapshot, and those reads are not required to succeed.
  Otherwise it is in the middle of a write that will fail because it is no
  longer the master. Other masters never touch shard generation blobs, and all
  other blobs stay in place until no snapshot references them. The model has no
  retention window for old root generations. If the proof cannot be completed
  without one, JAVA-3 reopens.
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
  `WAITING`, `STARTED`; the Java has no `META_DATA` state, see M3.4) and the per-shard queueing rule: one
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

## 11. New-master takeover and generation recovery (historical monolith theories: `Snapshots_Service.thy`, `Blob_Store_Repository.thy`; tag `m3`; the component theories replace them)

Zombie masters (section 5, M7) are the old master still acting. This section is the
other half, and is deliberately a later milestone (M11): the *new* master picking
up what the old one left in cluster state, and the repository coming up when
cluster state does not know its generation.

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
  the exact takeover paths in `SnapshotsService.applyClusterState` at M11.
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

## 12. Restore (historical monolith theories: `Restore_Service.thy`; tag `m3`; the component theories replace them)

A read-only operation (`RestoreService`, `FileRestoreContext`): choose a
snapshot from a generation, read the blobs under `restorable`. Its content is
mostly the theorem that `restorable` really does imply every `read_blob` the
restore performs succeeds, plus the claim that the restore can run concurrently
with any other operation, including a delete of a different snapshot. A restore
racing a delete of the *same* snapshot is prevented in the Java by cluster-state
checks (`restore_in_progress` and the snapshot-in-use protection in
`RestoreService` and `SnapshotsService`), so model the protection and prove that
a snapshot being restored, or backing a mounted searchable snapshot, cannot be
deleted. The mount case is the same protection with a longer lifetime, and is
modelled only as "this snapshot is in use". The searchable-snapshot read path
itself is not modelled. Remote restore reads (from another cluster's repository)
will find the root by listing (A10). The remote read-only case is modelled as its own actor
and proved in section 16.
The reads a restore performs, in the order of the Java (steps/M0-java-notes.md
section 5), define what `restorable` must guarantee. The master reads the safe
generation's `repository_data`, picks the snapshot, and reads the root
`snap-<snapshot uuid>.dat`, optionally the root `meta-<snapshot uuid>.dat`, and
for each requested index the `indices/<index id>/meta-<blob id>.dat` found
through `index_meta_data_generations`. Each data node then reads the shard-level
`snap-<snapshot uuid>.dat` and the non-virtual data blobs it names. It does
**not** read the shard generation blob. Virtual data blobs are never stored.

## 13. Multiple repositories and projects (all theories; `Repositories_Service.thy`)

A cluster can hold many repositories, and with multiple projects each project
has its own set (`ProjectRepo` pairs a `ProjectId` with a repository name;
`BlobStoreRepository` carries its `projectId`). The per-repository
rules are written first as rules about one repository's state. That is the
natural shape of the production code, and every rule is already
repository-local. At M13 the model is refined in place:

- **The global state becomes a map from `project_repo`** (`project_id`,
  `repository_name`) to the per-repository record (blob container,
  `repository_metadata`, the three `*_in_progress` collections, restore state
  and ghost state).
- **The step relation of `System.thy` is rewritten as a per-repository step
  lifted to the map.** The **frame property** (a step on one `project_repo`
  leaves every other entry unchanged) then holds by construction, and the
  invariant of README.md section 4 becomes a per-entry statement whose pointwise lift
  gives the whole-system theorems. A rule that must touch two repositories
  needs a justification in the traceability table.

Because the earlier rules were already repository-local, the lift should be
mostly a change to the system theories (`System_State`, `System_Steps`) and the theorem statements in `System_Headline.thy`. If
a rule turns out to depend on state outside its repository, that is a finding.

The rest of M13 is the part that was genuinely absent before:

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

The cluster-state register of section 5 stays a single register: the
per-project cluster state (`ProjectMetadata`) is a partition of it, and
assumption A2 applies to each partition. We make no claim about ordering
across projects.

**As built.** The model took a different route from the first two bullets: a
world is a function from `project_repo` to the existing `system` (or zombie or
remote world) and a world step is a step of one entry, defined once and generic
in the transition system (`Repositories_Service.thy`). No existing theory
changed. A7 is the predicate `container_paths_disjoint` on the container paths
and is not used inside any proof but `physical_address_injective`; the lifting
lemma `repositories_reachable_local` carries every theorem to every entry.
Item 3 holds in the sense that the shared master and data nodes are steps of
every entry and no proof uses a capacity fact. Item 4 is not built: registration
is not a step, and re-registering a container that already holds blobs (cluster
state fresh, generation unknown) is OPEN-13.

## 14. Repository format versions and rolling upgrade (all theories)

The repository records a format version (`repositoryFormatIndexVersion`), and
behaviour depends on it (for example `useIndexGenerations`, and which root
and shard blobs a write produces). During a rolling upgrade, masters and data
nodes of different versions work on the same repository.

This is introduced at M14 by refining the existing types in place:
`repository_metadata` gains a `repository_format` field, every rule that writes
a blob reads it, and each master and data node gains a supported range. The
earlier rules, which assumed the single current format, are rewritten to be
parametric in it, not kept beside a versioned copy. M14 then adds the
behaviours that differ between formats and the rule for the version bump, and
proves the headline theorems with nodes of mixed versions, and that a format
upgrade never leaves a generation that an older, still-supported reader cannot
use. No theory is added.

## 15. Further safety properties

The headline statements `no_lost_updates`, `generation_monotonic` and
`scheduling_exclusion` are in README.md section 4. The properties behind them and
the supporting invariants are described here.

- **No lost updates.** A finalized snapshot appears in every later generation
  until a delete of it starts, and a completed delete is never undone.
  (Model: `no_lost_updates` is proved over the ghosts `written_repository_data`
  and `finalization_generations` for a single master. Deletes do not exist yet,
  so the clause covers every finalized snapshot, and a stale master, which
  would break it, is not modelled. The safe generation is also proved
  monotonic with `reset_step` empty.) A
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
  may list *more* shard snapshots than `repository_data` does. (The model's
  blob content is a map from snapshot name to the snapshot's data files, as the
  Java's `BlobStoreIndexShardSnapshots` is a list of entries **keyed by snapshot
  name**; the shard-state identifier is left out. The lower bound in item 1 is per
  snapshot, by name, and the model proves the inclusion `shard_snapshots_listed`.
  Names of the entries are bounded above by the recorded snapshots
  (`shard_names_recorded`), which holds only while the model has no delete, no
  failed shard and no ambiguous write; those rules must relax it. Every other
  clause is an inclusion so that those rules can be added without restating it.) This is the
  normal case, not an anomaly: the shard generation blob is written in step 5
  of section 7 before the snapshot is finalized, and orphans or pending-deletion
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

## 16. Remote cluster with the repository registered read-only

Another cluster can register the same repository read-only and restore from
it, with no access to our cluster state. This is the case A4 permits, and it
is the strongest external promise the repository makes. Model it as a
`remote_reader` actor with no cluster-state interaction and only read
operations on the blob container, with an arbitrarily stale view:

- It finds the generation by `list_blobs_by_prefix` on the repository root
  (stale lists allowed), taking the highest `index-<generation>`. The model lets
  the listing return any generation that was written and present at some time,
  not only the latest, and including one written but not committed. Reading it
  either fails cleanly or returns intact data (A10). `index.latest` is excluded
  from the model until much later: it is best-effort and a stuck master can
  overwrite it with an older generation.
- It reads `index-<generation>`, may keep that `repository_data` for an
  arbitrary time, and later reads the blobs of a snapshot in it.

The statement `remote_observed_snapshot_restorable` is in README.md section 4.

Plain reading: if a read-only remote cluster has successfully read a
generation containing a snapshot, then it can restore that snapshot at any
later time as long as no delete of it has started. A remote that read a
stale generation is covered, because `no_lost_updates` puts the snapshot in
every later generation while the snapshot is not being deleted, and the
cleanup rules (10) never remove a blob that any such generation references.
Once a delete has started the remote may fail, and the theorem says nothing,
because that is the permitted outcome. What must still hold in that case is
that the remote's read *fails* (a blob or generation is missing) and never
returns wrong data, which is a corollary of write-once blobs and
content identity (README.md section 3). A remote read of a generation that has already
been cleaned up is likewise a clean failure.

No retention rule for old root generations is needed for this theorem
(JAVA-3): a stale generation's snapshot that is not being deleted has all its
blobs in place, because a delete removes only blobs no snapshot references. If
the stale generation's own root blob has been removed, the remote's read of it
fails cleanly, which is permitted. The proof should confirm this, and report
whether the remote's view has any limit.

## 17. Modelling requirements from known failure shapes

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
   invariant (10) is stated for **every blob name a later write can
   recreate**, not only for data and metadata blobs reachable from a shard
   generation. Names derived from a `snapshot_id` are exactly such names.
3. **A retried request gets a fresh snapshot id (JAVA-8).** At the pinned commit
   the id comes from the request (`SnapshotsService.createSnapshot` takes
   `request.uuid()`), so it is fixed before the cluster-state task runs and a
   retried create reuses it: this is the hazard of #167743. The model assumes the
   fixed behaviour, the one before #110216, in which the UUID is generated when
   the task executes, so every execution has a new id. The create request is still
   an actor that can be re-delivered or retried after an earlier execution, but a
   retry is a new snapshot with a new id, which cannot write the derived-name
   blobs of an earlier one. The retry may fail on the snapshot *name*
   (name-in-use), which the model does not represent; that is not a safety
   problem. A3 covers the snapshot UUID accordingly. The theorems depend on this
   Java change.
4. **Ambiguous cluster-state outcome tied to a master change.** The retry in
   the Java is triggered by a cluster-state update that reports failure
   (`NotMasterException` or `FailedToCommitClusterStateException`) but took
   effect. Because that failure triggers a new election, the retry runs in a
   *new* master session, which starts from `localNodeIsNewMaster`. The old
   session's in-flight blob operations, including a delete's cleanup, can
   still land. This is covered by the relaxed A2 and the corresponding step
   in M7, and is what lets the retried create and the earlier delete's
   cleanup interleave.

The property that notices this class is `intact`, in particular its
requirement that every blob a snapshot in `repository_data` references,
including the root `snap-` and `meta-` blobs, is present. Because the
counterexample is a deep interleaving, expect to find it from a stuck
proof goal (CONVENTIONS.md section 4) and not from Nitpick.

When further failure shapes are found, add them here with the requirement they
impose on the model, as a checklist to review at each milestone.

## 18. Later milestones in detail (the S-U-F plan)

This replaces the earlier versions of this section. It is built on the subsystem contracts (`doc/contracts/`), which
are hypotheses that each milestone tests with a contract review (`steps/CONTRACT-REVIEW.md`).

### The three phases

By the end of M2 the model had 46 theories and 17,000 lines, for one master, sequential snapshots, no delete and no
faults. The cost is in one global invariant, where every rule needs a preservation lemma for every clause. The plan
changes how the next parts are built, in three phases:

- **Phase S, the subsystems (M3 to M5), happy path.** Each subsystem one by one, leaf first, proved against its
  contract under its rely conditions. *Happy path* means a reliable blob store (every operation has one outcome), one
  master, no zombies and no failures.
- **Phase U, the use cases (M6), happy path.** The use cases one by one (create, delete, concurrent create and
  delete, restore). The work is on the *relationships between subsystems*: each use case is proved from the
  contracts alone, with a handful of system-level clauses, and discharges the rely conditions between subsystems.
- **Phase F, the faults (M7 onward), progressively.** Each fault is added to the subsystems it affects, in order of
  how many known bugs it reaches, and then the use cases that depend on any guarantee that changed are re-checked.

Phase S and phase U use the reliable model on purpose. The interfaces are **fault-capable from the start**, so that
adding faults later widens a subsystem's implementation and does not change the interface the use cases were proved
against.

### Numbering

Two levels: a milestone `M<n>` and its steps `M<n>.<k>`. A milestone ends with its code review `M<n>-R` and its
contract review `M<n>-C`, and is tagged `m<n>`. (An earlier draft grouped M3 to M5 as sub-milestones `M3a`, `M3b`,
`M3c` with steps numbered across them. They are now the milestones M3, M4 and M5. The earlier draft's M4 (use cases)
is M6, and its M5 onward are shifted by two. Reports and briefs of closed steps keep the numbers they were written
with, and the mapping is in `steps/README.md`.)

### No monolith in the final model

The monolithic model of M1 and M2 (one global state record, one step relation that is a disjunction of every rule, one
global invariant) is **not acceptable in the final model, whatever its size**: the model must match how people reason
about this system, which is in terms of its components and their interfaces (user direction, recorded in
`doc/decisions.md`). So there is no fallback to factoring the monolith's proofs. Each subsystem is built as a **primary
component**: its own state types, its own rules, its own local invariants proved under an explicit rely, and an interface of
events and shared objects. The system is their composition (M5.4). The monolith theories stay in the repository, unchanged,
as the source to port from, until the system layer reproduces the headline theorems and they are deleted (M6.6). The tags
`m2` and `m3` keep them.

### Rules for the happy path that keep faults cheap later

1. **Event alphabets include the failure outcomes.** The events at every interface carry the outcomes the Java has:
   `shard_snapshot_result(success | failure)`, `finalize_done | finalize_failed`, `delete_done | delete_failed`,
   `published | publish_failed`, a cluster-state task result of applied, failed or ambiguous, and a blob operation's
   outcome set (already a set of outcomes, a singleton on a reliable store). In phases S and U the failure outcomes are
   present in the type and never taken. Use-case proofs are written against the full alphabets.
2. **Guarantees are stated "for every outcome".** A guarantee must be true for failure and ambiguity as well as
   for success. The contract documents already use this form. Where a happy-path proof only shows the success case,
   it says so in the status table.
3. **No structure that only a single master allows is baked into an interface.** Operation records are keyed in a way
   that a session identifier can be added later, as a refinement in place.
4. **Safety only.** No smoke tests, no non-vacuity demonstrations, no liveness (COMMON.md).

### The fault pass (phase F)

Each fault step in phase F ends with a short pass:

1. Widen the affected subsystem's implementation model to take the new outcome, and re-prove its guarantees. Note any
   guarantee or rely condition that had to change.
2. For each guarantee that changed, list the contracts and use-case proofs that cite it (the dependency map of
   `doc/contracts/README.md`), and re-check them. A use case that cites only guarantees that did not change is not
   touched.
3. Update `doc/contracts/status.md`. A guarantee found false is recorded as such (as RP-G8 was), and the fix is a
   decision for the user if it moves a cut point.

### M3: foundations and scheduling (phase S)

- **M3.1** Snapshot names and the shard generation blob keyed by name.
- **M3.2** The contract framework: an event alphabet per subsystem, an environment whose moves are constrained by the
  rely conditions, and the pattern "this implementation model satisfies this guarantee under this rely" as a locale. It
  also holds the shared event `report_shard_generation` of SH and SIP. Basics theories, named for what they hold.
- **M3.3** The framework fix (a rely may depend on the subsystem's local state, as SH-R1 requires) and the fault-capable
  interfaces (rule 1 above), at the **boundaries between subsystems**: the event types with their failure and ambiguous
  outcomes for the shard result, finalize, delete, publish and the cluster-state task result, recorded in the contract
  documents. The blob container's internal responses are not widened until phase F, because that would force a failure
  branch into every rule.
- **M3.4** The SIP machine alone, with no blobs: snapshot entries and shard statuses (`INIT`, `SUCCESS`, `QUEUED` first),
  deletion entries, in-use markers, and the events of the contract. Prove SIP-G1 (one active shard snapshot per shard),
  SIP-G2 (generation hand-over), SIP-G3 (a delete excludes work), SIP-G4, SIP-G5, SIP-G7 and SIP-G10. SIP-G6 and
  SIP-G8 needed failures and waited for phase F; the failed and missing statuses and the abort were built in M9 (SIP-G8 for FAILED and MISSING proved, SIP-G6 stated; see `doc/contracts/status.md`), and SIP-G4 and the clone side of SIP-G7 in M10.
- **M3-R, M3-C.**

### Decisions after the M3 contract review

- `delete_response` gets the new safe generation and shard generations, as the Java's response carries them. This is an
  interface fix made when the delete is built (M5.1), not a cut-point error.
- The finalize hand-over stays as built: `finalize_start` carries the snapshot and the expected generation, and the shard
  results are read from SIP's entries, so FN's model takes them from the shared cluster state when it is connected (M6.1).
- Re-basing of `repositoryStateId` stays one step shared by SIP and RP; the system layer's commit rule calls both sides
  (M6.1). `report_shard_generation` stays one shared event, whose joint step is M6's.
- Boundary types for the cluster cleanup and the create and delete requests move into `Boundary_Events` when M10 needs them.
- Nothing is marked discharged by SIP until the system layer uses it (M6). Until then the rely conditions SH-R1, SH-R2,
  FN-R1, FN-R4, RP-R5, DC-R1, DC-R3 and RS-R2 hold only because the monolith is sequential.
- A guard against a redundant delete entry (a delete already covered by an existing entry) is added with the delete
  rules (M5.1).

### M4: the data path (phase S)

- **M4.1** The shard snapshotter (SH-G1 to SH-G5) as a **primary component** against SH-R1 to SH-R5: its own local state
  (the data node's records), the blob container as shared state, the marker in and the result out as boundary events, and
  rules defined directly over those types. It imports only data-level theories and never the monolith's state. The proofs
  of the local steps are ported from the monolith. The step ends with a recipe for the other components to copy.
- **M4.2** The root protocol (RP-G1 to RP-G6, the master's reader RP-G8) as a primary component, following the recipe of
  M4.1. Make RP's contract the interface, not a copy, since delete is its second caller.
- **M4.3** The finalizer (FN-G1 to FN-G5) as a primary component, with RP as a black box. Add the index-metadata deduplication that the model
  lacks (DC-G6 needs it) and the idempotent `add_snapshot` (FN-G4).
- **M4-R, M4-C.**

### M5: removal and reading (phase S)

- **M5.1** The delete as a primary component, up to `Delete_done` (DC-G4, DC-G5). Compute the new data without the deleted
  snapshots (a pure data-level `remove_snapshots`, like `add_snapshot`); rewrite the shard generation blobs of the affected
  shards under **new UUID names** without the deleted snapshots' entries and without the files only they used; request the
  publication from RP; on `Published` report `Delete_done` with the new safe generation and shard generations (the
  `delete_response` interface fix of the M3 review); and **fix the removal list at that moment**. The list is emitted as a
  boundary event, as the finalizer's is. The delete requires the snapshots not to be in use and no other operation to run
  (SIP-G3, SIP-G7: rely). Also: the SIP machine gains the no-op branch for a delete already covered by an existing entry (the
  M3 review's open question), and its guarantees are re-proved.
- **M5.2** The removal tails as a primary component (DC-G1, DC-G2, DC-G3, DC-G6, DC-G7): the finalize tail and the delete's tail
  under one removal contract. A removal record holds a list fixed earlier and removes one blob per step, in any order. The
  **protected set is a system-layer clause owned by DC**; the component's rely says what no other component may do to what the
  list names (nobody reads a listed blob after it is fixed; no component re-creates a listed name), and its guarantees say a list
  never contains a blob referenced by the data of the safe generation or by an in-flight finalize's data. Shared blobs (dedup and
  index-metadata sharing, DC-G6): a data or metadata blob is listed only when no remaining snapshot and no listed-by-another
  entry references it. No retention window (JAVA-3). Read the Java first for one open point: whether the finalize tail can overlap a
  delete (is "finalization done" `onResponse` or `onDone`?). Model what the Java does.
- **M5.3** Restore (RS-G1 to RS-G5), as a primary component, with the in-use rule (SIP-G7), so `restore_reads_succeed` holds with
  deletes.
- **M5.4** The footprints (D14). Every finished component defines a `protects` footprint, the blobs it currently relies on, and proves it
  stable under its own steps and any step that satisfies its rely: the shard snapshotter, the finalizer, the root protocol and the delete
  (restore did it in M5.3; SIP is blob-free and the removal component protects nothing). Additive: new theories per component, no change
  to the components. Each footprint also satisfies the removal component's assumption that removing blobs never grows it.
- **M5.5** The system. A system state that contains the components' local states, the shared objects (the blob container, the repository
  metadata register, the ghosts) and the SIP machine's state; a view from the system onto each component's local and shared parts; the
  system step relation, in which every step is a local step of exactly one component (or a joint event of several) and looks like an
  environment step to the others; the frame lemma saying so; and the **closure theorem**: if every component's guarantee holds in the
  system and every system step of another component satisfies a component's rely, then every guarantee holds in every reachable system
  state. The rely obligations are stated as explicit hypotheses here and proved in M5.6. Needs, from the reviews: joint events with any
  number of participants (the RP commit has three sides), one root-event type shared by RP and FN, FN's shard-result view as a view of
  SIP's state, and the framework changes of `doc/decisions.md` D5. No component's implementation is opened.
- **M5.6** The rely discharge. Prove, for every pair of components, that a step of one satisfies the other's rely, citing guarantees
  and the footprints; instantiate the removal component's abstract protected set by the union of the footprints plus the blobs the safe
  data reaches (D14, D15: a fixed-but-unemitted list is a virtual record); state and prove the one cross-cutting protection clause. Then the
  closure theorem of M5.5 is unconditional. This is where the complexity of the model will concentrate, and where the architecture is tested.
- **M5-R, M5-C.**

### M6: the use cases (phase U)

Each use case is proved from the contracts alone.
- **M6.1** Create a snapshot (SIP, SH, FN, RP, BC): `created_snapshot_restorable`, `no_lost_updates`, immutability, with
  `delete_started` still empty.
- **M6.2** Delete (DC, RP, SIP): `delete_is_all_or_nothing`, the protection of shared blobs, `delete_started` set by the
  delete's start so that the statements above have a non-vacuous premise and are restricted to snapshots whose delete has
  not started.
- **M6.3** Concurrent snapshots: queueing per shard, generation hand-over, serialised finalizes.
- **M6.4** A snapshot and a delete concurrently: the delete waits, a snapshot arriving during a delete waits, a delete
  aborts an in-progress snapshot whose data node keeps writing (a miniature of the zombie). Includes the race noted in
  M2.2: a shard snapshot reuses a blob that a delete of an earlier snapshot would remove. `scheduling_exclusion` in its
  final form.
- **M6.5** Restore alongside create and delete (the in-use rule).
- **M6.6** (done) The headline theorems at the system layer, from the composition (`System_Headline.thy`). Then the monolith
  was retired: the monolithic theories were deleted (the tags `m2` and `m3` keep them), after checking that every theorem of
  its `Safety.thy` is proved at the system layer or superseded (`steps/M6-6-report.md`, D78).
- **M6-R, M6-C.**

### M7 onward: the faults (phase F), in order of bug yield

- **M7, store outcomes, cluster-state ambiguity, zombie masters and the two Java fixes.** In this order, each followed by
  the fault pass: (1) an ambiguous `write_blob` with deferred cleanup and the root-generation resolution (JAVA-6, RP-G7);
  (2) a partial bulk delete; (3) a partial new blob under its final name; (4) the register with master sessions and a
  zombie master whose blob writes land late; (5) a cluster-state task that fails ambiguously, ends the session, and a
  retried create that gets a **fresh** snapshot id (JAVA-8). The contracts to test: BC outcomes, CS-G2, CS-G3, RP-G4,
  RP-G7, and the open question whether a zombie's rejected root write counts as a written generation.
- **M8** Remote reader (RR): the actor, finding the root by listing (A10), `remote_observed_snapshot_restorable`.
- **M9** Shard failure, node failure, disconnects and reassignment (SH-G3, SIP-G6, SIP-G8).
- **M10** Clone (a new contract) and the repository cleanup operation (DC, SIP-G4).
- **M11** New-master takeover (MT-G1 to MT-G5) and the unknown-generation recovery (A8).
- **M12** Store-weakening sweep.
- **M13** Multiple repositories and projects (frame property, isolation, lifecycle).
- **M14** Repository format versions and rolling upgrade.
- **M15** Optional: a two-cluster misuse model (A4), an overlapping-namespace model (A7).
- **M16** Much later and deliberately deferred: the full-cluster restart (JAVA-7, CS-G5, MT-G6).
- **M17** Later, after M11: the repository object's local view of the repository data (applied `metadata`, `latestKnownRepoGen`, the cached `RepositoryData`, the non-atomic `updateState`, best-effort mode, the create's capture and read). Models JAVA-12 and restates A11's current-data assumption as a theorem (the maintainer asked for this as its own milestone).
- **M18** Later, after M11 (not a repository-integrity property): restores in the cluster that owns the repository never fail on a missing object, and a restore that cannot be served fails before any shard is created (JAVA-9, `red` health). Strengthens RS-G2; needs the restore's data read and in-use marker as separate steps (built: `restore_reads`, then the marker task `restore_start_shards`), and replaces the `restore_starts_safe` assumption (D42) by the marker task's check `restore_task_checks` (A26, D149).

See [doc/invariants.md](doc/invariants.md) for the system's invariants in plain language (assumptions, breaking interleavings, where they will change).
