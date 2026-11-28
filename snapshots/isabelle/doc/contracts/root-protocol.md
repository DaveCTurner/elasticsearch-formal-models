# Root protocol (RP)

Status: partly modelled (the writer side, for one master). Subsystem layer. Per-row status: [status.md](status.md).

## Java

`BlobStoreRepository.writeIndexGen`, `ensureSafeGenerationExists`, `markRepoCorrupted`,
`maybeWriteIndexLatest`, `getRepositoryData` and `doGetRepositoryData`, `updateRepositoryGenerationsIfNecessary`.
Notes: `steps/M0-java-notes.md` sections 3 and 4. Upstream: issue #165731 (JAVA-6).

## Owns

The root generation blobs `index-<generation>` (and `index.latest`, which the model excludes, A10), and the two numbers `generation` (safe) and
`pending_generation` in `RepositoryMetadata`.

## The view from outside

**Publish**: given new repository data `RD'` and the generation `g` it was built on, either make `RD'` the
safe data of a new generation, or fail. A failure may be ambiguous: the root blob may have landed.
**Read**: the master reads the data of the safe generation. Outside readers read the highest generation
they can find.

## Events in

- **`write_index_gen(RD', expected g)`** from the finalizer, the delete, clone or cleanup. The caller has
  written every blob that `RD'` references (RP-R3).
- **`get_repository_data`** by the master. **`read_root`** by an outside reader (RR).

## Events out

- **`published(new generation)`**, with the caller's state filter applied in the same step.
- **`publish_failed`**, possibly ambiguous.
- The data read.

**Alphabet** (`Boundary_Events.thy`). In: `root_write_request` (`Write_index_gen repository_data
expected_generation`). Out: `root_write_result` (`Published generation` | `Publish_failed`). `Publish_failed` is in
the type and is not taken in the happy path; it is possibly ambiguous, the root blob may have landed. The Java method
is `writeIndexGen`; the type is named for the request so as not to collide with the in-flight record
`write_index_gen` of the model. `get_repository_data` and `read_root` are reads, not part of this alphabet.

## Internal steps

0. Local check: the data being built on has generation `g`. 1. Cluster-state task: `pending := pending + 1`,
giving `g_new`. 2. On a snapshot thread: `blob_exists(index-g)` (the corruption detector: if absent, mark the
repository corrupted and fail), then create-if-absent write of `index-g_new`. (The Java also overwrites `index.latest` here, best effort. The
model excludes that step, A10.) 3. Cluster-state task, atomically: require `generation == g` and `pending == g_new`, then
`generation := g_new`, apply the caller's state filter, and re-base the expected generation of other
operations. Before any of this, when `pending > generation`, **resolve the root generation** (RP-G7).

Two details of the Java that the list leaves out. Step 2 also fails with `IllegalArgumentException` when
`latestKnownRepoGen >= g_new` (BSR 3182-3189), a local check the model does not have. And the Java's step 1 reads
`pending` from the repository object's cached metadata, not from the state the task modifies (BSR 3093, JAVA-6), so the
model, which reads the cluster state, is stronger than the Java in RP-G1.

## Guarantees

- **RP-G1 (unique claims).** Each generation number is claimed by at most one write, because step 1 is a
  task of the register and takes `pending + 1`.
- **RP-G2 (write-once).** `index-g_new` is created with create-if-absent and is never overwritten. A later
  write never targets a generation at or below `pending`.
- **RP-G3 (write-before-reference).** The data of a generation never references an absent blob at the time
  the generation's root blob is written.
- **RP-G4 (atomic commit).** The safe generation, the caller's state filter and the re-basing change in one
  task. A write whose claim has been superseded fails in step 3 (`generation != g` or `pending != g_new`), so a
  zombie master cannot commit.
- **RP-G5 (safe generation).** The safe generation never decreases, is never the corrupted sentinel, and its
  root blob is present and intact. The pending generation is never below it.
- **RP-G6 (no lost updates).** The data written at any generation keeps every snapshot of the data at the
  generation it was built on, with the same shards and references. So a finalized snapshot is in every
  generation written from its finalization on, until a delete of it starts.
- **RP-G7 (resolution, JAVA-6).** Before a write starts with `pending > generation`, the model resolves the
  state: list the root, take the greatest existing generation in `[generation, pending]`, read it and make it
  safe; copy it forward with create-if-absent until `generation == pending`; a generation above `pending` is
  corruption and blocks writes. The next write therefore never builds on data older than what a reader of
  another cluster may already have seen. **This is a required Java change** (the issue is open). Needed from
  the fault milestone.
- **RP-G8 (readers).** The master reads exactly the safe generation and never lists (in the normal consistent
  mode). Outside readers, and the master in best-effort mode, find a root **by listing** the repository root and
  taking the highest `index-<generation>` they see, which may be a generation that was written but not
  committed. Every snapshot in a generation they can read stays restorable until a delete of it starts: its restore blobs are
  present once the writer's obligation RP-R3 held (`finalized_snapshot_blobs_present`). The generation is *intact* (every
  referenced blob present, shard generation blobs included) only while it is the safe generation: the finalize cleanup
  removes obsolete shard generation blobs while an older root may still be present, and a restore never reads them
  (RS-G3). `index.latest` is excluded from the model (A10).

## Rely conditions

- **RP-R1 (register).** Atomic tasks, a superseded master's tasks fail. Discharged by: CS-G1, CS-G2.
- **RP-R2 (conditional create).** A create-if-absent of an existing name does not change it. Discharged by:
  BC-G3 (and the assumption that every supported repository type provides it).
- **RP-R3 (caller's obligation).** Every blob `RD'` references is present when step 2 writes, and stays present
  until the commit. Discharged by: FN-G2 (finalize), DC-G1 (delete: the new data references only what remains),
  and DC-G2 (nothing removes them meanwhile).
- **RP-R4 (the expected root is present).** `index-g` is present when step 2 checks. Discharged by: DC-G2
  (the finalize cleanup removes only roots below the safe generation, after the commit).
- **RP-R5 (one writer).** No other operation writes a root concurrently. Discharged by: SIP-G5.
- **RP-R6 (listing for resolution).** The listing used by RP-G7 is consistent. Discharged by: A8.
- **RP-R7 (ambiguity ends the session).** An ambiguous failure of a cluster-state task ends the master's
  session. Discharged by: CS-G3.

## Independence

Two writes are ordered by the register: step 1 gives distinct claims and step 3 serialises commits. The
blob effects of two writes touch different names (RP-G1) and commute.

## Faults and zombies

A zombie master can still run step 2 for a generation it claimed before it was superseded, so its root blob
may land after the new master has committed higher generations. Its step 3 fails (RP-G4). The orphan root is
below the new safe generation, so it is below every later claim, but it is a written generation whose data may
lack later snapshots. RP-G6 therefore states "from the finalization generation on" and the faults milestone
must decide whether a rejected write counts as a written generation (the M2.5 report notes this).

## Existing model

`Blob_Store_Repository.thy` (the `write_index_gen` record, whose positions are `Set_pending_generation`,
`Ensure_safe_generation_exists` / `Mark_repo_corrupted`, `Write_index_blob`, `Set_safe_generation`),
`Blob_Store_Repository_Write_Index_Gen.thy` (the rules from `start_write_index_gen` to `set_safe_generation`),
`Cluster_State.thy` (the tasks), the clauses of `Generation_Invariants.thy`, `Integrity_*`, `Restore_Invariants.thy`
and `Restore_Finalization_History.thy` (`written_data_keeps_finalized`, the ghosts `written_repository_data` and
`finalization_generations`), and the theorems `generation_monotonic`, `generation_read_never_decreases`,
`no_lost_updates`, `index_blobs_write_once`, `repository_never_corrupted`. RP-G1 to RP-G3, RP-G5 and RP-G6 are
proved for one master. RP-G4's rejection and re-basing, RP-G7, outside readers and every zombie case are not modelled.
The ghost `written_repository_data` is set when the root blob is written, before step 3, so a rejected write would count
as a written generation: that is the decision the open question below leaves to the fault milestone.

## Open questions

- Which writes count toward "written generations" when a zombie's step 3 fails (above).
- `index.latest` and `SUPPORT_URL_REPO`: **excluded from the model until much later** (A10). A stuck master can
  overwrite `index.latest` with an older number, so it is not a sound way for a reader to find the root. The model
  has no rule, blob name or content for it.
- The reset of `generation` in the unknown and empty cases in step 1 (MT, A8). `reset_step` is empty in the model, so
  `generation_monotonic` has no exception.
- The zombie master's root blob is written before step 3 rejects it (above). Proofs of RP-G6 use that the safe
  generation equals the finalize's expected generation throughout (`operation_generations`), which a zombie breaks.
  The fault milestone either excludes rejected writes from the ghost or moves the check before the write; the contract
  should then state which (M7).
- RP-G4 is stated, never exercised: no step of the model fails step 3.
