# Root protocol (RP)

Status: modelled (the primary component proves G1 to G6 and G8 for the writer side; G7 and the failures are the system rules of the root faults and the resolution, per-row status in status.md). Subsystem layer. Per-row status: [status.md](status.md).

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
  the generation's root blob is written. Since M7.3 'absent' includes a partial blob: the references of the data are present, that is complete (`present_blobs`). The root generation blob itself is written atomically (`write_blob_atomic`, A15), so a failed root write leaves no partial `index-N`.
- **RP-G4 (atomic commit).** The safe generation, the caller's state filter and the re-basing change in one
  task. A write whose claim has been superseded fails in step 3 (`generation != g` or `pending != g_new`), so a
  zombie master cannot commit. The commit is a **joint event** with SIP and with the caller (`Published`; in the system `root_publish_finalize` and `root_publish_delete`, one step, D68, so the register's generation equals SIP's safe generation in every state): RP's side is the register change
  (`generation`, `pending`); the state filter and the re-basing of the expected generation of other operations are **SIP's side** of
  the same step (SIP-G5), not RP's work, and the component leaves them out.
- **RP-G5 (safe generation).** The safe generation never decreases, is never the corrupted sentinel, and its
  root blob is present and intact. The pending generation is never below it.
- **RP-G6 (built on the safe generation).** The data a write publishes is exactly the data its caller sent, and the
  caller built it on the safe generation's data: at the commit the safe generation is the expected one and the data written
  at it is the data the caller read (component: `rp_g6_commit_built_on_safe`, with `start_carries_request` and
  `internal_steps_carry_data`). RP does **not** promise that the published data keeps the snapshots of the data it was built on:
  a delete removes snapshots, so that is false for it. "Keeps snapshots" is the caller's: FN-G1 for a finalize (it adds one and
  keeps the rest), and for a delete DC's own statement of exactly which snapshots it removes (DC-G5 `dc_g5_published_data`, DC-G6; modelled in M5.1). The system-level
  consequence, that a finalized snapshot is in every generation written from its finalization on until a delete of it starts
  (`no_lost_updates` in the monolith), follows from RP-G6 and FN-G1 together. At the system layer it is carried by the links (`link_old_data`: the data a finalize or delete
  built on is the register's data; `link_register_safe`: the register's generation is the safe generation in every state, D68) and not yet restated as a theorem (M6.6).
- **RP-G7 (resolution, JAVA-6).** Before a write starts with `pending > generation`, the model resolves the
  state: list the root, take the greatest existing generation in `[generation, pending]`, read it and make it
  safe; copy it forward with create-if-absent until `generation == pending`; a generation above `pending` is
  corruption and blocks writes. The next write therefore never builds on data older than what a reader of
  another cluster may already have seen. **This is a required Java change** (the issue is open). Needed from
  the fault milestone.
- **RP-G1 and the repository object (M17.1).** The Java's first write reads `metadata.pendingGeneration()` of the repository object (`BlobStoreRepository.java:3093`), the view's copy of the register, not the register. `Repository_View` models the object; the model's rows keep reading the register, which is at least the view's value, so the Java's first write can only repeat a claimed generation (refused by the write-once root blob), never skip one. The baseline of a node that restarts or registers the repository while `generation != pending` is the highest listed root (best-effort mode, `view_load`): a root present in some state (`view_read_is_root`), which is what the resolution (`root_resolve_adopt`) adopts when it lies in `[safe, pending]`; the Java has no range check at the view (JAVA-6's fix). See [repository-view.md](repository-view.md).
- **RP-G8 (readers; built in M8.1: every root at or above the safe generation, in particular the highest root of any state, is intact: `root_at_or_above_safe_intact`, `highest_root_intact`; older roots are not claimed).** The master reads exactly the safe generation and never lists (in the normal consistent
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
- **RP-R3 (caller's obligation).** Two obligations on the caller. (a) *Before the write:* every blob `RD'` references is
  present when the request is made (the component checks it as a guard on the start rule, `reachable_blobs ⊆ present_blobs`);
  step 2 then writes the root. (b) *Until the commit:* every such blob stays present (the environment
  conjunct `rely_root_references_stay`). Discharged by: FN-G2 (finalize), DC-G1 (delete: the new data references only what remains),
  and DC-G2 (nothing removes them meanwhile).
- **RP-R4 (the expected root is present).** `index-g` is present when step 2 checks. Discharged by: DC-G2
  (the finalize cleanup removes only roots below the safe generation, after the commit).
- **RP-R5 (one writer).** No other operation writes a root concurrently. Discharged by: SIP-G5.
- **RP-R6 (listing for resolution).** The listing used by RP-G7 may miss blobs (M12.2); the resolution needs no more: the generation found is checked to lie in `[generation, pending]` and the pending generation is at most one above the safe one, so there are two candidates, and the copy-forward write is create-if-absent. Discharged without an assumption: `root_resolve_list_guarantee` (no use of the listing beyond membership), `rp_g7_latest_is_greatest` (from `roots_not_above_pending`).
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

`Blob_Container_Store_Types.write_root_blob` states the root write by store type: `Atomic_root` is `write_blob_atomic` (A15, `write_root_blob_atomic`), `Direct_root` admits a partial `index-N` (`direct_root_may_leave_partial`). The root's format (`Repository_Format`) does not touch RP-G7: the resolution copies the bytes of a root forward whatever its version. No system theorem imports either theory.

**The component** (`Root_Protocol_Contract`, `_Rely`, `_Steps`, `_Guarantees`; imports `Contract_Events`, `Boundary_Events`, `Cluster_State`,
`Repository_Data`, `Repository_Data_References`). Positions `Claim_generation`, `Ensure_root_exists`, `Mark_root_corrupted`, `Write_root_blob`,
`Commit_root`; the rules are `root_start_write_index_gen` to `root_set_safe_generation` and the reader `root_get_repository_data` (a relation, not a step).
Events: `Root_requested` labels the start, `Root_answered (Published g)` the commit (the joint event with SIP). Rely `root_rely`: `rely_root_register_unchanged`
(RP-R1, RP-R5), `rely_root_roots_unwritten` (RP-R5), `rely_root_blobs_write_once` (RP-R2), `rely_root_roots_stay` and `rely_root_safe_data_stays` (RP-R4),
`rely_root_references_stay` (RP-R3 b). Proved in every reachable state (`root_guarantee_holds`): RP-G1 `rp_g1_unique_claims`; RP-G2 `rp_g2_write_creates_root`,
`root_index_blobs_write_once`; RP-G3 `rp_g3_write_before_reference`; RP-G4's task `rp_g4_atomic_commit`, `rp_g4_superseded_claim_fails` (the failed commit
has no step, so the rejection is stated, not exercised); RP-G5 `rp_g5_safe_generation`, `rp_g5_corruption_detector_never_fires`, `root_generation_monotonic`;
RP-G6 `rp_g6_commit_built_on_safe`; RP-G8 `rp_g8_master_read`. RP-G4 and RP-G7 under an ambiguous write are proved for the component in `Root_Protocol_Faults` (`root_fault_step`, `root_fault_guarantee`, `rp_g4_failed_write_leaves_orphan`, `rp_g7_latest_is_greatest`, `rp_g7_resolution`; D80); they are not yet rules of the system step (M7.2). FN's events `Root_write_sent` and
`Root_published` are not yet connected to `Root_requested` and `Root_answered` (M5.4).

**The monolith** (still the evidence for the system-level theorems): 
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
- Answered by M4.2: RP-G6 as first written (keeps snapshots) is false for a delete; restated above. The start guard `expected = generation` stands for the
  re-basing of SIP-G5 (a stale expected generation ends in a failure that is not modelled).
- The Java check `latestKnownRepoGen >= newGen` and the resets of `generation` are not in the component (M7).

## Assumptions and Java issues this contract depends on (M6-C)

A2 (cluster-state updates are linearizable, one master: RP-R1, by construction until M7), A9 (overwrites and reads are atomic, RP-R6 has no user), **JAVA-6** (the root generation is resolved before a write: the model reads `pending` from the cluster state inside the task, RP-G1 and `link_expected_safe`; the resolution rule RP-G7 is built in M7), A10 for RP-G8 (the safe generation is the only readable one until M8). Joint commit (D68): `root_publish_finalize` and `root_publish_delete` make the register and the master's safe generation change in one step.

## Faults (M7.1)

Positions `Fail_publish` (a failed or ambiguous `writeIndexGen`), `Resolve_list`, `Resolve_read`, `Resolve_adopt`, `Resolve_copy`; events `Publish_failed` and `Root_resolved`; the claim requires `pending = generation`. RP-G4: a failed write may leave an orphan root blob. RP-G7 (JAVA-6, assumed as a Java change): before a write when `pending > generation` the master lists the root generations (`list_blobs_by_prefix`, A8), reads the latest and adopts it or copies the safe data above it; `rp_g7_resolution`. `root_guarantee` gains `unresolved_intact` and `written_roots_present` (`root_fault_guarantee`). In the system the failure and resolution steps are `root_fault_alone`, the `Publish_failed` joints and `root_resolve_adopt`, and `root_protects` includes `unresolved_blobs`.

## M7.4: a zombie's root write

RP-R5 ('nobody else writes a root blob') holds for the zombie because its root step is the root component's own step: it creates the `index-<generation>` it claimed before the deposition and cannot claim, publish or resolve (the register is frozen). The new master claims above the pending generation only after the cluster state is empty (A16), and then resolves (RP-G7) as in M7.1. A write that its issuer reported failed but that lands after the resolution is not modelled; it is the continuation of M7.4 (an in-flight set and a late-landing rule).

M7.4 (D105): RP-G4 now has the late landing: a write reported failed (the ghost `root_inflight`) may create its root blob later (`root_late_landing`, create-if-absent). The footprint protects the in-flight data's references (`inflight_blobs`) so a removal between the failure and the landing cannot leave an unresolved root with missing references (interleaving (a)); the resolution's copy-forward finds a late root (Already_exists) and restarts. A17: late data, metadata and shard-generation blobs have fresh names and only leak.
