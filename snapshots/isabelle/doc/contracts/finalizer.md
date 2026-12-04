# Finalizer (FN)

Status: modelled for the happy path (M6: the use-case theorems of `System_Create_Safety` and `System_Snapshot_Safety` are evidence for FN-G1, FN-G2, FN-G4; a primary component proves G1, G2, G4, G5, composed in the system where FN-R1 to FN-R5 are discharged, with FN-R1 (c) proved (D73); G3, failure and a stale master are not modelled). Subsystem layer. Per-row status: [status.md](status.md).

## Java

`BlobStoreRepository.finalizeSnapshot` and `cleanupOldMetadata`, `RepositoryData.addSnapshot`. Called from
`SnapshotsService` (`endSnapshot`). Notes: `steps/M0-java-notes.md` section 2.

## Owns

The blobs it writes (the root and per-index metadata and the root `snap-` blob of one snapshot), the new
`repository_data` it builds, and its cleanup tail.

## The view from outside

An operation that is started when every shard of a snapshot has reported and that ends with the snapshot
published in a committed generation. The master's scheduling layer sees `finalize_start` and later
`finalize_done`.

## Events in

- **`finalize_start(snapshot S, expected generation g, shard results)`**: every shard of `S` is terminal (SIP: `completed`): a success with a generation, a failure or a missing shard (M9.1, D112). The results hold the successes only, so a snapshot with a failed shard finalizes as a partial snapshot (`failed_shard_not_claimed`). The event **carries** the results: they are the generations of the master's entry for `S` at that step (D53, D54), as in the Java
  (`SnapshotsService.java:2383`, `buildGenerations`). The finalizer reads them from nowhere else.

## Events out

- **`finalize_done(S, new safe generation)`**: reported when the new root is committed, **before the cleanup
  runs**. The commit is one joint step with the root protocol's register commit and the master's task that removes the entry and sets the safe generation (D68;
  `BlobStoreRepository.java:3221-3262`); no separate step reports it. The register's generation therefore equals SIP's safe generation in every state.
- **`finalize_failed(S)`**: possibly ambiguous (the root blob may have been written).
- **`cleanup_list(blobs)`**: the list of blobs the cleanup tail removes, fixed at the commit step and emitted after `finalize_done`.
  The tail (see DC) is a separate, later activity that is not the finalizer's. The component emits it as a step of its own (`Emit_cleanup_list`) right after
  the commit step, which is one joint step with the root protocol's commit and the master's task that removes the entry and sets the safe generation
  (`BlobStoreRepository.java:3221-3262`).

**Alphabet** (`Boundary_Events.thy`). In: `finalize_request` (`Finalize_start snapshot expected_generation shard_results`). Out:
`finalize_response` (`Finalize_done snapshot generation` | `Finalize_failed snapshot`) and `cleanup_request` (`Cleanup_list blobs`, with `blobs` a `blob_name set`; the type was added to `Boundary_Events.thy` for this event and is DC's in event). `Finalize_failed` is in the
type and is not taken in the happy path; it is possibly ambiguous (FN-G3), the root blob may have landed.

## Internal steps

Read the repository data of `g` (a blob read). Concurrently and in any order, write root `meta-S.dat`, each
index's metadata blob (deduplicated by identifier: if the existing data already maps the identifier to a blob,
nothing is written and `S` references the earlier snapshot's blob), and root `snap-S.dat`. Compute
`add_snapshot` (local, merged into the next effect). Run the root protocol (RP). After success the cleanup
tail runs (DC).

The component models both. For each index the choice is free between reusing a blob that some snapshot of the existing data already maps for that
index (nothing is written; `reuses_index_metadata`) and a fresh UUID (a blob is written; `new_metadata_blobs`), so a snapshot may reference an earlier snapshot's index
metadata blob and the sharing that DC-G6 must handle is in the model. The Java's identifier (`buildUniqueIdentifier`), the resharded-metadata path, the legacy blob
named after the snapshot and `maxSnapshotCount` are not modelled. `finalize_add_snapshot` returns the data unchanged for an id already in it (FN-G4); the case is
unreachable because the start guard needs the snapshot's root blobs absent. The monolith (`get_repository_data`) still always writes a fresh blob.

## Guarantees

- **FN-G1 (publication).** On `finalize_done(S, g'')` the data of generation `g''` contains `S`; it keeps
  every snapshot of the data of `g` with the same shards and references; and every blob it references is
  present: the root and index metadata blobs, `snap-S`, and the shard generation, shard `snap-` and data
  blobs the shard results give. `S` is then restorable and the generation is intact.
- **FN-G2 (write-before-reference), M7.3.** A failed write of a metadata blob (`snap-`, `meta-`, index metadata) may leave a partial blob under its name; the finalize is then abandoned (FN-G3) and the blob is an orphan, never referenced: only complete (present) blobs are referenced.
- **FN-G2 (write-before-reference).** No generation containing `S` is written before the blobs it references
  are present.
- **FN-G3 (failure leaves orphans only).** If it fails, what it wrote before the root protocol is
  unreferenced, nothing is cleaned up, and the failure does not imply the root blob was not written.
- **FN-G4 (idempotent data).** `add_snapshot` of a snapshot already in the data returns the data unchanged.
- **FN-G5 (cleanup list).** The cleanup tail's list is fixed at the commit step from the old and new data, and
  contains no blob referenced by the new data (DC-G1).

## Rely conditions

- **FN-R1 (shard results).** (a) Every blob a shard result names is present at `finalize_start` and stays so
  until the new root is committed. Discharged by: SH-G1 (present when reported), DC-G2 and SIP-G3 (not removed
  meanwhile); system: `obligation_finalize_shard_results_stay`. The start part is the guard `finalize_results_ok` (no system link proves it).
  (b) The results are the master's entry's `Shard_success` generations at finalization, not a value recorded earlier (D53: a ghost written once at the report is stale
  when an earlier snapshot's finalize rewrites the entry); system: `link_finalize_results`.
  (c) **The results are covered (a theorem since D73, README A12).** Each result names a generation `g`, and the children of the shard-level `snap-S` blob of the snapshot are among the children of the shard generation
  blob `index-g` (`finalize_results_covered`, a predicate; `finalize_start` has no guard for it). *Why it holds:* SH-G1 writes the generation blob and then the shard-level blob from one set of files, and the
  generation blob lists every file of every snapshot it holds, so for the generation the shard itself reported `snap-S` is covered. For a result rewritten by a later snapshot's finalize
  (`rewrite_generations` replaces a `Shard_success` generation by the finished snapshot's `g'`) it holds because `g'` was built on the history that includes `S`'s entry (SIP-G2 hand-over plus SH-G6, the history half of
  SH-G1, modelled since D71). The proof is `System_Shard_History.chain_covered`, from the shard chain `link_shard_chain` and K1. *It was expected to need replacing* when a fault milestone lets the two blobs
  differ (M9, a partial write); **M9-C: it did not.** A partial `snap-S` or `index-g'` belongs to a failed shard, which has no result (`failed_shard_not_claimed`), and a result exists only for a success, reported after both blobs were written, so `chain_covered` is unchanged. It is used by the finalize half of `obligation_removal_listed_blobs_unprotected` (`System_Listed_Steps`).
- **FN-R2 (publication).** The root protocol's contract holds. In the component this is two things. (a) A *guard on receiving `Published g`* (the event
  `Root_published`): `g` is above the expected generation and above `empty_repo_gen`, and the root blob of `g` holds exactly the data FN sent (RP-G4 and RP-G6,
  restated). (b) The rely conjuncts `rely_finalize_expected_stays` (the root `index-<expected>` and what its data reaches stay until the request is sent) and
  `rely_finalize_references_stay`. Discharged by: RP-G4, RP-G5, RP-G6 for (a), and RP-G5, RP-R4 and DC-G2 for (b).
- **FN-R3 (snapshot id not reused).** The id `S` is not recreated, finalized or deleted by another actor
  while this finalize runs, so `meta-S` and `snap-S` are written only by this finalize and the shard snapshots
  of `S`. A duplicate or retried create with the same id after `S` was created and deleted is the retry hazard
  of #167743. Discharged by: SIP-G9 for the current session. **Not discharged across sessions** when an
  ambiguous task ends one session and a retry runs in the next: open obligation. **M11-C:** the finalize of the same entry by the new master (and the zombie's) also writes `meta-S` and `snap-S`, with the same content; 'written only by this finalize' means 'with the entry's content' since M11.2.
- **FN-R4 (serial).** No other finalize, delete or cleanup runs on the repository while it publishes.
  Discharged by: SIP-G3, SIP-G4, SIP-G5.
- **FN-R5 (overwrite of the derived-name blobs).** A9 (restated in M12.2) and **A23**, for the derived-name blobs (a theorem for a store with an atomic replace, `Blob_Container_Store_Types.atomic_replace_guard`; the finalize rule is not parameterized by the store type, so A23 stays the guard of the rule). The Java writes `snap-S`, `meta-S` and index metadata with `failIfAlreadyExists=false` and `atomic=false`, and does so before it reads whether S is already in the data (`finalizeSnapshot` 1974-2100), so the re-run after a takeover overwrites blobs of a snapshot that may already be listed and restorable. On the file store the overwrite is delete then write (`FsBlobContainer.writeToPath` 289-308): a restore's read in the window fails cleanly (allowed, BC-G2), and a write that fails after the delete destroys the listed snapshot's blob for good. A23 assumes the Java does not do that (JAVA-17 candidate, Q9): `finalize_write_metadata_blob_failed` accepts, for a blob that exists, only the outcomes that leave it present with its content (`write_blob_overwriting_keeps_old`, `finalize_write_metadata_blob_failed_store`). Without A23 `finalizer_fault_step_store` is false, then `references_present` and RS-G2. **Model (M11-C):** restated: the finalizer's `snap-` and `meta-` blobs are a function of their name, so a re-run after a takeover rewrites the same content; the clause is that no write changes a blob's content (`metadata_overwritten`, `blobs_never_overwritten`).

## Protected blobs it adds (DC-G2)

The protected set is owned by DC (delete-and-cleanup.md). FN adds, while a finalize is in flight: every blob that the new
`repository_data` it is writing references (the metadata blobs it wrote, `snap-S`, and the shard generation, shard
`snap-` and data blobs of the shard results), from the moment the data is built until the new root is committed.

## Independence

Finalizes of different snapshots are serialised (SIP-G5). The cleanup tail of one finalize may overlap the
next operation, which is why DC-G1 and DC-G3 matter.

## Faults and zombies

A zombie finalizer (old master) writes the metadata blobs with names derived from `S` and may overwrite them
with a valid capture (A9, A22: the same content as the new master's; A23 for the failed overwrite). Its root protocol step fails (CS-G2), so no generation contains its data unless the
claim and write had already happened (RP). A finalize that reports failure may have written the root.

## Assumptions and Java issues this contract depends on (M5-C)

A3 (fresh UUIDs; FN-R3, `rely_finalize_fresh`), **JAVA-8** (the snapshot id is generated afresh when the create task runs; FN-R3, a Java change, `JAVA-ISSUES.md`), A9 (FN-R5, JAVA-5: any version of a snapshot's metadata is valid), **A22** (a dropped finalize's unissued writes are the same-content rewrites or fresh orphans), **A23** (a failed overwrite leaves the old blob; JAVA-17 candidate, Q9), **A21** (FN-G4 after a takeover: `finalize_guard_implied` needs it),
**JAVA-6** (the root generation is resolved before a write, so the finalize's expected generation is the safe generation: `link_expected_safe`, FN-R2), and the start guard `finalize_results_ok` (proved implied, D74; FN-R1 (c) is a theorem, D73).
Across a session boundary FN-R3 is carried by A3 and JAVA-8 only (M11-C); the takeover's re-run is not a stale create, it rewrites the entry's own names.

## Existing model

**The component** (`Finalizer_Contract`, `_Rely`, `_Steps`, `_Guarantees`; imports data-level theories only, not RP). Positions `Read_existing_data`,
`Write_snapshot_metadata`, `Await_publication`, `Emit_cleanup_list`. Events: `Finalize_start` in, `Root_write_sent` and `Root_published` to and from RP,
`Finalize_done` and `Cleanup_list` out. Rely `finalizer_rely`: `rely_finalize_shard_results_stay` (FN-R1), `rely_finalize_expected_stays` (FN-R2 b),
`rely_finalize_references_stay` (FN-G2's protected set, DC-G2), `rely_finalize_metadata_unwritten` (FN-R3, FN-R4), `rely_finalize_blobs_write_once` (FN-R5),
`rely_finalize_fresh` (FN-R3, A3). Proved in every reachable state (`finalizer_guarantee_holds`): FN-G1 `fn_g1_publication`, `fn_published_contains_snapshot`
(with `keeps_snapshots existing new_data`, where the existing data is the data of `g` only while FN-R2 keeps `g` intact); FN-G2 `fn_g2_write_before_reference`,
`finalizer_step_store`; FN-G4 `fn_g4_add_snapshot_idempotent` (it is the definition); FN-G5 `fn_g5_cleanup_list_unreferenced`, `fn_g5_cleanup_list_fixed`,
`fn_g5_emitted_list`. FN-G3 is proved for the component in `Finalizer_Faults` (layered, not in `system_step`): a failed metadata write or a `Publish_failed` ends the finalize, leaving orphans. The shard results are a parameter of the start event (`Finalize_start`, taken from the master's entry, D54); the component has no results field. Its events to RP
(`Root_write_sent`, `Root_published`) are RP's `Root_requested` and `Root_answered` in the system, and the commit is the joint step `root_publish_finalize` (Root, Finalize, SIP; M5.4, D68). Where the
system proves each conjunct of `finalizer_rely`: `System_Discharge.obligation_finalize_*`.

**The monolith** (still the evidence for the system-level theorems): 
`Blob_Store_Repository.thy` (the `finalize_snapshot` record),
`Blob_Store_Repository_Finalize.thy` (`get_repository_data`, `write_metadata_blob`, `set_safe_generation`'s cleanup
list, `delete_old_metadata_blob`), `Blob_Store_Repository_Write_Index_Gen.thy` (`start_write_index_gen`),
`Snapshots_Service.thy` (`start_finalize_snapshot`), `Repository_Data.thy` (`add_snapshot`, `keeps_snapshots`,
`reachable_blobs`), `Repository_Data_Cleanup.thy` (`cleanup_old_metadata_blobs`), the clauses `operation_integrity`,
`finalize_extends_repository`, `written_data_keeps_finalized`, `cleanup_blobs_removable` and
`cleanup_blobs_superseded`, and the theorems `created_snapshot_restorable` and `no_lost_updates`. FN-G1, FN-G2 and
FN-G5 are proved, and FN-G3 (M7) and FN-G4 (M4) are proved in the component (status.md). The cleanup tail is a separate record `cleanup_in_flight` that
outlives the finalize and overlaps the next snapshot, with one blob deleted per step.

## Open questions

- FN-R3 across sessions (above): who rules out a stale create retry? This is the #167743 shape. Still no discharger in the Java (JAVA-8); the model assumes A3. M11 made the guard 'meta-S and snap-S are absent' into `metadata_clear` (absent or holding the content).
- The finalize of a snapshot already in the data it reads (FN-G4 after a takeover) is followed by the system when the data lists the entry's shard generations (`results_listed`, D136); the guard always holds in a reachable state (`System_Data_Agreement.finalize_guard_implied`), so it excludes no execution (OPEN-4 closed).
- `maxSnapshotCount` and the missing-snapshot-details reads are not modelled.
- Answered by M4.3: index metadata deduplication is modelled (above); a delete must not remove an index metadata blob that a remaining snapshot
  shares (DC-G6), which M5 must now handle. `add_snapshot` of an id already present is idempotent; since M12.1 it is reachable at the system layer (a takeover re-run that reads data already listing the snapshot: `finalize_add_snapshot`, `link_finalize_data`).
- The Java's `buildUniqueIdentifier` is not modelled: the free choice (reuse or fresh) over-approximates it. Whether the reuse is only of a blob some
  snapshot of the existing data maps for that index is the property the delete relies on (DC-G6).
- The finalize context's obsolete shard generations (from clones and replaced statuses) are empty in the model, so the
  cleanup list is the only list the model has (M10, cleanup). A clone is finalized by the same rule as a snapshot, with no new finalizer case (confirmed at M10-C; M10.1,
  D125): the Java reads the source's metadata blobs, which the model does not read, because the finalizer's choice of the
  metadata blob is already free.
- The cleanup list is computed at the commit step from the data FN read at the start (the Java's local `existingRepositoryData`, which is
  the same immutable value; the Java computes it after `onResponse`, in local computation). Sound only while FN-R4 holds, so a concurrent finalize or a stale master needs this
  revisited (M7).

## Faults (M7.1)

The metadata blob write may fail (`finalize_write_metadata_blob_failed`) and the root's answer may be `Publish_failed` (`finalize_receive_publish_failed`); the position then ends and the finalizer reports `Finalize_failure_reported` (FN-G3, `fn_g3_failed_finalize_ends`). Blobs written so far stay as orphans (leaked, D81). In the system the failed publish is the joint `root_fail_answer_finalize`: the new data goes into the ghost `system_unresolved` while `generation < pending` (the root blob may have landed, so the next write's resolution may adopt it, A9 and JAVA-6), and the master's `finalize_snapshot_failed` hands the failed snapshot's shard generations to the queued entries (`removeFailedSnapshotFromClusterState`).
