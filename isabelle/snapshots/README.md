# Snapshots in Isabelle/HOL: plan

This directory holds an Isabelle/HOL model of the Elasticsearch snapshot
state machine, with machine-checked proofs of its key safety properties. All planned milestones
(M1 to M18, M15 skipped) are done. This file is the plan as built: goals, definitions, headline
theorems, assumptions and milestones. **Start with [SUMMARY.md](SUMMARY.md)**, the reader's guide.
`steps/README.md` has the status of every step and `TRACEABILITY.md` maps each rule to the Java.

The detail is in these companion documents:

- [DESIGN.md](DESIGN.md): how the model is built (composition, step
  granularity, the failure model, each protocol) and the later milestones in
  detail.
- [CONVENTIONS.md](CONVENTIONS.md): naming, theory layout, how we check
  fidelity to the code, and what to do when the Java blocks a proof.
- [JAVA_ISSUES.md](JAVA_ISSUES.md): suspected and confirmed Java bugs the
  proofs depend on (summary table at its top).
- [doc/questions-for-maintainer.md](doc/questions-for-maintainer.md) (Q1 to Q10), [doc/open-decisions.md](doc/open-decisions.md)
  (what the reviewer may still decide) and [doc/decisions.md](doc/decisions.md) (D1 to D149, with an index).

The Java under study is in `server/src/main/java/org/elasticsearch/`:

| Area | Classes |
| --- | --- |
| Repository layout and root-blob protocol | `repositories/blobstore/BlobStoreRepository.java` and its `package-info.java`, which is the best prose spec |
| Repository contents | `repositories/RepositoryData`, `ShardGenerations`, `ShardGeneration`, `IndexMetaDataGenerations`, `IndexId` |
| Snapshot lifecycle and concurrency rules | `snapshots/SnapshotsService`, `SnapshotShardsService`, `InFlightShardSnapshotStates`, and `snapshots/package-info.java` |
| Cluster-state fields | `cluster/SnapshotsInProgress`, `SnapshotDeletionsInProgress`, `RepositoryCleanupInProgress`, `cluster/metadata/RepositoryMetadata` |
| Restore | `snapshots/RestoreService`, `FileRestoreContext` |

Elasticsearch commit compared against: `305a80f1d289cbe341f93bd2719ffbc873b6b5ce` (2026-11-27, branch
`reviews/2026/11/27/lkts/fix_166034`, a merge of `main` into a feature branch). The branch makes no change under
`server/src/main/java/org/elasticsearch/{snapshots,repositories,cluster}` relative to its merge base with `main`
(`0fe71f7576f302c7f66259efcbbf91cc71c7f7f0`), so for the snapshot code the pin is plain `main`. Read the Java
with `git -C /Users/davidturner/src/elasticsearch-main show 305a80f1d28:<path>`.

## 1. Goals

Prove, for all executions of the model under the stated assumptions:

1. **Repository integrity.** The repository is never corrupted (defined in
   section 3).
2. **Snapshot restorability.** Every snapshot that was successfully created is
   restorable from the moment its creation is acknowledged until a delete of
   that snapshot is started. No other operation can break it.
3. **Delete and cleanup safety.** Delete, clone and cleanup remove only data
   that nothing live references. This holds even when a snapshot is writing at
   the same time, and even after a master failover (the old master's late
   writes and the new master's resumption of its operations).
4. **Write-once root blobs.** No `index-<generation>` blob is ever overwritten,
   so a stale master cannot clobber a newer one.

Non-goals:

- Liveness (every snapshot eventually finishes). This is a possible later phase.
- Lucene-level correctness of what a shard snapshot contains.
- Authorization, throttling, metrics, and the read path of searchable snapshots
  (only their "snapshot in use" protection is modelled, see DESIGN.md section
  12).
- Legacy numeric shard generations and the pre-`index-<generation>` repository
  formats. Mixed-version operation of *supported* formats is in scope (DESIGN.md
  section 14).
- Space reclamation. Orphan blobs left by failed shards or ambiguous writes
  are only required not to hurt safety. We do not prove they are eventually
  cleaned up.
- Whether a restore *succeeds*, as opposed to being readable (section 3).
- Cluster coordination. Cluster-state updates are assumed to behave sensibly
  (DESIGN.md section 5). There is no existing snapshot model in this repository to
  build on, and this one does not depend on the coordination models either.

## 2. Modelling approach

A labelled transition system, proved with inductive invariants, in the style of
`isabelle/cluster-coordination`:

- A `datatype` or `record` for the global state.
- An `inductive` step relation, one rule per atomic action.
- An `inductive reachable` predicate, or equivalently executions as sequences.
- Safety proved by showing an invariant holds initially and is preserved by
  every rule, then deriving the headline theorems from it.

A failed proof attempt is the usual sign that an invariant is wrong. Nitpick and
Quickcheck are available when a proof is stuck and the goal looks false, but they
are not a required step: on this model they mostly answer "outside the supported
fragment" (the large state record) or find nothing.

HOL-Library (finite maps and sets) is enough. No AFP dependency is planned.
How the components compose into one transition system is in DESIGN.md section 3.

## 3. What "corrupted" and "restorable" mean

These must be written down as Isabelle definitions first. Everything else
depends on them. The package documentation gives the structure.

**Repository layout.** A blob store is a map from path to immutable content.
A clone (M10.1) writes the same kinds of blobs as a snapshot: its shard-level `snap-<target uuid>.dat` and a new shard generation blob list the source's data blobs, and no data blob is written.
The paths are:

- Root: `index-<generation>`, `index.latest` (excluded from the model, A10), `snap-<snapshot uuid>.dat`,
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
- The root `snap-` and `meta-` blobs hang off the snapshot id. The per-index
  `meta-` blobs do not: they are shared by the snapshots whose index metadata is
  identical, found through `index_meta_data_generations`.

`reachable_blobs repository_data` is the closure of this graph.

**Definitions to formalise:**

- `intact blob_store generation` holds when `index-<generation>` exists,
  parses, and `reachable_blobs` of its contents are all present in
  `blob_store`.
- `restorable blob_store generation snapshot_id` holds when `snapshot_id` is in
  the `repository_data` of `index-<generation>`, and for each of its indices
  and shards that completed successfully, the shard-level `snap-` blob and every
  non-virtual data blob it names are present. The shard generation blob is part
  of `intact` but is not read by restore, so `restorable` does not require it.
  Virtual `v__` data blobs are never stored and are excluded. The metadata blobs
  for the snapshot, including its index metadata blobs, are present too. A `PARTIAL` snapshot is restorable for its
  successful shards only. Failed shards are recorded as failed
  (`snapshot_shard_failure`) and are never claimed restorable.
- **Corrupted** means that some `intact` obligation fails for a generation a
  reader could use. The generations are the safe generation (the `generation`
  field of `repository_metadata`), and any written but not yet committed pending
  one, which another cluster may read. Operationally this is the state in which
  `ensure_safe_generation_exists` and `mark_repo_corrupted` fire
  (`ensureSafeGenerationExists` and `markRepoCorrupted` in
  `BlobStoreRepository`, which set `RepositoryData.CORRUPTED_REPO_GEN`). We will
  prove those code paths are unreachable when the environment assumptions hold.
  They are a fault detector, not a normal outcome.
- **Content identity.** Blob names generated at write time are fresh UUIDs, so
  we model the content of such a blob as a function of its name. We prove "write
  once": no live blob is ever rewritten with different content. This is what
  lets "the blob exists" stand for "the restored bytes are the snapshotted
  bytes". Names derived from a `snapshot_id` are fresh too under the JAVA-8 fix
  (A3), but are written with overwrite allowed, so for those blobs write-once is
  not assumed. They can be overwritten, atomically (A9), by
  another valid capture for the same snapshot (JAVA-5): the model keeps their
  content abstract and requires only that they are present.
- **Scope of "restorable".** It is a statement about the repository's blobs:
  everything a restore must read is present and was written by the snapshot.
  It does not say that a restore *succeeds*. Version compatibility,
  snapshots marked incompatible, metadata transformation on restore
  (`IndexMetadataRestoreTransformer`) and allocation of the restored shards
  are outside it. Every statement of the theorem in the README must repeat
  this caveat.

## 4. Headline theorems

The statements below are the sketches written at M1; they keep their shape (DESIGN.md section 1,
rule 3). The theorems as built, with their exact names, are in the table 'The headline theorems as built'
at the end of this section.

`finalized` and `delete_started` are ghost predicates over the execution
history. `finalized` records that the creating master saw `finalize_snapshot`
complete. `readable_generations` is the safe generation, which is all the
elected master reads. The written but uncommitted pending generation is added
when readers other than the master are modelled (the remote reader, built in M8.1:
the highest root of a listing, `System_Remote_Reader`).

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

The two theorems above are stated for executions that include every failure
rule of DESIGN.md section 8 (shard failure, node failure, disconnect,
reassignment) and the blob store faults of DESIGN.md section 4, once those
rules exist. A third covers failed shards, and every other snapshot's
`restorable` status is unaffected by the failure:

```
theorem failed_shard_not_claimed:
  reachable state ⟹ shard_state state snapshot_id index_id shard_id ∈ {FAILED, ABORTED, MISSING} ⟹
    ¬ shard_restorable (blob_store state) (latest_generation state) snapshot_id index_id shard_id
```

A fourth covers an ambiguous delete. After a delete of a snapshot has started,
including one whose outcome the master never learned, the snapshot is either
still fully `restorable` or absent from the root `repository_data`, and no
*other* snapshot is affected:

```
theorem delete_is_all_or_nothing:
  reachable state ⟹ delete_started state snapshot_id ⟹
    (∀generation ∈ readable_generations state.
       snapshot_id ∈ snapshots_in generation ⟶
         restorable (blob_store state) generation snapshot_id)
```

Further headline properties:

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

A restore of the owning cluster never fails for a missing object once its marker (`RestoreInProgress`) is set, and no shard is created for a restore whose
data is not the safe data when the marker task runs (JAVA-9, A26; `System_Restore_Safety`, lifted in `Repositories_Headline`):

```
theorem restore_started_no_missing_object:
  reachable sys ⟹ restore_runs sys key = Some run ⟹ blob ∈ restore_run_next_reads run ⟹ blob is in the store

theorem restore_shards_only_after_task_check:
  system_step participants sys sys' ⟹ restore_runs sys' key = Some run ⟹ restore_runs sys key = None ⟹
    the data of run is the data at the safe generation, pending = generation, and the snapshot is in it
```

The residual is a read of a blob that is being overwritten (the file store's window on `snap-S`/`meta-S`, A23, JAVA-17), which fails the read and is not a
missing object; and a restore whose master read stale data stays a read record (no marker, no shard) and fails or waits.

A remote cluster that has registered the repository read-only can restore any
snapshot it has observed, as long as no delete of that snapshot has started:

```
theorem remote_observed_snapshot_restorable:
  remote.reachable world ⟹
    reader_data (world_reader world) = Some (generation, data) ⟹
    snapshot_id ∈ snapshots data ⟹ snapshot_id ∉ world_deleted world ⟹
      restorable_data (blob_store world) data snapshot_id
```

(`System_Remote_Reader`. The statement is restated as built: the reader is a world beside the system, `world_history` holds the highest root blob of every state so far (the listing of A10, possibly stale), `world_deleted` every snapshot for which a delete has ever started, and the restorability is of the data the reader read, since the root `index-generation` may have been removed since. `restorable_data` is the blob part of `restorable`. A18 guards the reader's read.)

Every statement of the restorability theorems carries the scope caveat in
section 3. The properties behind these, the supporting invariants, and the
argument for the remote reader are in DESIGN.md section 15 and DESIGN.md section 16.

**The headline theorems depend on Java changes.** They are claims about the
system with these fixes in place, so they are part of every statement of the results
(CONVENTIONS.md section 4):

- JAVA-6 (upstream issue #165731): resolve the root generation before any write
  when `pending > generation`. Needed from M7. M7.1 builds it as a model rule (an obligation exercised: the
  adoption is a system step) and proves the headline theorems with it; A13 (JAVA-13) and A14 (JAVA-14) are the
  two assumptions it needed beyond it.
- JAVA-8 (maintainer's review of #167743): generate the snapshot UUID afresh each
  time the create task executes, as before #110216, so a retried create gets a new
  id. Needed from M7, where a create can be retried across a session boundary.

The reasoning for JAVA-3 and the assumption for JAVA-5 (A9) are not Java
changes. See JAVA_ISSUES.md.

**The theorems as proved (M6.6).** They are in `System_Headline.thy`, over `system_reachable`, each proved by citing the use-case theory that states it (`System_Create_Safety`, `System_Snapshot_Safety`, `System_Delete_Safety`, `System_Concurrent_Safety`, `System_Scheduling_Safety`, `System_Restore_Safety`, `System_Generation_Safety`), which in turn are proved from `system_guarantee_and_live_set`. The sketches above differ in these ways.

- `readable_generations` is the safe generation alone (`safe_generation (system_sip sys)`, equal to the register's generation, `link_register_safe`). The remote reader (M8.1) reads the highest root of a listing, which is at or above the safe generation (`System_Remote_Reader`).
- `finalized` is "in the data at the safe generation" and `delete_started` is "a deletion entry in state `Delete_started` names the snapshot". Both are defined from the state, with no history ghost (D75).
- `created_snapshot_restorable` needs no `delete_started` premise: the data at the safe generation is intact whatever a delete has done. `delete_is_all_or_nothing` is stated for the safe generation (D77).
- `no_lost_updates` is about a root generation blob written in a step (it contains every snapshot finalized then and not under delete, except the stale root that a late landing creates at a generation not above the safe one, A17); `finalized_stays` gives the rest.
- `generation_monotonic` has no `reset_step`: no rule lowers the safe generation, and `generations_ordered` shows `mark_repo_corrupted` never fires.
- `repository_never_corrupted` and `scheduling_exclusion` are as sketched. `failed_shard_not_claimed` is M9; `remote_observed_snapshot_restorable` is built in `System_Remote_Reader`, which imports `System_Headline`.

| Sketch | System-layer theorem |
| --- | --- |
| `repository_never_corrupted` | `System_Headline.repository_never_corrupted` (from `System_Create_Safety`) |
| `created_snapshot_restorable` | `System_Headline.created_snapshot_restorable` (`System_Snapshot_Safety`) |
| `index_blobs_write_once` | `System_Headline.index_blobs_write_once` |
| `delete_is_all_or_nothing` | `System_Headline.delete_is_all_or_nothing` (`System_Delete_Safety`) |
| `no_lost_updates` | `System_Headline.no_lost_updates` (`System_Snapshot_Safety`) |
| `generation_monotonic` | `System_Headline.generation_monotonic`; over a run `safe_generation_never_decreases` |
| `scheduling_exclusion` | `System_Headline.scheduling_exclusion` (`System_Scheduling_Safety`) |

### What the theorems assume

The prose is at the top of `System_Headline.thy`; `doc/invariants.md` section 9 maps each assumption to the invariants that use it, section 8 the guards. In short: the theorems are about the executions of the model: the master, the data nodes' shard snapshotters (which also run a clone's shards, M10.1), the finalizer, the delete, the removal tails, the restores and the root protocol, with the store outcomes of M7 (a write fails with or without effect, a create may leave a partial blob, a bulk delete may fail part way, a root write reported failed may land later) and the zombie master of `System_Zombies` (every theorem is restated there for a deposed master that goes on writing). They cover the failure of a shard snapshot (`Shard_failed`, D110 to D113: the snapshot finalizes as a partial snapshot, restorable for the shards that succeeded; `failed_shard_not_claimed`) the departure of a data node (`abandon_shard_snapshot`, with its late writes assumed away by A19), a shard that is missing, and the abort of an in-progress snapshot by a delete, and the takeover of an older session's entries at any point, with the old master's finalize, delete and root write possibly in flight (`master_takeover`; A21 excludes the one interleaving of JAVA-16; the old master's clones and the data nodes' shard snapshots are kept, A22 for the late writes of what is dropped), and the full-cluster restart at any point where no data node's shard snapshot is still running (`full_cluster_restart`: entries, deletions, cleanup, restores and statuses are lost, the register and the store stay; `restart_reachable`, `restart_repository_never_corrupted`); the remote reader is in `System_Remote_Reader` (the theorem `remote_observed_snapshot_restorable`); the repository object's local view of the repository data is in `System_Repository_View`, beside the system and imported by no headline theory: for every reachable world the system is reachable (`view_world_ok_reachable`), so each theorem of this section holds of its system, and what the view adds is that its read at the register's generation is the safe data, hence A11 under A25 (`view_create_indices_ok`, `view_finalize_guard_implied`, `view_restore_start_safe`); a world of many repositories, in one or several projects, is the independent product of these (`Repositories_Service`, `Repositories_Headline`: `repositories_isolation`, `repositories_guarantee_holds` and a `repositories_*` version of every headline theorem, of the zombie theorems and of the remote reader's). They assume A1 to A15, A17 to A19 and A21 to A26 of section 5 (A18 only for the remote reader; A16 and A20 are not in the table) as encoded: A3, A11 as the freshness of names and the guards `create_indices_ok` and `create_name_ok` (which also refuses the names of unresolved data, A14); A9 as atomic overwrites and reads, with the root generation blob written atomically (A15); A10 as listing-based root discovery, the safe generation being the only readable one; A13 and A26 (`restore_task_checks`, the marker task's check: the data the master read is the data at the safe generation, `pending = generation`, and the snapshot is in it); A23 (a failed overwrite of an existing metadata blob leaves it present, the guard of `finalize_write_metadata_blob_failed`); A24 (one repository format); A25 (the create's task checks the data's generation, `create_task_checks`, in the view world); A21 (`takeover_allowed`: a takeover does not happen while a finalize is in flight and an earlier entry has a success where the finalized snapshot has one; JAVA-16); A17 (only the root blob lands late). A12 is a theorem since D73. They depend on the Java changes JAVA-6 (the resolution of the root generation, its adoption being a system step with the ghost `system_unresolved`; the next waiting write fails once, Q1), JAVA-8 (a retried create is a second create with a fresh id), JAVA-9 (`restore_task_checks`), JAVA-17 (A23), JAVA-18 (A24), JAVA-16 (A21), JAVA-10 and JAVA-12, on the candidates JAVA-13 and JAVA-14 as assumed (A13, A14), and on JAVA-11 as a takeover proof obligation. The modelling guards that restrict executions are the delete's `targets ⊆ snapshots old`, `restore_task_checks`, `create_indices_ok` and `create_name_ok` (D65, D72, D74), and the restart's guard that every shard record has ended (a restart with a record running is a node's `abandon_shard_snapshot` for each record, then the restart, so no execution is lost). `no_lost_updates` has one exception, the late landing of a reported-failed root write at a generation not above the safe one (the stale root that no resolution adopts).

**The headline theorems as built.** Theories: `System_Headline` (system layer), `System_Restore_Safety`, `System_Remote_Reader`, `System_Zombies`
(the deposed master and the restart), `System_Repository_View` (the view world), `Repositories_Headline` (the product of repositories). All
rest on `System_Unconditional.system_guarantee_holds_unconditional`, with no locale hypothesis and no oracle (checked at the end, `steps/F-report.md`).

| Property | System layer | Lifted or restated |
| --- | --- | --- |
| Never corrupted | `System_Headline.repository_never_corrupted`, `written_before_referenced`, `complete_blobs_stay` | `Repositories_Headline.repositories_never_corrupted`, `repositories_joint_never_corrupted`, `repositories_zombie_never_corrupted` |
| Created snapshot restorable | `created_snapshot_restorable` | `repositories_created_snapshot_restorable`, `repositories_zombie_created_snapshot_restorable` |
| Write-once roots | `index_blobs_write_once` | `repositories_index_blobs_write_once`, `repositories_zombie_index_blobs_write_once`, `repositories_zombie_blobs_immutable` |
| Delete all or nothing | `delete_is_all_or_nothing` | `repositories_delete_is_all_or_nothing`, `repositories_zombie_delete_is_all_or_nothing` |
| No lost updates, monotonic generation | `no_lost_updates`, `generation_monotonic` | `repositories_no_lost_updates`, `repositories_generation_monotonic` and the `repositories_zombie_` versions |
| Scheduling exclusion | `scheduling_exclusion` | `repositories_scheduling_exclusion`, `repositories_zombie_scheduling_exclusion` |
| Cleanup removes only unreferenced, unprotected blobs | `repository_cleanup_list_unreferenced`, `repository_cleanup_containers_unprotected`, `repository_cleanup_keeps_restorable_blobs`, `repository_cleanup_list_keeps_restore_snapshot_blobs` | the `repositories_cleanup_*` versions, `repositories_zombie_removal_removes_only_unprotected` |
| Restore never fails for a missing object | `System_Restore_Safety.restore_started_no_missing_object`, `restore_shards_only_after_task_check`, `restore_task_check_restorable`, `restoring_snapshot_stays` | `repositories_restore_started_no_missing_object`, `repositories_restore_shards_only_after_task_check`, `repositories_restore_task_check_restorable` |
| Remote reader | `System_Remote_Reader.remote_observed_snapshot_restorable`, `remote_restore_fails_only_after_delete_or_rewrite`, `highest_root_intact` | `repositories_remote_observed_snapshot_restorable`, `repositories_remote_restore_fails_only_after_delete_or_rewrite`, `repositories_remote_highest_root_intact` |
| Full-cluster restart | `System_Zombies.restart_*` | `repositories_restart_reachable` |
| View (create, finalize, restore start) | `System_Repository_View.view_create_indices_ok`, `view_finalize_guard_implied`, `view_restore_start_safe` | none (a world beside the system, D148) |
| Isolation of repositories | | `repositories_isolation`, `repositories_guarantee_holds` |

## 5. Assumptions (the explicit list)

Each one is a hypothesis of the theorems: in the system layer it is encoded as a guard of a rule or as part of the model's own definitions (`doc/invariants.md`, section 9), so the theorems are only as strong as
this list. Keep it short, and add to it only when a proof demands it.

| Label | Assumption | Why it is reasonable |
| --- | --- | --- |
| A1 | Nobody outside Elasticsearch modifies, deletes or corrupts blobs in the repository, and a successful `write_blob` stays durable. | A repository altered externally is outside any guarantee. The code detects some cases and refuses to continue. |
| A2 | Cluster-state updates are linearizable compare-and-set. An update made by a master that has been superseded fails, and every node's view is some past state of that single sequence. The *response* to a submitter may be ambiguous: it may be told the update failed with `NotMasterException` or `FailedToCommitClusterStateException` although it later takes effect. It is never told it succeeded when it did not. Such a failure always accompanies a master change: it triggers a new election, observable on every node as `ClusterChangedEvent#masterChanged`, and on the winner as `ClusterChangedEvent#localNodeIsNewMaster`. The submitting master's session therefore ends, and any retry runs in a later session (possibly on the same node after re-election, with a new term). | Cluster coordination internals are out of scope. This is the guarantee it is designed to give, plus the ambiguous response the Java already has to handle. |
| A3 | UUIDs *generated* for blobs and shard generations never collide, and a snapshot UUID is generated afresh each time the create task executes, so a `snapshot_id` is never reused. The latter makes the names derived from a `snapshot_id` (root `snap-<snapshot uuid>.dat`, `meta-<snapshot uuid>.dat`, shard-level `snap-<snapshot uuid>.dat`) collision-free. It is **a Java change** (JAVA-8, the behaviour before #110216): at the pinned commit the UUID comes from the request, so a retry reuses it. An **index id** is a fresh random UUID when an index first enters the repository data or the in-flight state (`RepositoryData.resolveNewIndices`, `RepositoryData.java:584-598`, and the clone refresh at `SnapshotsService.java:1324`); it is reused only while the index name is still in the data or in flight, so an index container that a delete drops is never written into again (D13, M5.2). | Probabilistic, standard, for generated names. The snapshot UUID part is the maintainer's fix for the stale create retry (JAVA-8): a client's retried create is a second create with a fresh id (M7.5, D106). |
| A4 | A single repository is written by one cluster. | Documented requirement. Other clusters mount it read-only. |
| A5 | Snapshot and index names resolve to ids through the repository data, with no name-based aliasing. A project scope adds that the same repository name in two projects is two repositories (`project_repo`). | Keeps the model keyed by `snapshot_id` and `index_id`. |
| A6 | A data node either uploads bytes faithfully from the Lucene commit or fails the shard snapshot. Local corruption is detected, not uploaded as success. | Checksum verification on upload. The correctness of the commit itself is out of scope. See DESIGN.md section 8. |
| A7 | Hypothesis on the physical layout, no longer an assumption of the model: the container paths of two distinct repository keys (project, name) are disjoint (`container_paths_disjoint`, `Repositories_Service`); then each repository owns its container, and a step of one repository leaves every other unchanged (`repositories_isolation`). | Needed for the independence of repositories. Violating it (two keys on one path, or nested paths) is a form of A4; the overlapping-namespace model (M15) was skipped (D145). |
| A8 | Cluster state may be lost (full restart, repository re-registered). When it is, the generation is recovered from the blob container, which must then give a consistent view of `index-<generation>` blobs. See DESIGN.md section 11. | Needed only for that recovery path. Everywhere else the store's list may be stale. **Released for the model in M12.2:** the resolution of the root generation (JAVA-6, `root_resolve_list`) lists with a listing that may miss blobs (`list_blobs_by_prefix`: any subset of the present names) and every theorem and the headline are unchanged: the chosen generation is checked to lie in `[safe, pending]`, and `pending <= safe + 1` leaves two candidates, with the copy-forward create-if-absent write restarting the resolution when it meets a root (`rp_g7_latest_is_greatest` follows from `roots_not_above_pending`, not from the listing). A8 now concerns only the unmodelled recovery of an unknown generation (MT-G5) and the Java's own first load after a restart (`doGetRepositoryData` lists the root, JAVA-7); the model's restart (M16.1) keeps the register and resolves by RP-G7, so it does not use A8. |
| A9 | An overwriting write (`failIfAlreadyExists=false`) of a metadata blob is atomic, and **reads are atomic**: every read returns the content of one version of the blob, never a mixture, including a read that the Java resumes after a partial failure. A stale writer's overwrite may land, and replaces the blob with another valid capture of the same snapshot's metadata. | Maintainer's decision (JAVA-5). The metadata is captured after the snapshot is ready to finalize, so any version is valid. Two restores may see different metadata, which is accepted. The first decision modelled only atomic reads; a read that fails (a torn or short blob, the `BlobVersionMismatchException` case) is modelled, released below. **Partly released in M7.1 and M7.2:** a bulk delete may now fail part way (any subset of the named blobs removed, M7.2); a write may now fail, with or without effect (an ambiguous outcome), and a failed create-if-absent root write is resolved by JAVA-6; atomicity of a successful or an ambiguous overwrite and of reads is still assumed. **Partly released in M7.4:** a root write reported failed may land later (A17).  **Partly released in M7.3:** a write that creates a blob may fail and leave a partial blob under its final name (JAVA-4; the file-system container; the model covers every store type as the weakest case), and referenced blobs are complete by the ordering. **Released in M12.2 (store weakening, part 1):** a read may fail (`Read_failed`, `read_blob_failed`: the window of the file store's delete-then-write overwrite, `BlobVersionMismatchException`, a short blob rejected by the checksum) and then ends a restore (`restore_read_fails`, a case of `restore_finish`; nothing is written); the overwrite of an existing blob has the destructive failures of the file store (`write_blob_overwriting`: the old blob removed or left short), which A23 excludes for the finalize's rewrite. The store stays a map of whole contents at every step: a successful read returns one content, so that the rows RS-R4, SH-R4, RR-R5 hold with the failed read as the other outcome. |
| A10 | A remote (read-only) repository finds a valid root by listing the repository root and taking the highest `index-<generation>` it sees. The listing may be stale, and the generation may be written but not committed. **Restated in M12.2:** the weakest listing the Java needs is the root blobs of the store at some instant during the call (`world_history`: the highest root of every state so far); a listing that misses long-written roots, so as to show a stale root that a late landing re-created below the safe generation, is not needed and would break A18's hazard again (the stores list strongly, and a file-store directory iteration misses only entries created or removed during the iteration). Reading it either fails cleanly or returns intact data. **`index.latest` is excluded from the model (never modelled).** | A stuck master can overwrite `index.latest` with an older number, so it is not a sound way to find the root. The Java reads it only for read-only registrations that cannot list (a URL repository), which are out of scope. |
| A11 | **Index ids and drops (JAVA-10, assumed fixed, delete-side).** When the delete commits its new data (the `RepositoryData` write, a cluster-state task), it re-checks the cluster state and **preserves** every index id mentioned in `SnapshotsInProgress` at that moment: such an index is removed from the set of containers to drop (its objects leak, accepted). A create resolves an index name against the safe `RepositoryData` **current when its cluster-state task runs** (well defined, because the task is a cluster-state update): an existing id if the name is there, otherwise a fresh id (A3 for index ids). The Java does not guarantee that today: JAVA-12 (no check that the `RepositoryData` matches the `RepositoryMetadata`). **M17.1:** the create's resolution against the repository object's view is a theorem under A25 (`System_Repository_View.view_create_indices_ok`); the guard `create_indices_ok` stays in the rule and is implied for a create whose task ran with the data's generation checked. | Java change chosen by the maintainer (JAVA-10): the fix is in the delete's commit, not at create time (the maintainer sees problems with a create-time check). Together with A3 for snapshot ids (`system_created`) it makes a dropped container and a removal list dead: nothing in `SnapshotsInProgress` names a dropped container at the commit, and a later create resolves against data without it and mints a fresh id. Encoded (D38, D39): the delete's event carries `preserved = entry_indices` and the create's guard is `create_indices_ok`; the earlier create-side guard of M5.8 is gone. |
| A12 | **The shard-level snapshot blob of a finished shard is covered by its shard generation blob.** For a shard result `Shard_generation g`, the data blobs the shard-level `snap-<snapshot>.dat` lists are among those the shard generation blob `index-g` lists. Not a Java change: the shard snapshot writes the generation blob from the full file set and then the shard-level blob from the same files. | **No longer an assumption in the model with no failure: it is a theorem** (`System_Shard_History.chain_covered`, from the shard chain `link_shard_chain` and the held-generation clause K1, D73), so the guard is gone. No replacement clause was needed for the partial writes of the fault model: a shard result exists only for a success, after both blobs were written (M9-C). |
| A13 | **A restore's marker task runs only when no root blob lies above the safe generation (JAVA-13, assumed).** The task's check `restore_task_checks` (A26) includes `pending = generation`: the root generation is resolved first. | Found by the model in M7.1: an ambiguously failed delete leaves its root above the safe generation; a restore of a target snapshot can start on the old data, and the next write's JAVA-6 resolution adopts the delete's data; a later delete then drops an index under the running restore. A candidate Java change (JAVA-13), question Q4. |
| A14 | **No create of a name that an unresolved root may adopt (JAVA-14, assumed).** `create_name_ok` also refuses the name of a snapshot in `system_unresolved`: the data of a root blob above the safe generation. | Found by the model in M7.1: the name check is made when a create starts and not at finalize, and `RepositoryData.addSnapshot` dedups by snapshot UUID only; after an ambiguous finalize and the JAVA-6 resolution, a second create of the same name can finalize and leave two snapshots with one name in the data. A Java issue confirmed by the maintainer (JAVA-14, raised on #168223), question Q5; the fix raised there is this create-side guard, with a finalize-time failure as the fallback. |
| A15 | **The root generation blob and the numeric shard generation are written atomically (assumed).** `Root_Protocol` writes `index-<generation>` with `write_blob_atomic`: no partial `index-N` exists after a failed write. | `BlobStoreRepository.writeIndexGen` calls `writeAtomic` (`writeMetadataBlob` with `atomic` true): the file-system container writes a temporary file and links it, the cloud containers make the object visible when the upload completes. With a non-atomic root write a truncated `index-N` would make `getRepositoryData` throw a `RepositoryException` (a parse failure is not `NoSuchFileException`, so `markRepoCorrupted` is not called) and every later write would fail the same way. Not modelled; no Java issue. `Blob_Container_Store_Types.write_root_blob` states the two store types: `Atomic_root` is `write_blob_atomic` (`write_root_blob_atomic`), and `Direct_root` admits a partial root (`direct_root_may_leave_partial`); no system theorem uses `Direct_root`. |
| A16 | (Dropped at M11.) The first form of the takeover guard (`takeover_free`) became `takeover_at_rest` (D127) and then the guard of A21. | Kept only so that the numbers are in order. |
| A17 | **A write that its issuer reported failed may land later; only the late root generation blob is modelled.** The root protocol keeps the ghost `root_inflight` (generation, data) of the root writes reported failed (`root_write_index_blob_failed`, a failed copy of the resolution) and a step `root_late_landing` creates the blob if it is absent (create-if-absent, `land_blob`). A late data, metadata, shard-generation or snapshot blob is NOT modelled: each has a fresh uuid name (A3) that no live position will write again and no component reads unreferenced, so a late landing only leaks (the orphans of D81). | The store may execute a request that the client gave up on (timeouts, retried transport). A late create-if-absent root write is dangerous only for an unresolved root (D105): the write at the generation above the safe one is either found by the copy-forward of the next resolution (Already_exists, the resolution restarts and adopts a member) or lands after the adoption at a generation not above the safe one (present: no effect; absent: a stale root that is never the greatest and whose references nobody needs). No Java issue: the interleaving is closed by the create-if-absent copy-forward plus the removal tails' protection of the in-flight data's references (`inflight_blobs`); a Java that removed the failed write's references before the resolution would corrupt the repository. |
| A18 | **The remote reader's read of `index-<generation>` returns the data that its listing showed, or fails.** `Remote_Reader_Contract.reader_step` enables `read_data` only when the blob holds the listed data. **A Java change (JAVA-15, confirmed, https://github.com/elastic/elasticsearch/issues/168440):** the reader lists the root again after reading and accepts the read only if the generation it read is still the highest, otherwise it retries. | Without it the theorem is false in the model: a root listed as the highest (a copy of the safe data made by the resolution) is removed by a later cleanup and re-created by the late landing (A17) of the failed write at that generation, whose data names a snapshot that was never committed and whose blobs a delete or cleanup has removed; the reader then reads that data and finds a snapshot it cannot restore. The re-list suffices because a root is removed only after a higher generation was written, so a re-list that still shows the generation as highest proves the blob was not removed and re-created during the read. It needs a strongly consistent listing. The re-list is not encoded as a reader step: the guard on `read_data` states its effect. |
| A19 | **A late write of a departed data node is a fresh-named orphan (assumed; not modelled as a step).** After `abandon_shard_snapshot` the node's later writes (data blobs, a shard generation blob under a uuid it chose, `snap-<snapshot>` of its own failed shard snapshot) are not steps of the model. | The Java master fails the shards of a node that left (`processWaitingShardsAndRemovedNodes`) and drops its later reports (the status is completed); the node's task is not cancelled. The uuids are fresh (A3), the derived name belongs to the failed shard snapshot only (a terminal status never starts again; the failed shard is in no snapshot's data), so a late landing only leaks, as A17 for the other blobs; a write into a dropped container leaks. Not modelled because the model's record slot per shard and `shard_guarantee` cannot hold a record whose status is answered. No Java issue (JAVA-2 would need the resume of a paused shard on a second node, M9.3). |
| A20 | (Never part of the table; the number is unused.) | |
| A21 | **A takeover does not happen while a finalize is in flight and an earlier entry has a success where the finalized snapshot has one (assumed; the Java is assumed fixed).** `System_Steps.takeover_allowed`, a premise of `master_takeover`: if the finalize is at `Await_publication` for snapshot S, no entry before S has a `Shard_success` at a shard where S has a `Shard_success`. Every other takeover is modelled: slot free, finalize, delete and root write in flight dropped (`takeover_orphans`, `root_inflight`), entries, deletions, cleanup and register kept. | `SnapshotsService.runNextRepositoryDataWriteTask` (2783-2820) finalizes the first completed entry in list order, from the data it reads; `RepositoryData.addSnapshot` (358-399) sets each shard of the finalized snapshot to the generation that snapshot names (`ShardGenerations.builder().putAll(shardGenerations).update(updated)`), and the rewrite of the earlier entries' generations after a finalize (`SnapshotsServiceUtils.stateWithoutSnapshot`, 693-810) is part of the cluster-state update that follows the root write. If the old master is lost between the two, the new master finalizes the earlier entry E0 (success s0) on data that already lists S (success u built on s0): the shard goes back to s0, which does not list S's files, and S's re-finalization is a no-op. A later delete of another snapshot then removes S's data blobs. Candidate JAVA-16, Q8 in `doc/questions-for-maintainer.md`; coordinator informed. A fix (the new master re-bases the entries from the data it reads, or the rewrite is part of the finalize) would make the guard unnecessary. |
| A22 | **The late writes of a dropped operation are idempotent rewrites or fresh-named orphans (assumed; not modelled as steps).** At a takeover the model drops the old master's finalize and delete (the blobs they may have written are `takeover_orphans`) and keeps the master's clone records. The writes that those operations had not yet issued may land later in the Java. A dropped finalize's remaining writes are `snap-`, `meta-` and index metadata blobs whose names and content are the same as the ones the new master's finalize of the same entry writes (a function of the name, `metadata_blob_content`), or fresh-uuid index metadata blobs; a dropped delete's are fresh-uuid shard generation blobs and, after its publication, root blobs it removes; a dropped clone's are a fresh-uuid shard generation blob and the derived `snap-<target>` shard blob, which the new master's re-run (`startClones`) writes again. A late landing is therefore a rewrite of the same content (no change, A9) or a leak (A17, A19); the root write is the one that matters and is modelled (`root_inflight`). A clone entry with no shard statuses (initializing: read-only) is removed by the new master and is the same as a clone that was never created. | The store executes requests that the client gave up on, and the old master's tasks are not cancelled (`SnapshotsService.applyClusterState` fails only the listeners). The new master finalizes the first completed entry again from the cluster state, so a landing of the old finalize's metadata writes before, during or after is the same bytes; a landing after the snapshot's entry and data are gone leaks a derived-name blob that repository cleanup lists and removes (`stale_root_blobs`). A late failed write may leave a partial `snap-` blob: the Java overwrites it (the format writes use `failIfAlreadyExists = false`: `ChecksumBlobStoreFormat.write` 356-366, `FsBlobContainer.writeToPath` 289-308 deletes the existing file and writes again, `S3BlobContainer.writeBlob` 146-150 uses `ConditionalOperation.NONE`), whereas the model's finalize start refuses to start over a partial blob (`metadata_clear`), which loses that execution and not safety. No Java issue. |
| A23 | **A failed overwrite of an existing metadata blob leaves the old blob (assumed; JAVA-17, confirmed by the maintainer and raised on #168223, Q9).** `finalize_write_metadata_blob_failed` accepts, for a blob that exists, only the outcomes that leave it present with its content (`write_blob_overwriting`, the guard of the rule). | `ChecksumBlobStoreFormat.write` passes `failIfAlreadyExists=false, atomic=false`; `FsBlobContainer.writeToPath` (289-308) deletes the old file and writes the new one under the final name, so a write that fails after the delete leaves the blob missing or short for good (the cloud stores replace the object atomically). The re-run of a finalize writes `snap-S` and `meta-S` before it looks at the data (`finalizeSnapshot` 1974-2100), so after a takeover whose old root write landed (data listing S adopted by the resolution, or read after an unclean start) the rewrite destroys the blobs of a listed snapshot and S is no longer restorable. Without A23 `finalizer_fault_step_store` (a step removes no blob) is false, hence `repository_never_corrupted` and the restore guarantee RS-G2. Fix the Java would need: write these blobs through a temporary file and an atomic move, or skip the writes when the data already lists S. `Blob_Container_Store_Types.atomic_replace_guard` proves the guard for a store with an atomic replace (the cloud stores), so A23 remains an assumption only for the file store (`Delete_then_write`); the finalize rule itself is not parameterized by the store type (it carries the guard), and no system theorem imports the typed store. |
| A24 | **A snapshot or clone entry is finalized at a repository format no older than the data's (assumed; JAVA-18 candidate, Q10).** The format version of an entry is fixed when the entry is created, from the data then (`minCompatibleVersion`). A delete that removes the oldest snapshots advances the format; an entry created before it, whose snapshot finalizes after it, writes a root at the older version. | `RepositoryData.snapshotsToXContent` (635-788) omits the shard generations below 7.6 and the index metadata generations below 7.9 with no check, and throws `lost uuid` below 7.12 (683-701); `SnapshotsService` 2245-2253 and 505-509 fix the version at creation and a create can run while a delete writes (`executeConsistentStateUpdate`, 735-790). The theorems of `Repository_Format` (`entry_version_lossless_after_delete`) show the write is lossless only if the delete changed no feature. Not in the system state (the model has one format): the system theorems are about the format at which every write is lossless; a repository whose supported nodes all have an index version above 7.16 and whose snapshots are all newer than 7.12 has only that format (`format_independent_of_nodes`). Reachable only on a repository that still holds snapshots from before the thresholds and only when a create or clone is accepted while the delete that retires them is writing; practically unreachable on a repository created at 7.12 or later (JAVA-18 has the caveat). |
| A25 | **The create's task checks that the generation of its `RepositoryData` equals the generation of the `RepositoryMetadata` it captured (assumed; the maintainer's fix of JAVA-12 case (a)).** `System_Repository_View.create_task_checks captured register data_generation`: the register equals the captured metadata (the Java's executor test) and the data's generation is the captured generation (the fix). | `SnapshotsService.java:358-386, 2075`: the metadata is captured before the data is read and nothing compares them; `BlobStoreRepository.updateState` assigns `metadata` (802) and, later, `latestKnownRepoGen` (830), so a create between them runs on data one commit behind. With the check, a read at the register's generation is the safe data (`view_read_at_register_is_safe_data`) and the create's resolution satisfies `create_indices_ok` (`view_create_indices_ok`). Also `executeConsistentStateUpdate` (735-790), the same pattern for clone and delete starts. |
| A26 | **The restore's marker task checks that the data the master read is still the safe data (assumed; the fix of JAVA-9).** `System_Steps.restore_task_checks`: a restore entry that is new in a step holds the data at the safe generation and `pending = generation` (A13), and the snapshot found in it is still in it. The Java's task checks only `ensureSnapshotNotDeleted` (`RestoreService.java:2452, 2712`). | `RestoreService.java:402` reads the data on the master before the task; a delete of the snapshot may start, commit and remove the blobs in between, and the task then creates the shards on stale data (`steps/M18-1-java-notes.md`). With the check the entries of `restore_runs` (restores with a marker) start on the safe data, which is restorable in every reachable state (`restore_task_check_restorable`); without it the model would show the shard recoveries failing. The unfixed variant is argued from the Java, not modelled. |

M10.1 (clone) adds no assumption: the clone's guards are `create_source_ok` and the SIP-G7 guards (D125), and a failed clone shard leaves orphans like a failed shard snapshot.

A4 could be challenged by a model with two writer clusters, which would show what the system does when it is
violated. It was not built (M15 skipped, D145): the Java does not try to survive it.

## 6. Milestones

The aim is to reach the headline theorems immediately, on a deliberately tiny
model, and then keep them true while the model grows. Every milestone from M1
on ends with:

- the headline theorems of section 4 (those whose rules exist so far) proved
  over the current model, with the
  [whole session checked in jEdit](../CLAUDE.md#verify-the-whole-session) and no `sorry`;
- the traceability table extended with the new rules;
- a **contract review** by a fresh agent (`steps/CONTRACT-REVIEW.md`) after the code review: test the
  documents in `doc/contracts/` against what the milestone built, maintain `doc/contracts/status.md`, and propose
  (never make) changes to the cut points. The contracts are hypotheses and this is how we learn whether they
  are good;
- a review-and-refactor step by a fresh agent (`steps/REVIEW.md`), just before the milestone is
  closed: split big theories, remove duplication, improve naming and documentation, bring the
  traceability table up to date, all without changing the meaning of any definition or headline
  statement;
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
- leaves the session checked in jEdit with no `sorry`, and is a commit, so the last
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
     DESIGN.md section 1);
   - rules: `snapshot_shard` (DESIGN.md section 7 steps), `finalize_snapshot`
     including the `write_index_gen` steps (DESIGN.md section 6 and DESIGN.md
     section 9), and a read-only `restore_snapshot`;
   - definitions of `intact` and `restorable` (section 3);
   - theorems: `repository_never_corrupted`, `created_snapshot_restorable`
     and `index_blobs_write_once`, in their section 4 form. They are close to
     trivial at this size, and that is the point: the statements, the
     invariant structure and the `ROOT` session are in place, and every later
     milestone is a delta inside the existing theories.

   Steps:
   1. Session, `Identifiers`, `Transition_System`, and `Blob_Container` with
      its operation interface and `intact` defined over a trivial repository.
      Prove the interface-level lemmas (a blob is never changed except through
      an operation, written blobs keep their content) before any actor uses
      the container.
   2. The root protocol alone (`write_index_gen`, and the master reading the
      safe generation from cluster state), with `repository_never_corrupted`
      for a repository that has no snapshot contents.
   3. Shard blobs and `finalize_snapshot` as one in-flight operation record
      whose positions are the effects of the Java method in order, with
      write-before-reference ordering. This is the first test of the
      composition style in DESIGN.md section 3: the record, the one-effect-per-step rule,
      and the actor frame.
   4. Restore and `restorable`, then `created_snapshot_restorable` and
      `index_blobs_write_once`.
3. **M2, several snapshots in sequence.** More than one snapshot, more than
   one index and shard, data-blob deduplication against the previous shard
   generation, the shard generation chain, shared index-metadata blobs
   (`index_meta_data_generations`). Adds `no_lost_updates`,
   `generation_monotonic`, snapshot immutability, internal consistency of
   `repository_data`, and the *sound* shard generation invariant (DESIGN.md section 15).
   **Finalize's own cleanup is part of this milestone, so the store stops only
   growing here, not at M5.** After a successful finalize the Java reports the
   snapshot finished and then deletes the obsolete shard generation blobs (the
   shard `index-<uuid>` blobs that the old `repository_data` referenced and the
   new one does not, which a second snapshot of the same shard produces) and the
   previous root generation, in a separate bulk delete that only logs failure.
   M2 therefore adds `delete_blobs_ignoring_if_not_exists` to the blob
   container. The M1 restore proofs that rely on the store only growing
   (`system_step_store_extends`, `restore_shard_integrity`) carry over with a
   weaker fact and need no general protection clause here: the blobs finalize
   removes are of kinds a restore never reads (obsolete shard generation blobs
   and old root generations), because a restore reads the root `snap-` and
   `meta-`, the index metadata blob, the shard-level `snap-` and the data blobs,
   and the master reads only the safe generation. State that fact as a lemma
   about the removed set and the restore read set. The general protection
   clause (only blobs no snapshot in the latest generation references are
   removed) is needed for a delete at M5, and for a concurrent shard snapshot's
   read of a shard generation blob at M6.
4. **M3, foundations and scheduling (phase S, happy path).** Phase S proves each subsystem of `doc/contracts/`
   one by one, leaf first, against its contract under its rely conditions as locale assumptions, using local
   clauses. *Happy path* means a reliable store, one master, no zombies and no failures, but the interfaces carry the
   failure outcomes from the start, so that phase F widens implementations without changing what the use cases
   depend on. M3: names and the per-snapshot shard blob (M3.1), the contract framework (M3.2), the fault-capable
   interfaces (M3.3) and the blob-free SIP machine (M3.4).
5. **M4, the data path (phase S).** The shard snapshotter (M4.1), the root protocol (M4.2) and the finalizer with index-metadata
   deduplication and an idempotent `add_snapshot` (M4.3), each as a primary component with its own state types,
   rules and local invariants under an explicit rely. There is no monolith in the final model.
6. **M5, removal and reading (phase S).** The delete as a primary component up to `Delete_done` (M5.1), the removal tails with the
   protected set owned by DC and no retention window, JAVA-3 (M5.2), restore with the in-use rule (M5.3), the component footprints (M5.4), the system composition (M5.5) and the
   discharge of the rely conditions (M5.6).
7. **M6, the use cases (phase U, happy path).** The use cases one by one, proved from the contracts alone, with the
   work on the relationships between subsystems: create (M6.1), delete (M6.2, `delete_is_all_or_nothing`, a
   non-vacuous `delete_started`), concurrent snapshots (M6.3), a snapshot and a delete concurrently with abort and
   the dedup-versus-delete race (M6.4, `scheduling_exclusion`), restore alongside (M6.5), and the headline theorems
   at the system layer (M6.6, `System_Headline`), after which the monolith was retired (done: deleted, tags `m2` and `m3` keep it). Budget most of the remaining
   time here. A stall here still leaves M1 to M5 as a complete result.
8. **M7, the faults begin (phase F): store outcomes, zombie masters and the two Java fixes.** The blob container
   fault model (ambiguous success, partial `delete_blobs_ignoring_if_not_exists`, partial blobs, DESIGN.md
   section 4), cluster state as a compare-and-set register with sessions and zombie masters (DESIGN.md section 5),
   the full `write_index_gen` protocol invariants, and deferred cleanup after an ambiguous root write. First real
   use of `no_lost_updates` against a stale writer. This milestone models only the *old* master's side of a
   failover. After the master changes, the in-flight entries it left in cluster state are stranded: the model
   does not let the new master resume them; M11 added that (DESIGN.md section 11). The new master can
   still start fresh operations. The M6 invariants are strengthened, not replaced: each fault adds a way for an
   old actor to act late, which the M6.4 abort case has already modelled in miniature.

   Steps: (1) an ambiguous `write_blob` (success reported as failure) with deferred cleanup, followed by the
   resolution of the root generation before the next write (JAVA-6, issue #165731); (2) a partial
   `delete_blobs_ignoring_if_not_exists`; (3) a partial blob under its final name; (4) the compare-and-set
   register and a zombie master whose blob writes land late; (5) a cluster-state update whose response says it
   failed although it took effect, which ends the submitting master's session and starts a new one, and a
   snapshot create request retried by the new session, which gets a **fresh** `snapshot_id` (JAVA-8, DESIGN.md
   section 17, requirements 3 and 4). The retry may fail on the snapshot name, which the model does not
   represent. Step 5 is where the delete-protection invariant of M5 and M6 has to cover the blobs of a snapshot
   whose first execution was not acknowledged. Each step ends with the *fault pass* (DESIGN.md section 18).

After M7 the milestones were as follows (status as built; each ends with a code review M<n>-R and a contract review M<n>-C, and
is tagged `m<n>`). The detail is in DESIGN.md section 18 and `steps/README.md`.

| Milestone | Content | Status and decisions |
| --- | --- | --- |
| M8 | The remote read-only cluster: the reader as a world beside the system, finding the root by listing (A10), A18, JAVA-15 | done, tag `m8` (M8.1, D107 to D109) |
| M9 | Shard failure, node failure, disconnects, reassignment, abort of an in-progress snapshot, pause and resume (A19, JAVA-1, JAVA-2) | done, tag `m9` (D110 to D122). The zombie data node's late writes are assumed (A19), not a step (M9.4 not built) |
| M10 | Clone (SIP-G7) and the repository cleanup operation | done, tag `m10` (D124 to D126); no new assumption |
| M11 | New-master takeover with an operation in flight (`master_takeover`, A21, JAVA-16) | done, tag `m11` (D127 to D134) |
| M12 | Store-weakening sweep: the overwrite window and A23 (JAVA-17), a listing that may miss blobs (A8 released), the closing of the takeover abstractions (A22) | done, tag `m12` (D135 to D143) |
| M13 | Several repositories and projects: the independent product of systems, the lifted headline, zombie and remote theorems (`Repositories_Headline`), A7 as a layout hypothesis | done, tag `m13` (D144); registration is not modelled (OPEN-13) |
| M14 | Repository format versions, rolling upgrade and store types, at the data level (A24, JAVA-18) | done, tag `m14` (D146) |
| M15 | Two-cluster misuse (A4), overlapping namespaces (A7) | skipped (D145) |
| M16 | The full-cluster restart (`full_cluster_restart`, JAVA-7, CS-G5, MT-G6) | done, tag `m16` (D147) |
| M17 | The repository object's local view of the data (`Repository_View`, JAVA-12, A25, A11 create half as a theorem) | done, tag `m17` (D148) |
| M18 | A restore never fails for a missing object once its marker is set; the marker task's check (A26, A13, JAVA-9) | done, tag `m18` (D149) |
| F | Final review: clean build, oracle check, reader's guide, consistency sweep, open decisions | `steps/F-report.md` |

Liveness is not planned. The modelling effort is for safety.

The status of every Java issue is in the table at the top of `JAVA_ISSUES.md`.

If M1 to M5 turn out painful, change the abstraction before continuing. They
are the cheapest place to discover that it is wrong.

## 7. Risks

- **Concurrency invariants are hard to find.** M6 may need several attempts.
  Mitigate by proving the sequential milestones with an eye to which facts will
  generalize, and by stating invariants per subsystem so that each is small.
- **Model too faithful, proofs intractable.** Prefer abstracting the *contents*
  of blobs (sets of ids) and keeping the *ordering* of effects exact.
- **Model too abstract, proofs vacuous.** The main guard is fidelity: the Java
  mostly works, so a model that follows the code's ordering of effects closely
  should be able to prove its properties, and a proof that goes through easily
  on an over-simplified model is a warning. We deliberately do not add separate
  reachability lemmas, smoke tests or scratch demonstrations that the rules can fire, and no
  liveness work: the modelling effort is for safety, which finds the more interesting bugs. Say so in a
  step's report if a theorem looks suspiciously easy.
- **The code changes.** Pin a commit. Treat drift as a re-validation task and
  keep the traceability table current.
- **The properties as stated are false.** Possible, and it would be a result:
  the failing Isabelle goal is a candidate counterexample to take back to the
  code. Follow the bug workflow in CONVENTIONS.md section 4: record it in
  `JAVA_ISSUES.md`, model the fix, and keep going. Never weaken the claim to
  make it pass without noting it.
- **Over-reliance on fixes.** If the list of required fixes grows long, the
  theorems say little about the system as it ships. Keep the list visible,
  and prioritize reviewing entries that affect the headline theorems.

The safety argument of the M5 system, invariant by invariant, is in [doc/invariants.md](doc/invariants.md).

M10.2 (the repository cleanup) adds no assumption. Its abstractions (the identity rewrite of the root is not a step, the container of a held index is kept, the entry may end before the tails finish) are listed in D126.
