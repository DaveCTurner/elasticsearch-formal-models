# Repository view (RV)

Status: modelled, as a world beside the system (`Repository_View`, `System_Repository_View`). Subsystem layer. Java notes: `steps/M17-1-java-notes.md`.

## Java

`BlobStoreRepository` (one object per node and repository): `metadata` (208), `latestKnownRepoGen` (2551), the cache `latestKnownRepositoryData` (2554), `uncleanStart` (506), `bestEffortConsistency` (520); `updateState` (800-835, called on every node for every applied state by `RepositoriesService.applyClusterState`, 754-877), `getRepositoryData` (2557-2600), `doGetRepositoryData` (2740-2837), `cacheRepositoryData` (2845-2870), `doStart` (605-607).

## Owns

Nothing shared. The view is local to a node and changes only by its own steps: `view_apply_metadata`, `view_apply_generation`, `view_load` (also the master's own write leaving the data in the cache), `view_reset_after_failed_load`, `view_restart`.

## Guarantees

- **RV-G1 (never ahead of the store).** Every read of the view (a cache hit, a load of the tracked generation, in best-effort mode the highest listed root) returns data of a root blob that was present in some state of the execution so far. `view_read_is_root`.
- **RV-G2 (a read at the register's generation is the safe data).** If the generation a read returned is the register's generation, the data is the data of the safe generation, from the cache or from a load. `view_read_at_register_is_safe_data`. The staleness of a view is only a lower generation.
- **RV-G3 (the create, A11 under A25).** A create resolved against the data of the view satisfies `create_indices_ok` when its task ran with the register equal to the captured metadata and the data's generation equal to the captured metadata's generation (`create_task_checks`). `view_create_indices_ok`. Without the second conjunct the data may be one generation behind (JAVA-12 case (a)): see below.
- **RV-G4 (the finalize and the delete).** Their commit fails unless the generation they read is the register's (`BlobStoreRepository.java:3228`), so a finalize that goes on reads the safe data and its guard `results_listed` is implied (`view_finalize_guard_implied`, from `finalize_guard_implied`'s agreement); a delete that goes on reads the safe data by RV-G2 (no theorem of its own); a read below the register's generation is a root written and never committed, the model's failed root write and its resolution.
- **RV-G5 (the restart).** A restart or registration creates a new object (`view_start`): unknown generation, empty cache, `uncleanStart` from the register then. It is a step of the world, not of the system: any node may lose its view at any time; the invariant `view_world_ok` is preserved.

## Rely conditions

- **RV-R1.** The register's generation is the safe generation (`link_register_safe`); a root at or above the safe generation is never overwritten or removed (`root_data_stays`).
- **RV-R2 (A25, JAVA-12).** The create's task compares the generation of its data with the generation of the metadata it captured. Not in the Java today.
- **RV-R3 (A13).** The restore start has no check of the generation it read against the register (`RestoreService.java:402`; none at the marker): `restore_task_checks` stays assumed; the view shows what it needs (`view_restore_start_safe`: the read is at the register's generation and `pending = generation`).
- **RV-R4 (A18).** The reader's repository is read-only, so best-effort mode with no cache and no tracking (`updateState` returns at 814). Each read lists the root and loads the highest of the listing and its own earlier hint, which is a root it has listed before: a root of `world_history`; its content is the data listed unless the root was removed and re-created (JAVA-15), so A18 is unchanged.

## The JAVA-12 interleaving (without A25)

`updateState` assigns `metadata` (802) and, later, `latestKnownRepoGen` (830). A create on another thread between them captures the new metadata (generation `g+1`, committed by a delete that dropped index `I`) and loads the data of the old tracked generation `g` (which lists `I`). At execution the register equals the captured metadata, so it runs and reuses `I` (JAVA-10's shape past the delete-side filter: the drop list of the delete excluded only the ids the entries named at its commit). In the model: `view_apply_metadata` then a read with the tracked generation `g` below the register's `g+1`: `view_reads` returns the data of `g`, `view_create_indices_ok` does not apply because `create_task_checks` fails.

## Existing model

`Repository_View` (the record `repository_view`, `view_start`, `view_reads`, the steps `view_apply_metadata`, `view_apply_generation`, `view_load`, `view_reset_after_failed_load`, `view_restart`) and `System_Repository_View` (the world, `view_world_ok`, `roots_consistent`, `view_read_is_root`, `view_read_at_register_is_safe_data`, `view_create_indices_ok`, `view_finalize_guard_implied`, `view_restore_start_safe`). Nothing imports them: the view is a world beside `system`, and every system theorem holds of `view_system world`. Evidence per row: [status.md](status.md) 'M17-C'.

## Open questions

- The Java fix of JAVA-12 (A25): where the comparison sits (the task, or `SnapshotsService.executeConsistentStateUpdate` for the clone and delete starts) is the maintainer's. The model assumes the comparison for the create only; the clone and delete starts read the data in a task and have the same window (the model's clone and delete guards are covered by the same wording).
- The restore start (A13): RV-R3 stays assumed until M18 decides the Java fix (a comparison at the marker, or a start only on resolved data).
- Whether the view of a lagging `metadata` (an object a state behind) needs a step of its own: no, it only lowers the view.
