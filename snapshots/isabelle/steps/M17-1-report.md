# M17.1 report: the repository object's local view (plan; results are added below as items finish)

Java: `steps/M17-1-java-notes.md`.

## Structure chosen (cheapest first, D123)

New theories on top of `System_Remote_Reader`, no change to `system_step`, no `Snapshots_Base` split:

- `Repository_View` (component level, `BlobStoreRepository`): the record `repository_view` (`metadata`,
  `latestKnownRepoGen`, `latestKnownRepositoryData`, `uncleanStart`, read-only flag), `view_best_effort`, and the steps
  `view_apply_metadata` (`updateState` 802-811), `view_apply_generation` (816-835: the gap to the first is JAVA-12 case
  (a)), `view_load` (`doGetRepositoryData` 2740-2842, also the master's own write, 3269), `view_reset_failed_load`
  (2972) and `view_restart` (`createRepository`/`doStart`), and the relation `view_reads` (what `getRepositoryData`
  returns: cache hit, load of the known generation, or in best-effort mode the highest listed root).
- `System_Repository_View` (system level): the world, like `System_Remote_Reader`'s: the system, one view, and the
  ghost `view_roots` (the root blobs of every state so far). The view steps are stutters of the system, the system steps
  stutter the view. Invariant `view_world_ok`: the cached data and the known generation are roots that existed (never
  ahead of the store), and `roots_consistent`: a root seen earlier whose generation is at or above the safe generation is
  still there with the same data (from `root_data_stays`). Theorems: a read at the register's generation is the safe data
  (A25), hence `create_indices_ok` for an event resolved against it; the finalize's, delete's and restore's reads at
  the register's generation are the safe data (`finalize_guard_implied`, `restore_starts_safe`); the restart is a
  world step and every read after it is of a root that existed.

## Rejected alternatives

1. The view as a field of `system` with its own `system_step` rules (updates, load, restart as participants): about 30
   theories case on `system_step`; the view changes nothing the other components read, so the cost buys nothing.
2. A view that is a pure function of the register with a staleness set, with no steps: cannot express the gap between
   assigning `metadata` and `latestKnownRepoGen`, nor the restart, nor the best-effort listing; the steps are cheap in a
   world (as for the remote reader) and keep the statement honest.
3. Removing the guard `create_indices_ok` from the create rule and replacing it by the view's resolution: needs the view in
   the state (1). The guard stays, as `finalize_start` keeps its guard beside `finalize_guard_implied`; the new theorem
   says what the Java check (A25) implies.
