# M17.1 report: the repository object's local view

Java: `steps/M17-1-java-notes.md`.

## Structure chosen (cheapest first, D123)

New theories on top of `System_Remote_Reader`, no change to `system_step`, no `Snapshots_Base` split:

- `Repository_View` (component level, `BlobStoreRepository`): the record `repository_view` (`metadata`,
  `latestKnownRepoGen`, `latestKnownRepositoryData`, `uncleanStart`, read-only flag), `view_best_effort`, and the steps
  `view_apply_metadata` (`updateState` 802-811), `view_apply_generation` (816-835: the gap to the first is JAVA-12 case
  (a)), `view_load` (`doGetRepositoryData` 2740-2837, also the master's own write, 3269), `view_reset_after_failed_load`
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

## Built

`Repository_View` and `System_Repository_View` (in `ROOT` after `System_Remote_Reader`). `view_world_ok` (reachable system, `state_roots`
within the ghost `view_roots`, `roots_consistent`, cache in `view_roots`) holds along `view_world_step` (`view_world_ok_reachable`).
Theorems: `view_read_is_root` (RV-G1), `view_read_at_register_is_safe_data` (RV-G2, uses `root_data_stays`, `link_register_safe`),
`view_create_indices_ok` under `create_task_checks` (A11 under A25, item 1), `view_finalize_guard_implied` (item 3),
`view_restore_start_safe` (item 4, A13), the restart as a world step (item 5). Item 2 (JAVA-6): the best-effort baseline is a root present in
some state (`view_read_is_root`); the model's resolution is the range-checked refinement; the Java view's `pending` is the register's or lower.
Contract: `doc/contracts/repository-view.md` (RV-G1 to G5, R1 to R4, the JAVA-12 interleaving); `status.md` section 'M17.1'.

## Decisions and abstractions

- The guard `create_indices_ok` stays in the create rule (as `finalize_start` keeps its guard beside `finalize_guard_implied`); the view says
  what the Java check implies. `bestEffortConsistency` is derived from the other fields (the Java assigns it after the metadata). The names an
  operation gives `latestKnownRepoGen` in best-effort mode (`bestGeneration`) are an unconstrained hint. A load whose root is absent fails.
- The view is a world, not a participant of `system_step`; the restart is a world step at any time (per node).
- Statement is easy by design: once `roots_consistent` is in place, A25's theorem is a short consequence. Say so: the content is the Java reading
  (the two halves of `updateState`, which operations compare what) and the invariant that a cached root of a generation still safe is unchanged.

## Open questions and Java issues

No new Java issue. JAVA-12 and JAVA-6 entries updated with findings. The restore start reads the view with no comparison at the marker (A13 stays);
the clone and delete starts (`executeConsistentStateUpdate`) have the JAVA-12 window too and read the data in a task: covered by A25's wording.

## Next step must know

Names: `view_reads`, `view_world_ok`, `roots_consistent`, `create_task_checks`. M18 can state the restore's read through `view_reads`.

Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`
