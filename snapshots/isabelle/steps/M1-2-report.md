# M1.2 report

## Built

- `Cluster_State.thy`: `record repository_metadata` (`generation`, `pending_generation`),
  `initial_repository_metadata`, tasks `set_pending_generation_task`, `mark_repo_corrupted_task`,
  `set_safe_generation_task`. A task returns `(took_effect, metadata')`; on a failed precondition the
  metadata is unchanged.
- `Blob_Store_Repository.thy`: datatype `write_index_gen` whose constructors are the positions
  `Set_pending_generation`, `Ensure_safe_generation_exists`, `Mark_repo_corrupted`, `Write_index_blob`,
  `Write_index_latest`, `Set_safe_generation` (each carries `repository_data`, `expected`, `new` as live).
  Functions by recursion: `expected_generation`, `claimed_generation`, `operation_repository_data`,
  `index_blob_unwritten`, `index_blob_written`. `record repository_state` = `blob_store`,
  `repository_metadata`, `in_flight :: write_index_gen option`, ghosts `finalized`,
  `index_blob_written_twice`. Rules: `start_write_index_gen`, `set_pending_generation`,
  `ensure_safe_generation_exists`, `mark_repo_corrupted`, `write_index_blob`, `write_index_latest`,
  `set_safe_generation`. Failures remove the operation (`Already_exists`, failed tasks).
- `System.thy`: `system_state = repository_state` (synonym), `initial_state`, `system_step` (disjunction
  of the rules), `interpretation system: transition_system`.
- `Generation_Invariants.thy`: `generation_at_most_pending`, `pending_at_least_empty`,
  `index_blobs_not_above_pending`, `operation_generations`, `no_index_blob_overwrite`; conjunction
  `generation_invariant`; one `*_preserves_generation_invariant` per rule.
- `Integrity_Invariants.thy`: `safe_generation_intact`, `generation_not_corrupted`, `operation_integrity`;
  `integrity_invariant`; one preservation lemma per rule. The mark rule's success case is refuted.
- `System_Invariant.thy`: `system_invariant`, `reachable_system_invariant`.
- `Safety.thy`: `readable_generations` (the safe generation), `repository_never_corrupted`,
  `repository_never_marked_corrupted`, `index_blobs_write_once`, `pending_generation_at_least_generation`.
- In place: `intact` now holds for `empty_repo_gen` (sanity lemmas restated, `intact_empty_repo_gen`,
  `intact_root_present` added); `present_blobs` added; `blob_content` gained `Index_latest_generation`;
  `write_blob_keeps_present` added to `Blob_Container.thy`.

## Decisions and abstractions

- Single optional `in_flight` record, no master id. `system_state` is a synonym for `repository_state`
  because there is one repository and one master; the System state is to be refined in place later.
- `expected_generation` is read from the cluster state at start, so the local `genId == expectedGen`
  check holds by construction. Start also requires `empty_repo_gen <= generation` (getRepositoryData fails
  on a corrupted repository). Start requires `reachable_blobs repository_data` present (caller's obligation).
- Step 1 computes `pending + 1` from the cluster state (JAVA-6 is about the Java using a cached copy).
- `index.latest` is always written (the Java does so only if `SUPPORT_URL_REPO`, default true).
- Step 3 has no state filter or re-basing yet. A place is marked in the comment at `set_safe_generation`.
- Not modelled: read-only failure of step 1; the reset of `generation` for empty/unknown/best-effort
  (step 1 would write `safeGeneration` there); any blob write fault other than `Already_exists`.
- Zombie rejection: step 3's task requires `generation == expected` and `pending == new`, otherwise it fails
  and the operation is dropped (explained at `set_safe_generation`); no zombie exists yet.
- Nitpick/Quickcheck were not run: every preservation lemma went through directly. No reachability
  witness (that `finalized` can become true) is proved, so the rules are not shown non-vacuous.

## Open questions

None new. No `JAVA_ISSUES.md` entries added.

## For the next step

- Do not use `blob_store`, `generation`, `repository_metadata` as variable names in theories importing
  `Blob_Store_Repository` (they are record selectors); use `repository_store`, `root_generation`.
- Extend `write_index_gen` positions and `repository_data` in place. Clauses to extend:
  `operation_generations` (multiple operations, per-operation claims), `operation_integrity`
  (write-before-reference for finalize: `snapshot_blobs`), `safe_generation_intact`.
- `finalized` is a single bool; finalize needs it per snapshot, set in `set_safe_generation`.
- `Index_latest_blob` content is `Index_latest_generation`.

## Build

`isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .` (in `snapshots/isabelle`):
`0:00:09 elapsed time, 0:00:06 cpu time, factor 0.68` (preceded by `Finished Snapshots`).
