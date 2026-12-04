# M3.3 report: the framework fix and the boundary events

Done. Work commits: 2548247 (Part A), 817caee (`Boundary_Events.thy`), then one commit per contract document
(0969f5c SIP, 7582a2a SH, 28b851d FN, 61e0e07 RP, 4b91982 DC, 15da61e RS, b0e68ed CS). The report commit follows.

## Part A: the rely sees the local state

- New signature: `locale rely_guarantee initial local_step rely` with
  `rely :: 'local => 'shared => 'shared => bool`. `labelled_rely_guarantee` and `contract_refinement` take the same
  `rely`. A rely that ignores the local state ignores its first argument. No shared-only form remains.
- `composite_step` allows `local' = local and rely local shared shared'`. The three obligations, `guarantee_holds`,
  `refines_environment` and `refinement_holds` are re-proved unchanged apart from the extra argument.
- `rely_preserves shared_part` now quantifies over every local state: `ALL local shared shared'. shared_part shared
  --> rely local shared shared' --> shared_part shared'`. The frame lemmas (`environment_step_local_only`,
  `_shared_only`, `_local_and_shared`, `_with_mixed_part`) are restated for it. In `_with_mixed_part` the mixed
  hypothesis is `rely local shared shared'`.
- For M4.1: a shared-only clause that holds only for the rely of one particular local state (SH-R1 is the case) is not
  `rely_preserves`. State it as a mixed clause and prove it with `environment_step_with_mixed_part`, using the
  local-dependent rely hypothesis there. The guide (`doc/contracts/framework.md`) is updated.

## Part B: `Boundary_Events.thy` (imports `Repository_Data`, types only)

- `shard_marker`: `Init_marker snapshot index shard generation` | `Abort_marker snapshot index shard`.
- `shard_snapshot_outcome`: `Shard_snapshot_success generation` | `Shard_snapshot_failure`;
  `shard_snapshot_result`: `Shard_snapshot_result snapshot index shard outcome`.
- `finalize_request`: `Finalize_start snapshot generation`; `finalize_response`: `Finalize_done snapshot generation` |
  `Finalize_failed snapshot` (possibly ambiguous).
- `root_write_request`: `Write_index_gen repository_data generation`; `root_write_result`: `Published generation` |
  `Publish_failed` (possibly ambiguous).
- `delete_request`: `Delete_start snapshots generation`; `delete_response`: `Delete_done` | `Delete_failed`.
- `restore_marker`: `Restore_in_use snapshot` | `Restore_finish snapshot`.
- `task_result`: `Task_applied` | `Task_failed` | `Task_ambiguous`.
- Failure constructors are commented as not taken. No node identifier anywhere (commented). Listed in `ROOT` and
  CONVENTIONS.md section 2. Each of the seven contract documents (SIP, SH, FN, RP, DC, RS, CS) now names its alphabet.

## Decisions and differences from the contracts

- The Java names the request `writeIndexGen`, which collides with the model's in-flight record type `write_index_gen`,
  so the request type is `root_write_request` with constructor `Write_index_gen`. Noted in the RP contract.
- The contracts' text omits the index from `INIT` (the model has it) and carries shard results in `finalize_start`
  (the model reads them from cluster state). Noted in SIP and FN; ids unchanged.
- The cleanup list, repository cleanup start, restore request and restore result have no boundary type yet.

## For M3.4 (SIP machine)

Use `shard_marker`, `shard_snapshot_result`, `finalize_request/response`, `delete_request/response`,
`restore_marker` and `task_result` as the alphabet. The SIP machine has no blob state: take `'shared` as the
cluster-state part, or `unit` with `rely` ignoring both of its state arguments.

## Open questions

None about the Java; no `JAVA_ISSUES.md` entries.

## Build

`isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .` after the formatter, final line:
`0:00:53 elapsed time, 0:00:50 cpu time, factor 0.94`.
