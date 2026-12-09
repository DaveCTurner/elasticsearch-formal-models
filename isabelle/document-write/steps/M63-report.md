# M63 report

## Built

- `Replication_Tracker` mode bits: `rt_primary_mode` /
  `rt_handoff_in_progress` / `rt_relocated`; mode invariant in well-formed.
- `may_mutate_primary_checkpoints`; gated `try_add_in_sync` /
  `try_update_local_checkpoint` / `try_mark_pending_in_sync`.
- Handoff lifecycle: `activate_primary_mode`, `start_relocation_handoff`,
  `abort_relocation_handoff`, `complete_relocation_handoff`.
- Lemmas: handoff/relocated block mutations; start/complete/abort
  characterizations.

## Build

MCP: Replication_Tracker, Relocation, Shard_Failure, System, Safety — 0 errors.

## M63-R readiness

Ready.
