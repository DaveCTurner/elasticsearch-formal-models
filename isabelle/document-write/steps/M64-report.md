# M64 report

## Built

- `begin_mark_allocation_in_sync` (immediate in-sync vs wait/pending);
  `still_waiting_in_sync`; `update_local_checkpoint_may_notify` (promote +
  notify when LCP ≥ GCP); `interrupt_pending_in_sync_wait` (clear pending,
  recompute GCP).
- Characterizing lemmas for catch-up, wait, notify, interrupt, handoff block.

## Build

MCP: Replication_Tracker, System, Safety — 0 errors.

## M64-R readiness

Ready.
