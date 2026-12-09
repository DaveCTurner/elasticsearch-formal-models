# M72 report

## Built

- `tracker_gcp_ok`: finite in-sync ∧ GCP ≤ every assigned (non-UNASSIGNED)
  in-sync LCP.
- Java-shaped `compute_global_checkpoint` (pending/UNASSIGNED → fallback).
- Preservation for advance, handoff start/abort/complete, interrupt,
  activate, begin_mark, notify, update_from_master.
- Component refusals: activate LCP < GCP/NO_OPS; begin_mark/notify refuse
  already-in-sync with LCP < GCP; update_from_master requires finite id sets.
- `system_gcp_ok = tracker_gcp_ok ∘ sys_tracker`.
- Stripped post-state `system_gcp_ok` premises from all `sys_tracker_*` steps;
  `system_step_tracker_unchanged_or_gcp_ok` / reachable guarantee proved via
  preservation.

## Build

MCP: Replication_Tracker, System, Safety checked.

## M72-R readiness

Ready.
