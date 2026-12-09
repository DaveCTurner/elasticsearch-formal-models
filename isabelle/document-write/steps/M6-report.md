# M6 report

## Built

- Refined `translog_location` in `Identifiers.thy` to
  `Translog_location generation offset size` with `≤ₜₗ` (refl/trans/total).
- `Translog.thy`: append/read/sync_up_to/synced_covers; characterizing lemmas
  for assign-location, ordered successive appends, sync coverage and monotone
  frontier.
- Contracts Translog rows; ROOT entry.

## Findings

- Avoided binder name `size` (clashes with Isabelle `size`); use
  `payload_size`.
- Sync keeps the max of previous synced and new loc under `≤ₜₗ`.

## Open questions / JAVA issues

- None. Generation roll / trim left abstract for later recovery milestones.

## Build

MCP bulk check: 9 theories `checked`, 0 errors.

## M6-R readiness

Ready.
