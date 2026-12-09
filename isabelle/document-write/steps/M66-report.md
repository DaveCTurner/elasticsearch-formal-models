# M66 report

## Built

- New `Primary_Terms`: pending vs operation primary term; bump phases
  idle/blocking/applying; `begin_primary_term_bump` then
  `apply_operation_primary_term`; replica accept `op_term ≥ operation`;
  primary op bound `op_term ≤ operation`.
- Characterizing lemmas for bump/apply alignment and stale replica reject.

## Build

MCP: Primary_Terms checked. Permit drain for bump is M67.

## M66-R readiness

Ready.
