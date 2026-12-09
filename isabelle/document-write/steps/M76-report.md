# M76 report — FIDELITY_GAPS A10/B15

## Built

- `bump_terms_under_block` no longer zeroes `op_active` (real drain required).
- `sys_primary_write_locked` requires `op_active > 0` and
  `primary_op_term_bounded pt`.

## Build

MCP: Operation_Permits, System, Safety — 0 errors.