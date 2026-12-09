# M79 report — FIDELITY_GAPS A4 (promotion/relocation reachability)

## Built

- `sys_start_promotion` — `None` → `Some (primary_promotion_initial term cs_view)`.
- `sys_start_relocation` — `None` → `Some (relocation_initial searcher listeners gcp)`.
- `sys_promotion_bump_term_step` — successful CS RMW term bump from `Promotion_idle`.
- Preservation cases for gcp_ok / listeners_allowed / ack_ok.

## Build

MCP: System — 0 errors.
