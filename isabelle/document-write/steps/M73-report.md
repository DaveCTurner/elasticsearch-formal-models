# M73 report

## Built

- `system_ack_ok`: replication may ack ∧ (REQUEST ⇒ Some after_write with
  `after_write_may_respond`; ASYNC may have None).
- Congruence lemmas so T2 stability proofs survive the stronger ack predicate.
- Safety: `system_request_without_after_write_blocks_ack`.

## Build

MCP: System, Safety checked.

## M73-R readiness

Ready.
