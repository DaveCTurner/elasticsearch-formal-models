# M67 report

## Built

- New `Operation_Permits`: active / queued blocks / delayed / block_held;
  `try_acquire_permit` (immediate vs delayed); `begin_block_operations` /
  `acquire_block_when_drained` / `release_block_operations` (flush delayed);
  `bump_terms_under_block` composing M66 bump with permit drain.
- Characterizing lemmas for delay, drain, flush, closed refuse, bump align.

## Build

MCP: Operation_Permits checked.

## M67-R readiness

Ready.
