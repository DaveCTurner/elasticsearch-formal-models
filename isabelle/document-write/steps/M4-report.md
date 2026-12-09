# M4 report

## Built

- `Local_Checkpoint_Tracker.thy`: max / processed / persisted checkpoints;
  `lcp_well_formed`; generate seqno; mark processed (+1 contiguous); mark
  persisted (≤ processed, advances); characterizing lemmas.

## Findings

- Contiguous prefix is represented by a single processed checkpoint advanced
  only when `seq_no = processed + 1` (Java bit-set collapsed to the checkpoint
  frontier for this milestone).
- Uses shared `seq_no` / `no_ops_performed` from Identifiers.

## Open questions / JAVA issues

- None. Bit-set holes remain abstractable later if a consumer needs them.

## Build

MCP: checked, 0 errors.

## M4-R readiness

Ready.
