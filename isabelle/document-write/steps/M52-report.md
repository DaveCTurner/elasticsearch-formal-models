# M52 report

## Built

- `Local_Checkpoint_Tracker`: `lcp_processed_pending` set (Java processed
  bitset abstraction); `advance_processed_checkpoint` / `_n` advances the
  contiguous processed prefix; `lcp_has_processed`; out-of-order
  `lcp_mark_processed`; `lcp_set_processed_checkpoint` for bulk gap close.
- Well-formed requires finite pending and pending seqnos strictly above
  checkpoint and ≤ max.
- Characterizing lemmas: monotone mark; mark records seq (pending or ≤ cp);
  consecutive mark advances when pending finite; out-of-order stays pending
  until absorbed.
- `Replica_Apply.has_been_processed_before` → `lcp_has_processed`.
- `Primary_Promotion` gap fill uses `lcp_set_processed_checkpoint`; gap NoOp
  step lemmas assume empty pending for exact +1 advance.

## Build

MCP bulk `ROOT`: all 29 theories checked, 0 errors.

## M52-R readiness

Ready.
