# M29 report

## Built

- Resync stream fields: remaining / in-flight / acked seqnos; phase
  `Promotion_resyncing`.
- Alphabet: `start_primary_replica_sync`, `resync_send_one`, `resync_ack_one`,
  `complete_primary_replica_sync` (only when drained).
- System steps for each; characterizing send/ack/complete lemmas.

## Build

MCP: `Primary_Promotion` and `System` checked, 0 errors; `Safety` rechecked.

## M29-R readiness

Ready.
