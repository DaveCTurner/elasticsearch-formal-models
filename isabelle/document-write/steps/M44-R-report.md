# M44-R report

## Reviewed

- Four H themes map to M45–M54 with System wire (M55) and invariants (M56).
- Safe commit selection uses max_seqno ≤ GCP (not LCP alone) at find point;
  SafeCommitInfo exposes localCheckpoint for recovery start = LCP+1.
- Public refresh is a replication action with source `"api"`, distinct from
  PostWriteRefresh policies.

## Ready for M45

Yes — Auto_Id core.
