# M9 report

## Built

- `Replica_Apply.thy`: `has_been_processed_before` skip; stale vs newer live;
  apply updates LVM + LCP; no ifSeqNo fields on replica ops (A6).

## Findings

- Contiguous +1 `lcp_mark_processed` may no-op for non-contiguous replica
  seqnos; max is advanced. Gap-fill remains a promotion/recovery concern.

## Build

MCP: Replica_Apply checked, 0 errors.

## M9-R readiness

Ready.
