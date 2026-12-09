# M61 report

## Built

- New `Retention_Leases`: `retention_lease` / `retention_leases`;
  add / renew (monotone retaining seqno) / remove; minimum retaining seqno.
- `soft_deletes_policy` with GCP, safe-commit LCP, retention ops, lock count,
  peer-recovery flag; `compute_min_seq_no_to_retain` /
  `get_min_retained_seq_no` (lock blocks advance; unlocked monotone max).
- Characterizing lemmas for lock, renew, safe-commit reject-backward,
  peer-recovery bound by safe-commit LCP.

## Build

MCP: Retention_Leases checked.

## M61-R readiness

Ready.
