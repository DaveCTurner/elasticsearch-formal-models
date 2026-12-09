# M91 report — FIDELITY_GAPS A1 (T1 half; A1 stays OPEN)

## Built

- Refresh event: `sys_refreshed_writes` becomes the accepted writes whenever a
  step runs an EXTERNAL refresh on the primary's listeners: public refresh when
  allowed, forced refresh at the listener cap, IMMEDIATE post-write refresh,
  primary post-recovery. Crash clears it.
- `sys_recovery_post_recovery` enables the existing listeners instead of
  replacing them; `sys_primary_post_recovery` refreshes then allows reads
  (`IndexShard.java:2182-2215`).
- Reachable invariant `system_search_receipts_ok` (induction over every step,
  using `system_write_receipts_ok` for fresh seqnos): the listener searcher's
  latest doc for each accepted write's id is that write's result unless
  superseded, with change generation ≤ reader generation; external generation
  ≤ reader generation; refreshed ⊆ accepted; each refreshed write is
  EXTERNAL-visible with its result unless superseded.
- Reachable invariant `system_refreshed_allowed`: a non-empty refreshed set
  implies the primary's reads are allowed.
- T1 in `Safety`: `refreshed_search_visible_on_reachable`,
  `acked_refreshed_search_visible_on_reachable`, corollary
  `acked_refreshed_index_search_visible_on_reachable` (`system_search_visible`),
  non-vacuity `acked_refreshed_write_reachable`. `acked_write_witness`
  generalises the T2 witness. Removed `system_acked_refreshed_indexed` and every
  lemma built on it.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors.
