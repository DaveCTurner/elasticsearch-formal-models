# M108-C report

Contract: at a takeover the new primary reads its own engine and keeps the
writes that engine covers (`doc/contracts/status.md`: Safety / failover;
Safety / restart, kept writes). `system_hand_over_primary` replaces the
listeners with the promoted copy's own: a searcher over its Lucene store,
reads allowed and no listener waiting, that shows nothing until the next
external refresh (`takeover_reads_promoted_engine`). Before this, the new
primary searched the deposed primary's Lucene. The new engine's kept writes
are the history writes the promoted engine covers: its realtime get and
Lucene show the write or a later history write of its id, at a seqno at or
below its maximum (`takeover_kept_writes`). A realtime get on the new
primary returns each of them or a later kept write
(`takeover_keeps_covered_writes`). Kept writes, from a restart or a
takeover, are search-visible once the acting searcher has run an external
refresh (`system_kept_search_ok`, `kept_write_search_visible`).
`a4_failover_witness` shows an acked write kept by a takeover. FIDELITY_GAPS
A9 item (b) is fixed; item (a), which acked writes the promoted engine
covers, is open for M109 and M110 under D60's scope (takeovers by copies that
need no rollback). Next: M109.
