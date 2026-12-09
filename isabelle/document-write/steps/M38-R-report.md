# M38-R report

## Reviewed

- Crash loses non-durable primary state (version map cleared; LCP at persisted
  checkpoint from baseline).
- Capture snapshots flushed Lucene reader gen + baseline translog frontier +
  primary persisted LCP; top-level translog remains abstracted in System.
- Ack / listeners / recovery fields unchanged by crash step (no silent ack).

## Ready for M39

Yes — A13 stale Cluster_State / failed-late RMW.
