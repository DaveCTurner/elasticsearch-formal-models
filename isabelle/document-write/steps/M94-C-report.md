# M94-C report

Contract: the master promotes a serving, non-failed, non-retired copy that is
in-sync in its view when the routing has no primary, and bumps the routing
term. A copy takes over when the routing makes it primary with a term above
the shard's pending term: its replica engine, which now holds the documents
of the ops it applied, becomes the primary engine; the tracker becomes its
replica-mode tracker; the write history restarts. One blocked step bumps the
operation term to the routing term, activates primary mode with the engine's
processed checkpoint, fills gaps on the engine and starts the resync from
GCP + 1 to the engine's max. The operation term rises only there. The
replication group skips the acting primary. `a4_failover_witness` reaches a
promoted copy that serves the old primary's acked write and accepts a CAS on
it at the new term (`doc/contracts/status.md`: Replica_Apply,
Replication_Tracker, Primary_Promotion, Shard_Failure, System, Safety /
failover witness). A4 stays OPEN: relocation (M95), recovery and primary
allocation (M96).
