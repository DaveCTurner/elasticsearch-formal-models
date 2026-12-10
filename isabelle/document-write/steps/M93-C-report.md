# M93-C report

Contract: a replication operation keeps one state per sampled copy and may ack
only when the primary applied, no copy is pending and no master refusal
failed it. System runs one operation per accepted write, sampled from the
tracker's in-sync set and the routing view at primary completion; a replica
success applies the write's own op on that copy's engine; a completed
fail-shard or mark-stale removes the copy from in-sync and retires its id,
and no tracker step re-adds a retired id. The ack is a per-write event. On
reachable states every acked write's sampled copies applied it or were
removed (`doc/contracts/status.md`: Replication_Operation, Replica_Apply,
Replication_Tracker, System, Safety / ack and replication group). A3 closed
(D21); the later-in-sync extension is B11/B12.
