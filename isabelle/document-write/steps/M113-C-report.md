# M113-C report

Contract: an acked write is on every sampled copy the master still lists
in-sync (`doc/contracts/status.md`: Safety / ack and replication group).
Since M113 a completed fail-shard or mark-stale retires the copy and leaves
the primary's tracker; the primary drops the copy when it applies the
master's routing (`sys_tracker_update_from_master`), which refuses no
retired id, as Java's `updateFromMaster` does
(`ReplicationTracker.java:1172-1180`). `system_replication_ok` no longer
says the tracker's in-sync set holds no retired copy;
`acked_write_on_in_sync_copies` and the REQUEST replica-store theorems read
the master's in-sync set, with `retired_copy_never_started` excluding
retired copies. `a3_replication_witnesses` (3) reaches an acked write whose
removed copy is out of the master's in-sync set and still in the tracker's,
and (5) the routing update that drops it. O3 is resolved (D65); the other
retired-id refusals are O27 (B14, B17). Next: A10.
