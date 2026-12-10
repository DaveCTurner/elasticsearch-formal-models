# M100-C report

Contract: each copy has its own translog, and applying a write's operation
on a copy appends it there on every path Java does, in Java's order (Lucene,
translog, version map, processed), with concrete translog operations on the
primary and no-op paths too (`doc/contracts/status.md`: Translog,
Replica_Apply). A copy applies only the operation of a write whose live
replication operation targets it, once, under a permit, and starts its own
after-write action at the append's location; it answers success only once
that action has finished without failure, which under REQUEST means its
translog is synced over the operation. The free replica apply step is gone
(D46, D50). Under reachability alone, every copy an acked write targeted
finished its own after-write for the write, and holds the write's operation
at a synced location of its translog when the action was REQUEST, or was
removed from in-sync and stays out of it (`acked_write_durable_on_replicas`;
System, Safety / replica durability). A5 is closed (D51): the primary's
after-write location is A7, restarting a copy from its translog is A6, and
the other limits are in A8, B11, B14, B18, B19 and O6.
