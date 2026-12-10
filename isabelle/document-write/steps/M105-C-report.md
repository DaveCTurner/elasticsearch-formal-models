# M105-C report

Contract: on every reachable state a crashed copy can come back from its
store, and A6 is closed (`doc/contracts/status.md`: Safety / crashes). Every
translog of the primary engine, of a replica engine and of a store holds
finitely many operations (`system_translogs_finite`), so every store's
replay set is finite (`reachable_store_replay_finite`) and the restart needs
only its own guards (`reachable_restart_enabled`; O21 resolved). With no
routing primary, no started copy and no acting primary, the master can
allocate a crashed in-sync copy as primary from its store and the copy
restarts in the next step (`crashed_in_sync_copy_restarts`); when the copy
is of its own line, that restart keeps every write of the ack record whose
operation its store holds, and a realtime get returns it or a later kept
write of its id (`crashed_copy_restart_keeps_acks`). With M101 to M104 this
gives A6's fill and required semantics on reachable states for stores of
the copy's own line: crashes at any time reset one node's memory and keep
durable stores; unsynced ASYNC acks are lost; the ack record and history
survive; writes after a crash use a higher term; T3 holds over the history;
T1 and T2 hold across restarts for the acks the store keeps; REQUEST keeps
an acked write on in-sync replicas through their crash. A6 is CLOSED (D57;
O22 for a second look). The primary's own REQUEST durability is A7's;
restarts of other stores are B9, B10 and B11 (O19); acks across a failover
are A9's (O4); O20 is B19's and B8 stays open. Next: A7.
