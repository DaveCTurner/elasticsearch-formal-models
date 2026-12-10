# M101-C report

Contract: each copy has a durable store holding its last commit
(`doc/contracts/status.md`: Translog, System, Safety / crashes). The commit
is the flushed Lucene with the processed checkpoint, max seqno and max unsafe
auto-id timestamp, as `commitIndexWriter` writes them. A live copy's store
also has the synced part of its own translog; unsynced operations are never
durable, as Java's recovery reads only up to the fsynced checkpoint. The
flush syncs the whole translog and then commits; periodic syncs sync a live
copy's whole translog; the after-write sync syncs the primary's translog up
to its location (still free, A7). The acting primary, or any other live copy
the master assigned, can crash in any state. The crash leaves every copy's
durable store unchanged (`crash_keeps_durable_stores`) and resets the crashed
primary's in-memory state, ending it as acting primary
(`crash_resets_primary_node`). On reachable states a crashed copy never acts
again and its store does not change (`crashed_copy_inert`, `system_crashed_ok`).
Under ASYNC a write can be acked and then be absent from the crashed
primary's store, and a sync before the crash keeps it
(`a6_crash_durability_witness`). A6 stays open (D52): the primary's crash
still clears the write history (O19), restarting a crashed copy from its
store is M102 (O16), and acks across crashes are M103.
