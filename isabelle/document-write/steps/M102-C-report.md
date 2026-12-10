# M102-C report

Contract: a crashed copy comes back only by a restart from its own store
(`doc/contracts/status.md`: System primary allocation, stores and crashes;
Safety / crashes). With no routing primary and no active copy, the master
allocates an in-sync id as primary under the same id and raises the term, as
`PrimaryShardAllocator` does for an EXISTING_STORE primary
(`existing_store_primary_enabled`). That copy, crashed and with no copy
acting as primary, restarts as `StoreRecovery.internalRecoverFromStore` does:
the engine opens on the commit with the translog's synced operations in a new
generation, replays each operation above the commit's local checkpoint once
with origin LOCAL_TRANSLOG_RECOVERY through the non-primary plan, flushes
into the store and fills the seqno gaps, and the copy acts as primary of a
new shard at the routing term. On reachable states every step that brings a
crashed copy back is that restart, and afterwards every operation in the
store is processed and a document no replayed operation names is the
commit's (`restart_replays_store`, `crashed_copy_inert`). A promotion closes
the acting primary it replaces, keeping its commit and synced translog
(`crash_keeps_durable_stores`), and the master starts a primary only from a
shard created at the routing term. With no acting primary nothing is pending
(`system_idle_ok`), so the restart discards no write. A write acked and
synced before the primary's crash is visible to a realtime get after the
restart, and the restarted primary accepts writes at a higher term
(`a6_restart_witness`). A6 stays open (D52, D53): the primary's crash still
clears the write history (O19), so acks across crashes and T1–T3 there are
M103; the restart's global checkpoint (O20) and the finite replay set (O21)
are open.
