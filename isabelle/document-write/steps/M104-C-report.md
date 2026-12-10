# M104-C report

Contract: a restart from a store of the copy's own line keeps the acked
writes whose operation the store holds, and T1 and T2 hold for them; under
REQUEST an acked write is on disk at every in-sync live replica it targeted
(`doc/contracts/status.md`: Safety / crashes; System stores and crashes). A
store is of its copy's own line when, since an empty-store recovery, only
that copy's primary engine has written it; a promotion's hand-over, a
relocation handoff and the start of recovery tracking take a copy off its
line. On reachable states, when a crashed copy of its own line restarts,
every write of the ack record whose operation is in its store becomes a
kept write and a realtime get on the restarted primary returns it or a
later kept write of its id (`restart_keeps_durable_acks`); an acked write
the store's commit shows has its operation in the store's translog
(`restart_keeps_committed_acks`). A kept write stays realtime-visible, or is
superseded by a later kept or accepted write of its id
(`kept_write_realtime_visible`), and once reads are allowed again a search
returns it unless such a later write exists (`kept_write_search_visible`),
until the engine ends. An in-sync, live replica other than the acting
primary that an acked write targeted has finished its after-write action,
and under REQUEST its durable store has the write's operation
(`acked_request_write_durable_in_replica_stores`), which its crash keeps
(`acked_request_write_survives_replica_crash`); under ASYNC the replica can
answer before the sync and lose the operation at its crash
(`a6_async_replica_loss_witness`). The restart witness shows a synced ack
kept, realtime-visible after the restart and search-visible after the
post-recovery refresh. Restarts from other stores keep nothing (O19, B9,
B10, B11); the primary's own REQUEST durability is A7's; O20, O21 and B8
stay open. A6 goes to its closure review.
