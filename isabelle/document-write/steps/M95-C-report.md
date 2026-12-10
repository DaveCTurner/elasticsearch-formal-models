# M95-C report

Contract: the master relocates a serving, non-failed routing primary to a
fresh, unretired copy, and completes the relocation once that copy is the
acting primary, at the same term; failing or unassigning either end clears
the relocation, and failing the source takes the target with it. On the node
the acting primary, when it is the routing primary, the target is in-sync and
the tracker is in primary mode, queues a block on the shard's permits; only
this creates the relocation. The drain holds the block once no permit is
active and every write is finished; from then until the relocation ends no
write is accepted (`relocation_blocks_writes`). The handoff checks routing,
resync and tracker; its end makes the target the acting primary with the
source's primary context and fresh permits, and keeps the engine, history and
term, with the source's engine as the target's replica. Abort and failures
release the block or the delayed operations. `a4_relocation_witness` reaches a
relocated primary that serves the source's acked write and accepts a CAS on
it at the same term, and reaches the drained and handoff states
(`doc/contracts/status.md`: Operation_Permits, Replication_Tracker,
Relocation, Shard_Failure, System, Safety / relocation witness). A4 stays
OPEN: recovery and primary allocation (M96).
