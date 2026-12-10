# M96-C report

Contract: the master initializes a replica with a fresh, unretired id while
its routing primary is serving and not failed, and relocation targets are
fresh too; failing or unassigning the routing primary takes its initializing
replicas with it. The acting primary applies the master's in-sync set and
initializing copies to its tracker. A recovery starts once per target id
from the acting primary that is the routing primary, when its tracker knows
the target and a permit is available. Tracking makes the target a
replication target and copies the primary engine into the target's engine.
The mark runs `begin_mark_allocation_in_sync` with the target engine's
processed checkpoint, at once or pending. Finalize needs the target in-sync,
a primary relocation is done only once the target is the acting primary, and
the master starts an initializing copy only once its recovery is done. A
running recovery can fail at any time; this interrupts its pending mark and
keeps its phase. The relocation block needs the target's recovery finalized
from this source, and the master's completion needs it done. Under
reachability alone, a replica or relocation target is in-sync or pending in
the tracker, in-sync or primary in the routing, or the acting primary only
after its recovery's mark (`peer_copy_in_sync_only_after_recovery`). Every
in-sync copy other than the acting primary is in each new write's group.
`a4_recovery_witness` runs a replica through every phase, and the relocation
witness shows a tracked target whose engine holds an acked write
(`doc/contracts/status.md`: Operation_Permits, Replication_Tracker,
Recovery, Shard_Failure, System, Safety / ack, recovery, failover and
relocation witnesses). A4 stays OPEN: primary allocation with a term bump
and store recovery (M97).
