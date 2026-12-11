# M111-C report

Contract: the acting primary replicates each write to every started copy
(`doc/contracts/status.md`: Safety / failover). Four of Java's orders are
step premises (D63):
- a fail-shard or mark-stale completes only once the master has the copy
  neither in-sync nor initializing;
- both activations of primary mode need the tracker's in-sync set to hold
  the master's;
- the master starts the routing's primary only as a primary;
- a peer recovery starts only from a source at the routing's term.

On reachable states `system_started_copies_ok` (theory `Started_Copies`)
holds. A retired copy is in neither the master's in-sync set nor its
initializing copies (`retired_copy_never_started`). Started copies are
assigned. A recovering copy has a record only while the acting primary's
pending term is at least the routing's. In replica mode nothing is accepted,
replicated or acked (`replica_mode_writes_nothing`). In primary mode the
tracker tracks every started copy (`primary_tracks_started_copies`), so the
step that creates a write's replication operation targets every started
copy other than the acting primary
(`new_replication_targets_started_copies`).

The master's term check on fail-shard requests is not modelled (B13), so
the model allows more runs than Java. `a9_started_copies_witness` and
`a3_replication_witnesses` (4) reach the theorems' premises with a started
replica as the target. A9 is open for M112. Next: M112.
