# M97-C report

Contract: when the routing has no primary, no active copy and an empty
in-sync set, the master allocates a fresh, unretired id as an initializing
primary and raises the routing term by one. The node takes over from that
copy only by recovering it from the empty store: a new shard at the routing
term with an empty engine and durable store, a replica-mode tracker at GCP
`NO_OPS_PERFORMED`, fresh permits, no promotion or relocation, listeners off
and an empty write history. The master starts the copy once the node holds
it and has run the post-recovery, which makes it active and in-sync in the
master's view. The node activates primary mode only for the started routing
primary at the routing term with no promotion, and promotes only a started
copy. Failing or unassigning a copy keeps every other in-sync id and keeps
the whole set when it would become empty or when the copy is the only active
primary. Under reachability alone the shard's pending and promotion terms
are at most the routing term, the operation term never decreases, active
copies are in-sync, and once any copy has been active the in-sync set is
never empty again, so every later new primary is an active in-sync copy at a
higher term or the relocation target (`doc/contracts/status.md`:
Shard_Failure, System, Safety / index creation witnesses). Witnesses create
the index from the initial state, replace a primary that failed while
initializing with a second empty-store allocation, and fail the last started
copy. A4 stays OPEN: a store-recovered copy can ack before it is started
(O14, M98), failure and promotion are two steps with the term rising at the
promotion (O5, M99), and existing-store allocation waits for A6 (O16).
Since D46 the model follows Java where they differ, and O5 and O14 are
resolved toward Java within A4.
