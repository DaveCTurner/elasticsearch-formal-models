# M98-C report

Contract: the shard grants a primary operation permit at once only in
primary mode, and a primary write needs primary mode as well as an active
permit and the doc lock. Under reachability alone, every step that raises
the active permit count ends in primary mode unless it is another copy's
replica permit. A step that leaves primary mode gives the shard fresh
permits, so no permit granted in primary mode outlives it. While the
master's in-sync set is empty, which holds until the master starts the
first copy, the node is not in primary mode and has no promotion,
relocation, replication operation, accepted write or acked write. So a
store recovery discards nothing, and every takeover except a hand-over to a
promoted copy keeps the accepted and acked writes (`doc/contracts/status.md`:
System). Every non-vacuity witness that writes creates the index first, so
the T3 witnesses need a positive term (Safety / index creation witnesses).
A4 stays OPEN: failure and promotion are two steps with the term rising at
the promotion (O5, M99), and existing-store allocation waits for A6 (O16).
The other copies' replica permits still share the acting primary's counter
(A9, A10).
