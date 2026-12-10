# M99-C report

Contract: the master fails a copy and, when the copy is the active primary,
promotes a started copy in its in-sync set in the same routing change, if
there is one, and raises the routing term in that change whether or not it
promotes. An initializing primary's failure keeps the term, and no change
raises it by more than one. A departed node's copies fail one at a time in
one change, and the promoted copy is still started at the end of it. Under
reachability alone, a started copy exists only while the routing's primary
is started, and a relocation target is neither started nor failed until the
relocation completes (`doc/contracts/status.md`: Shard_Failure, System). The
separate promotion step is gone, and the unassign step takes only a copy
other than the routing's primary (D48). The failover witness fails p and
promotes r in one step (Safety / failover witness). A4 is closed (D49): its
remaining limits are existing-store allocation (A6, O16), recovery's limits
(B11, B17) and acks across failover (A9, A6; O4).
