# M112-C report

Contract: no acked write is lost across a failover by a copy of the line, a
recovery or a relocation (`doc/contracts/status.md`: Safety / failover). On
reachable states `acked_copies_ok` (theory `Acked_Copies`) holds: each
write's replication operation targets every started copy and every tracked
initializing copy other than the routing's primary, all without the acting
primary, unless that copy has processed the write, and each of those copies
has processed every acked write (`acked_write_on_started_copies`,
`acked_write_on_tracked_copies`). A takeover by a started copy of the line
keeps every acked and kept write as a kept write
(`takeover_keeps_acked_writes`). A realtime get on the new primary returns
each of them or a later kept write of its id
(`takeover_acked_writes_visible`), and a search does once it has refreshed
(`kept_write_search_visible`). A relocation handoff keeps every acked write
acked, with T2 on the target (`relocation_keeps_acked_writes`). No step
premise was added. `a4_failover_witness` (4) and (5) reach the takeover's
premises with an acked write and find it by search after the new primary's
refresh. A9 is closed with its limits in B2, B9, B10, B12, B13, B18 and A10
(D64); O4 is resolved, O3 is M113's and O12 moves to B13. Next: M113, then
A10.
