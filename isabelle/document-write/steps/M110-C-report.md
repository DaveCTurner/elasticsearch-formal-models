# M110-C report

Contract: each copy of the acting primary's line shows the writes it
processed (`doc/contracts/status.md`: Safety / failover). A ghost set,
`sys_line_copies`, holds the copies of the line. It is set when a line
starts: at a takeover, the empty-store recovery, a restart from the store
or the primary's crash, it becomes the copies that processed nothing above
the new engine's max seqno, resolve every document as the new engine does
and cover its kept writes. A peer recovery adds its target and a relocation
handoff its source, since both copy the primary's engine. On reachable
states every engine and store is well formed (`system_engines_ok`) and the
line's base is below its writes (`system_line_base_ok`). Each copy of the
line resolves, realtime-gets and searches the latest line write it
processed on each document, and the restored version and kept writes
elsewhere (`system_line_copies_ok`). So it covers every accepted write it
processed (`line_copy_covers_processed_writes`), every acked write it
processed (`line_copy_covers_acked_writes`) and every write the line kept
(`line_copy_covers_kept_writes`). A copy that takes over is a copy of the
line it starts (`promoted_copy_in_new_line`). Java resyncs and rolls back
copies outside the set after a promotion (`IndexShard.java:4598-4612`,
`:768`), which the model does not (B9, B10). The witnesses reach every
theorem's premises, and a takeover that leaves out a copy that processed a
write the new primary did not (`a9_msu_witness` (4), `a4_failover_witness`
(3), `a9_line_copies_witness`). A9 is open for M111. Next: M111.
