# M109-C report

Contract: a replica's append-only shortcut is sound for the current line
(`doc/contracts/status.md`: Safety / failover). The primary advances its max
seqno of updates and deletes (MSU) as Java does: for a delete, or an index
that updates a live document (`primary_advances_msu`,
`InternalEngine.java:1388-1391`). Each replication request carries the
primary's MSU, sampled when the write is marked applied, and the copy
advances its own to it before planning (`ReplicationOperation.java:187`,
`IndexShard.java:4575-4576`). On reachable states the carried MSU covers
every earlier write on the document (I1,
`replicated_write_msu_covers_earlier_writes`), and when it is below the
write's seqno the latest earlier write on the document is a delete, or
there is none and the document was not live at the line's start (I2,
`replicated_write_msu_below_seq_no`), as the Engine javadoc states
(`Engine.java:2670-2703`). So a copy that appends a write has applied every
earlier write on the document and holds no live copy of it
(`replica_append_only_has_no_gap`), and a copy that has applied a later
write on the document does not append the earlier one
(`replica_no_append_only_after_later_write`). The replica's stale check
reads the version map, else the Lucene document's seqno, the same
comparison as the restart replay (`replay_outcome_non_primary_plan`).
`a9_msu_witness` reaches each theorem's premises. FIDELITY_GAPS B3's replica
half is done; its free global `sys_advance_msu` remains. A9 item (a) is open
for M110 and M111. Next: M110.
