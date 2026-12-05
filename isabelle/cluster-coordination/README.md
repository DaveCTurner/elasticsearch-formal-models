# Cluster coordination working model

The `Elasticsearch_Cluster_Coordination` session covers cluster coordination and client
linearizability. See the [shared Isabelle guide](../CLAUDE.md) for theory development through
the jEdit MCP server and verification in jEdit.

`Java/Model` gives each started node a set of data paths. A call that writes the persisted state of
a master-eligible node is made of steps, as `Writer.commit` is: `Java_Prepare_Write` starts it,
`Java_Write_Path` writes one active path (in any order), and `Java_Finish_Write` returns the call
once every active path holds what it was writing. If the commit fails part way then `Java_Fail_Write`
marks the writer as failed, and it then writes nothing until the node restarts. The model assumes a
change to Elasticsearch for this, which the comment at `java_call` in `Java/Model` describes: today
the writer is replaced by a new one, which hides what the failed write left. A node whose write is
pending does nothing else, apart from failing and restarting, and a node whose write has failed goes
on with the calls that do not write. A restart (`Java_Restart node role paths`) is possible at any time,
whatever the node was doing: it drops any write in progress, reads the paths that it is given, keeps
the best copy (`restart_read`) and writes it back to every one of them, so the set of paths can
change at a restart. It also catches the current term up to the greatest that any path holds, where
Elasticsearch today throws a `CorruptStateException` (a change to `loadBestOnDiskState`, described at
`restart_read`). A copy may be ahead of the node's acknowledged disk if a write of the node could have
left it: a vote, the acceptance of a sent publish request, the application of a sent commit, or
bootstrapping (`ahead_ok`). The accepted publication may be of a term before the node's current term: in the abstract model,
accepting and responding to a publication are separate steps (`accept` and `respond` in
`Abstract/State`), because a write can reach the disk without anyone seeing it, and be read back
after the node has moved on to a later term. The abstract node then catches up with it (`catch_up_via` and
`catch_up_commit` in `Java/Simulation/Disk`). `Java/Simulation/Disk` and `Java/Refinement` simulate all
of these, under the path contract in `Java/Model` (`restart_paths_ok`).

The model's order of copies (`disk_rank`) does not include the current term, which the restart
raises to the greatest on any path, and prefers a committed copy among copies that tie on position.
That does not match `ON_DISK_STATE_ORDER` in Elasticsearch today, which compares the current term
and keeps the first path among ties (see the comment at `disk_rank` in `Java/Base`).

For `node_linkD`, append new conjuncts so existing positional references such as
`node_linkD(10)` still refer to the same facts. Splitting a link proof into
`persisted_link` and `transient_link` can help keep automation bounded.
