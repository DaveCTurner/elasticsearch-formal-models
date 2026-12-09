# M91-C report

Contract: every EXTERNAL refresh of the primary's listeners records the
accepted writes as refreshed; post-recovery keeps the searcher; the primary's
own post-recovery refreshes then allows reads. T1 is characterized on reachable
states up to the next crash. A1 stays OPEN until crash survival is settled (A6).
