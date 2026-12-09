# M92-C report

Contract: the locked primary write uses the operation primary term; OCC and
the assigned version read the resolved current version (version map, else
Lucene doc values); receipts carry seqno, term and version; a crash records the
versions it restores. T3 is characterized on reachable states up to the next
crash (`doc/contracts/status.md`, Safety / T3). A2 stays OPEN until the
cross-crash (seqno, term) reuse is settled (A6).
