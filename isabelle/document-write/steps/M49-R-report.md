# M49-R report

## Reviewed

- Models Store.trimUnsafeCommits effect as dropping commits after the safe
  point; findSafeIndexCommit empty when oldest fallback is still unsafe.
- Recovery starting seqno wiring still M50.

## Ready for M50

Yes — safe commit in recovery start seqno.
