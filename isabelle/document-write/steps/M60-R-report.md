# M60-R report

Reviewed against `Translog.Durability` and
`TransportWriteAction.AsyncAfterWriteAction` (pendingOps for REQUEST sync +
refresh). No silent ASYNC=synced assumption: respond allowed without sync
when ASYNC.

Ready for M60-C.
