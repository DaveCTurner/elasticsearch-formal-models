# M29-R report

## Reviewed

- Boolean `resync_pending` shell replaced with real op stream from
  `starting_seq_no`..max (Java `PrimaryReplicaSyncer` / changes snapshot).
- Ack requires prior in-flight; complete blocked while remaining or in-flight.
- Batching / trimmedAboveSeqNo / auto_id_timestamp still abstracted.

## Ready for M30

Yes — peer-recovery file phase.
