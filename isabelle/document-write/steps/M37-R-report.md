# M37-R report

## Reviewed

- Delay/reorder/duplicate/drop via bag ops; messages opaque (not yet typed by
  replication vs recovery).
- Ack still gated by `replication_may_ack`; bag steps do not flip ack.

## Ready for M38

Yes — A4 crash / durability.
