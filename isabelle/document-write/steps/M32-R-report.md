# M32-R report

## Reviewed

- Drain requires blocked + zero inflight (Java blockOperations).
- Handoff start records target; complete clears primary mode; abort restores
  refreshed. Tracker primary-context payload still abstract (flags + target).

## Ready for M33

Yes — shard failure.
