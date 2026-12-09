# M46-R report

## Reviewed

- Matches InternalEngine: auto-id ops choose add vs update from
  mayHaveBeenIndexedBefore; retry always update; no auto-id ⇒ no optimize.
- Primary accept updates version map and auto-id clocks together.
- Durable commit userData for maxUnsafe deferred to M47.

## Ready for M47

Yes — Auto_Id durable commit userData.
