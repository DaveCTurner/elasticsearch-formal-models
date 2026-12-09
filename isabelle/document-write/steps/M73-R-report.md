# M73-R report

Matches Java AsyncAfterWriteAction: REQUEST waits for after-write completion
before client response; ASYNC may respond without sync. No post-state
filters — ack_ok is a state predicate preserved under the LTS.

Ready for M73-C.
