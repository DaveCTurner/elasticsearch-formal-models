# M27-R report

## Reviewed

- Same-id primary writes gated by held lock; acquire excludes already-held ids.
- Still one held set (not per-thread bags); sufficient for A5 at System boundary.
- Concurrent same-id exclusion is via step precondition, not timed mutex.

## Ready for M28

Yes — fillSeqNoGaps fidelity in Primary_Promotion.
