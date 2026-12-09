# M2-C report

## Contracts status

Created `doc/contracts/status.md` with Cluster_State as first shared-object
entry. Cut points: success delivers new value; fail/throw preserve prior;
callers must not assume consensus internals.

## Boundary proposals

- Keep register value opaque; routing/primary-term structure arrives when a
  consumer needs it (not a new Cluster_State milestone).

## Ready for M3

Yes — abstract Lucene next.
