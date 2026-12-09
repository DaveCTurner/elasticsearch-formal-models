# M69 report

## Built

- New `Replica_Permit_Effects`: acquire replica permit then term check,
  `update_global_checkpoint_on_replica`, `advance_msu_from_primary` before
  engine apply; delayed/stale/closed outcomes.
- Lemmas: stale rejects without GCP/MSU effects; acquired advances both;
  delayed leaves GCP; acquired implies term ok.

## Build

MCP: Replica_Permit_Effects checked.

## M69-R readiness

Ready.
