# M53 report

## Built

- New `Operation_Origin`: `operation_origin` datatype (PRIMARY / REPLICA /
  PEER_RECOVERY / LOCAL_TRANSLOG_RECOVERY / LOCAL_RESET);
  `origin_is_recovery` / `origin_is_from_translog` /
  `treat_document_failure_as_tragic` / `origin_may_throttle` /
  `origin_uses_non_primary_plan` + characterizing lemmas (incl. local
  translog recovery is recovery but not tragic).
- `pwr_origin` on `primary_write_request`; `ro_origin` on
  `replica_operation`; `replica_document_failure_is_tragic`.
- ROOT lists `Operation_Origin` after `Identifiers`.

## Build

MCP check: Operation_Origin, Primary_Write, Replica_Apply, Auto_Id,
Recovery, Primary_Promotion, System, Safety — 0 errors.

## M53-R readiness

Ready.
