# M58 report

## Built

- New `Version_Type`: `doc_version`; MATCH_ANY / MATCH_DELETED / NOT_FOUND;
  `Version_internal` / `Version_external` / `Version_external_gte`;
  `is_version_conflict_for_writes` / `update_version` /
  `validate_version_for_writes` + characterizing lemmas.
- `Live_Version_Map`: `lvv_doc_version` on index/delete entries.
- `Primary_Write`: `pwr_version_type` / `pwr_version`; ifSeqNo then VersionType
  OCC (`primary_if_seq_ok` ∧ `primary_version_ok`); accept stores
  `update_version`; MATCH_ANY reduces to ifSeqNo; MATCH_DELETED rejects live
  index.
- `Replica_Apply`: `ro_doc_version` carried into live map.
- `Safety` T3/match lemmas include version OCC conjunct.

## Build

MCP: Version_Type, Live_Version_Map, Primary_Write, Replica_Apply, Recovery,
System, Safety — 0 errors.

## M58-R readiness

Ready.
