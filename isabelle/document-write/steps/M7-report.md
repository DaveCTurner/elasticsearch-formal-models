# M7 report

## Built

- `Engine_Searcher.thy`: `Searcher_external` / `Searcher_internal`; dual
  generation cursors over `lucene_store`; ghost `esh_last_change_gen` for
  refresh-set visibility; EXTERNAL/INTERNAL refresh; characterizing lemmas
  (scopes advance separately; EXTERNAL exposes pre-refresh ops; INTERNAL
  refresh does not advance EXTERNAL).

## Findings

- Abstract Lucene updates the docs map immediately; history ghost is required
  so EXTERNAL ≠ “whatever is in the map”.
- EXTERNAL refresh advances both generations (matches InternalEngine warming
  both managers on external refresh).

## Open questions / JAVA issues

- None.

## Build

MCP: Engine_Searcher checked, 0 errors (session bulk after save).

## M7-R readiness

Ready.
