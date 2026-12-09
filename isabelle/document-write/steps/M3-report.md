# M3 report

## Built

- `Lucene.thy`: `lucene_store` with docs map, reader generation, flushed
  generation; `lucene_index` / `lucene_refresh` / `lucene_flush` /
  `lucene_disk_copy`; visibility helper; characterizing lemmas.

## Findings

- Docs map is immediately updated by `lucene_index`; refresh only advances the
  reader generation counter. EXTERNAL vs INTERNAL searcher scopes are M7’s
  façade over this abstraction — not collapsed here.
- Disk copy sets target reader generation to source flushed generation.

## Open questions / JAVA issues

- None.

## Build

MCP: `Lucene.thy` checked, 0 errors.

## M3-R readiness

Ready.
