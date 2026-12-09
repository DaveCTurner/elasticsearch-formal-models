# M0 report

## Built

- Pinned elasticsearch `63c8c5e8a0cca33bcdb3b60e6a422e8783327666` (2026-12-09
  14:55 +0000 / Europe/London 14:55) in README + JAVA_ISSUES; noted merge-base
  `51aba69b5773…` and minor inventory-path diffs vs `main`.
- Session `Elasticsearch_Document_Write`: `ROOT`, empty `Identifiers.thy`,
  CLAUDE.md; docs README/DESIGN/CONVENTIONS/TRACEABILITY/JAVA_ISSUES;
  `steps/{README,COMMON,M0,M0-java-notes}`, `doc/{decisions,questions-for-maintainer,open-decisions}`.
- Decisions D1–D9 (no monolith; one component/M; headlines after composition;
  Cluster_State RMW; abstract Lucene; faithful subjects; Java-close names;
  shared theories; pin).
- Inventory Java notes for all planned components at the pin.

## Findings M1 should use

- OCC is primary-only and runs **before** seqno assign (`planIndexingAsPrimary*`).
- Ack ≠ EXTERNAL visibility unless `PostWriteRefresh` / refresh policy says so.
- INTERNAL vs EXTERNAL are distinct (`Engine.SearcherScope`); Lucene abstraction
  should not collapse them — Engine_Searcher (M7) owns the façade.
- Refresh listeners gated until post-recovery; relocation forces refreshes.
- Cluster_State in this model is the RMW register interface only.

## Open questions / JAVA issues

- None opened at M0.

## Build

```
cd isabelle/document-write && isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .
```

## M0-R readiness

Ready for M0-R: docs + pin + notes + green build; no component proofs yet.
