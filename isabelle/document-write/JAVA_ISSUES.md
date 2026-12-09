# Java issues found or suspected while modelling

Entries here are places where Elasticsearch document-write / refresh / get /
seqno code may break a safety property the Isabelle proofs target. Workflow:
[CONVENTIONS.md](CONVENTIONS.md) §4. Proofs assume every entry below is fixed;
the model encodes the fixed behaviour.

| Id | Title | Status | Model assumption | Property affected |
| --- | --- | --- | --- | --- |
| *(none yet)* | | | | |

Elasticsearch commit examined: `63c8c5e8a0cca33bcdb3b60e6a422e8783327666`
(2026-12-09 14:55:45 +0000 / Europe/London 14:55, branch
`2026/12/09/create-snapshot-retry-stale-repository` at pin time). Relative to
merge-base with `main` (`51aba69b57731330787e16b9ee7cf2415ef61596`), only
minor diffs under inventory paths (`BulkShardRequest`, recovery throttling
settings) — core engine/seqno/get/refresh/replication sources match that base
for modelling purposes. Read with
`git -C /Users/davidturner/src/elasticsearch-main show 63c8c5e8a0cc:<path>`.

## Status values

- **candidate**: suspected from reading, no confirmed upstream issue yet.
- **confirmed**: maintainer or upstream agrees.
- **not an issue**: investigated and discharged.
- **modelled**: fixed behaviour is in the model under a stated assumption.

## Template for a new entry

```
## JAVA-N: short title

**Status:** candidate | confirmed | …

**Property:** which headline or component theorem is threatened.

**Trace:** how an execution breaks it (steps).

**Location:** class.method and pinned-commit line refs.

**Proposed fix:** what the Java should do / what the model assumes.

**Assumption:** A* if any.
```
