# Java issues found or suspected while modelling

Entries here are places where Elasticsearch document-write / refresh / get /
seqno code may break a safety property the Isabelle proofs target. Workflow:
[CONVENTIONS.md](CONVENTIONS.md) §4. Proofs assume every entry below is fixed;
the model encodes the fixed behaviour.

| Id | Title | Status | Model assumption | Property affected |
| --- | --- | --- | --- | --- |
| [JAVA-1](#java-1-msu-javadoc-overstates-a-later-operations-msu) | MSU javadoc overstates a later operation's MSU | candidate (documentation only) | none | none: the javadoc's conclusion holds (M109) |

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

## JAVA-1: MSU javadoc overstates a later operation's MSU

**Status:** candidate (documentation only).

**Property:** none. The javadoc's conclusion, that a receiving shard does not
take the append-only path for O after applying a later operation O' on the
same document, holds; M109 proves it
(`replica_no_append_only_after_later_write`).

**Trace:** the javadoc says that if O' with `seqNo(O') > seqNo(O)` and
`docId(O') = docID(O)` is processed before O, "MSU(O') is at least
seqno(O')". On document x, the primary runs index 5, delete 6, index 7.
Index 7 finds x deleted, so `processNormally` plans `addDocument`,
`toAppend` is true and the MSU is not advanced: MSU(index 7) is 6. So
MSU(O') can be below seqno(O'). The chain should read
`MSU >= MSU(O') >= seqNo(O) > LCP`: by I1 no operation on x has a seqno
above MSU(O') and below seqNo(O'), and O is an operation on x below
seqNo(O'), so `seqNo(O) <= MSU(O')`.

**Location:** `Engine.getMaxSeqNoOfUpdatesOrDeletes` javadoc
(`Engine.java:2683-2687`); the rule is `InternalEngine.java:1388-1391` with
`processNormally` at `:2377-2393`.

**Proposed fix:** reword the sentence to argue from I1, as the next
paragraph of the same javadoc does.

**Assumption:** none.
