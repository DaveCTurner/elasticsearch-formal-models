# Document-write model: design

How the Isabelle model is built. Goals, definitions, headline sketches,
assumptions and milestones: [README.md](README.md). Naming and fidelity:
[CONVENTIONS.md](CONVENTIONS.md). This document describes the **end state**;
build order is README §8.

## 1. Rules for the model

1. **Theories are production components (or shared infrastructure), not
   features.** Names are fixed in CONVENTIONS §2. No theory named after a
   milestone or a theorem family.
2. **Types are refined in place** — never wrap “simple” and “full” versions.
3. **Refine in place.** Theorem **shapes** for T1–T3 are frozen at M1 (README);
   proofs land only after system composition (M18–M20). Git tags record
   intermediates. Theories must read as if written in one go when a milestone
   closes.

**Correction vs snapshots:** do not build a thin monolith that proves headlines
early. Component-characterizing theorems come first; one component per
milestone.

## 2. Modeling conventions

### 2.1 `Cluster_State`

A single global **linearizable read-modify-write register** holding cluster
state (routing, primary terms, allocation ids, …).

- Successful RMW is **reliable**.  
- Updates **may fail** (no change).  
- Some modify-step implementations **may throw** (register unchanged unless
  success was already established).  
- Not a re-proof of election/publication (`isabelle/cluster-coordination`).

### 2.2 `Lucene`

Maximally abstract, supporting only:

- **flush** — durable baseline for recovery,  
- **refresh** — new reader/searcher generation,  
- **disk-to-disk copy** — recovery.

No segment/merge/doc-values fidelity. Subject components call this interface.

### 2.3 Subject components

Faithful to Java effect order and atomicity. Ghost/history variables allowed
(e.g. `acked`, in-flight records) without replacing faithful steps.

### 2.4 Naming and sharing

Java-close names. Common structures only in shared theories (CONVENTIONS §2).

## 3. Composition and step granularity

- **Shared objects:** `Cluster_State`, `Lucene`, and other shared stores
  (translog, version map, …) exposed as interfaces.  
- **Actors:** primary/replica/recovery sessions; client requests as in-flight
  records with program counters.  
- **One shared-object effect per step** when another actor could interleave;
  process-internal phases are positions on a record.  
- **Asynchrony** = interleaving; small message sets only for real RPC
  (replication, recovery, resync).  
- Shells for promotion/recovery/relocation expose fault-capable alphabets in S
  (M14–M16); F expands behaviour.

## 4. Theorem policy

| Phase | Prove |
| --- | --- |
| S (M2–M16) | Theorems that characterize **that** component / shared object |
| M17 | System composition / rely discharge — **not** T1–T3 |
| U (M18–M20) | T3, then T2, then T1 |
| F (M21–M24) | Keep T1–T3 under disruptions; fault pass; wrap-up at M24 |
| G (M25–M43) | System LTS; PrimaryReplicaSyncer + peer-recovery (not shells); shard/node failure; unassign/reassign; A3/A4/A13; Predicates; T1–T3 across disruption. **No Lucene segments.** |
| H (M44–M71) | Java fidelity from independent audit: engine gaps (`maxSeqNoOfUpdatesOrDeletes`, OpVsLucene, LCP bitsets, Origins, NoOps, VersionType, …); auto-ID / safe-commit / public refresh; **fine-grained multi-thread shared-state interleavings** (ReplicationTracker modes/waits, dual primary terms, permits, pendingActions). **Faithfulness over thin abstractions.** Lucene segments still out of scope except minimal commit userData hooks. |

## 5. Java spine (subject path)

```
TransportShardBulkAction
  → IndexShard.apply*OnPrimary → InternalEngine.index/delete
      (OCC plan → seqno → Lucene + translog + version map → LCP)
  → ReplicationOperation → TransportWriteAction.AsyncAfterWriteAction
      (syncAfterWrite? + PostWriteRefresh)
```

Get: `TransportGetAction` → `ShardGetService` → `InternalEngine.get` /
`getFromTranslog`.  
Recovery / relocation: `RecoverySourceHandler` / `RecoveryTarget` /
`IndexShard.postRecovery` / `relocated`.

Detail: [steps/M0-java-notes.md](steps/M0-java-notes.md), store code map cited
in README.

## 6. Oracles (non-normative)

- `data/tla/replication.tla` — replication / GCP / promotion intuition.  
- `ReplicaEngine/tla` — single-doc Lucene op ordering intuition.  
- `isabelle/cluster-coordination` — process style; optional behind `Cluster_State`.
