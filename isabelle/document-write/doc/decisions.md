# Decisions

Index of modelling decisions. Newest first in the index; full text below.

| Id | Title | Settled |
| --- | --- | --- |
| D1 | No thin monolith (reject snapshots M1–M2 path) | M0 |
| D2 | One named component (or shared object) per milestone | M0 |
| D3 | No T1–T3 proofs until after system composition (M17) | M0 |
| D4 | Cluster_State = linearizable RMW register | M0 |
| D5 | Lucene = abstract flush / refresh / disk-copy only | M0 |
| D6 | Subject components faithful; ghost/history allowed | M0 |
| D7 | Java-close names even if long | M0 |
| D8 | Common datatypes only in shared theories | M0 |
| D9 | Elasticsearch pin `63c8c5e8a0cc` | M0 |

## D1 — No thin monolith

Snapshots proved headlines on a thin monolith in M1–M2 then paid to componentize.
Document-write does not. Prefer a comprehensive component set first (Project
preference 2026-12-09).

## D2 — One component per milestone

Prefer one inventory entry per milestone so reviews stay bounded and naming stays
tied to Java loci.

## D3 — Headlines after composition

Phase S proves component-characterizing theorems only. T3/T2/T1 are M18–M20.

## D4 — Cluster_State RMW

Global linearizable read-modify-write register; updates may fail or throw;
successes are reliable. Not a consensus re-proof.

## D5 — Abstract Lucene

Support flush, refresh, and disk-to-disk recovery copies only.

## D6 — Faithful subjects

Model Java effect order; ghosts/history OK for proofs (e.g. `acked`).

## D7 — Java-close names

e.g. `Live_Version_Map`, `plan_indexing_as_primary`.

## D8 — Shared theories

No duplicated `seq_no` / id types across components.

## D9 — Pin

`63c8c5e8a0cca33bcdb3b60e6a422e8783327666` recorded in README and JAVA_ISSUES.
Merge-base with `main` noted; inventory-path diffs vs base are minor.

## D10 — Phase G gap closure (M25–M43)

After F wrap-up, close modelling gaps for README T1–T3 across disruption:
System LTS; **PrimaryReplicaSyncer** and **peer-recovery** as real alphabets
(not abstract shells); shard failure; node failure; unassign; reassign; A3/A4/A13;
refine Predicates; strengthen T1–T3. Lucene segment/merge/doc-values remain out
of scope (D5). Store plan and README §8 list M25–M43.

## D11 — Phase H Java fidelity raise (M44–M71)

After G, the composed model is still too coarse for hunting nonobvious design
bugs. Phase H goes back piece by piece and raises fidelity to
`elasticsearch-main` (README pin). Milestones are invented from an
**independent audit** of write/recovery/refresh/engine code vs the model —
not only named examples. Capture includes: engine/replica planning
(`maxSeqNoOfUpdatesOrDeletes`, OpVsLucene strategies, LCP bitsets, Origins,
NoOps, VersionType); auto-ID / safe commits / public refresh / rare paths;
and **fine-grained multi-thread shared-state interleavings**
(`ReplicationTracker` primaryMode/handoff/pendingInSync waits;
`pendingPrimaryTerm` vs `operationPrimaryTerm`; operation permits;
`ReplicationOperation` pendingActions; replica-permit side effects).
**Prefer faithfulness over thin abstractions.** Model shared-state updates at
that interleaving grain for bug hunting (safety interleavings, not liveness).
Lucene segments still out of scope except minimal commit userData hooks.
Store plan and README §8 list M44–M71; audit in store
`internal/document-write-phase-h-fidelity-audit.md`.

## D12 — Shared-state interleavings at Java grain

When raising fidelity, do not collapse concurrent tracker/term/permit updates
into a single coarse step if Java exposes distinct shared-state mutations that
interleave (e.g. `updateFromMaster` during handoff; `markAllocationIdAsInSync`
wait vs `updateLocalCheckpoint` notify; pending vs operation primary term
during `bumpPrimaryTerm`). Prefer an alphabet of fine-grained steps that can
interleave in the System LTS.
