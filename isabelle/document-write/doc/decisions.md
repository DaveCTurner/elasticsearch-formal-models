# Decisions

Index of modelling decisions. Newest first in the index; full text below.

| Id | Title | Settled |
| --- | --- | --- |
| D21 | A3 closed after M93; copies that join in-sync later move to B11/B12 | after M93 (agent, D16) |
| D20 | One replica engine per allocation id | M93 (agent, D16) |
| D19 | Allocation ids are never reused; failed copies retire | M93 (agent, D16) |
| D18 | One replication operation per write, one state per copy | M93 (agent, D16) |
| D17 | A2 closed after M92; cross-crash (seqno, term) reuse moves to A6 | after M92 |
| D16 | Unattended mode: agent decides, logs here and in JAVA_ISSUES | after M92 |
| D15 | Crash semantics required for A6 | after M91 |
| D14 | A1 closed after M91; crash survival moves to A6 | after M91 |
| D13 | Gap-closure bar for FIDELITY_GAPS | M90 |
| D12 | Shared-state interleavings at Java grain | M44 |
| D11 | Phase H Java fidelity raise (M44–M71) | M44 |
| D10 | Phase G gap closure (M25–M43) | M25 |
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

## D13 — Gap-closure bar for FIDELITY_GAPS

(David, 2026-12-09.) A gap in [FIDELITY_GAPS.md](../FIDELITY_GAPS.md) may be
marked closed only after its key theorem statements are quoted and checked:

1. no premise assumes the conclusion;
2. `system_reachable` carries real inductive content where claimed;
3. the ack / OCC criterion matches the gap's wording under reachability alone.

Otherwise the gap stays open with the reason recorded. An *Attempted* note
never closes a gap. Work the gaps strictly in document order (A1, A2, …, then
B1, …). Isabelle checks request errors only; warnings are ignored.

## D14 — A1 closed after M91; crash survival moves to A6

(David, 2026-12-09.) T2 (`acked_realtime_get_visible_on_reachable`, M90) and
T1 (`acked_refreshed_search_visible_on_reachable`, M91) meet A1 for acks since
the last crash. An acked write surviving a crash is A6.

## D15 — Crash semantics required for A6

(David, 2026-12-09.) A crash resets all in-memory state on one node and leaves
its durable state in place. It can happen at any time. Clients do not forget
acks they observed, so the ack record must survive a crash and T1/T2 must be
re-proved across crashes for the acks Java keeps.

## D16 — Unattended mode

(David, 2026-12-10.) The agent decides without pausing for approval and
records each decision here. A fixable Java bug found while modelling is logged
in [JAVA_ISSUES.md](../JAVA_ISSUES.md) and the model proceeds as if it were
fixed ([CONVENTIONS.md](../CONVENTIONS.md) §4). Decisions worth a second look
are also listed in [open-decisions.md](open-decisions.md).

## D17 — A2 closed after M92; cross-crash (seqno, term) reuse moves to A6

(David, 2026-12-10.) T3 (`seqno_occ_correct_on_reachable`, M92) meets A2 for
writes accepted since the last crash. Because a crash keeps the operation term
and restarts seqnos from the captured baseline, the same (seqno, term) can name
two writes across a crash; Java avoids this by re-assigning the restarted copy
as primary with a higher term. Fixing that, and re-proving T3 over a history a
crash does not clear, is A6 (same pattern as D14).

## D18 — One replication operation per write, one state per copy

(Agent, M93, unattended.) Java creates a `ReplicationOperation` per request,
and several run at once. `handlePrimaryResult` samples the replication group
after the primary op and takes one listener ref per replication target and
per unavailable in-sync copy (`ReplicationOperation.java:144-250`). So System
keeps `sys_replications : write_receipt ⇀ replication_operation`, created by
`sys_mark_primary_applied` for an accepted write, and `Replication_Operation`
keeps one state per copy (replica-pending, fail-shard-pending,
mark-stale-pending, replicated, removed, no-longer-primary) instead of a
counter. The group is sampled from the tracker's in-sync set and the routing
view: assigned copies other than the routing primary are targets, the others
are marked stale. Java's tracked initializing copies are not targets (B11,
B12). A write-replica failure always goes to fail-shard
(`TransportWriteAction.java:518-546`); only a no-longer-primary refusal fails
the operation.

## D19 — Allocation ids are never reused; failed copies retire

(Agent, M93, unattended.) Java allocation ids are fresh UUIDs, and the master
never puts a failed or stale-marked id back in-sync. When a write's fail-shard
or mark-stale completes, the copy's id joins the ghost
`sys_retired_allocations` and leaves `sys_tracker`'s in-sync set in the same
step. Tracker steps that add in-sync ids refuse retired ones (activate-primary,
begin-mark, notify, CS update). Java's primary tracker drops the id only when
it applies the cluster state that removed it, and until then it can apply an
older state that still lists the id; the model rules that window out. Effect:
the model's in-sync set can lead Java's local one, so later writes skip the
failed copy and the GCP can advance earlier. A3's guarantee is stated on the
master-side removal, which both share.

## D20 — One replica engine per allocation id

(Agent, M93, unattended.) `sys_replicas : allocation_id ⇒ replica_engine_state`
replaces the single `sys_replica`, so a replica success for write w on copy
`aid` is the apply of w's own replica op (`replica_op_of_receipt w`: seqno,
term and version the primary assigned) on `aid`'s engine. Every id starts with
`replica_engine_initial`; the free `sys_replica_apply aid op` step stays until
A5 ties replica ops to accepted writes.

## D21 — A3 closed after M93; copies that join in-sync later move to B11/B12

(Agent, M93, unattended, D16.) `acked_write_replicated_or_removed` and
`acked_write_on_in_sync_copies` meet A3 for the group sampled for the write,
which is what Java's `ReplicationOperation` is responsible for, and the ack is
a per-write event that cannot happen right after the primary op while another
in-sync copy exists. Java covers copies that become in-sync after the sampling
through recovery (tracking from recovery start, phase-2 replay, in-sync only
after finalize); the model has none of that (B11, B12), so the stronger
invariant for every copy in-sync at a later state moves there, as crash
survival moved to A6 (D14, D17). Listed in
[open-decisions.md](open-decisions.md) for a second look.

## D22 — A promoted copy's blocked section is one step

(Agent, M94, unattended.) Java's `bumpPrimaryTerm` (`IndexShard.java:4425-4483`)
takes the operation block, and under it sets the operation term, activates
primary mode with the local checkpoint, restores local history from the
translog, rolls the translog generation, fills seqno gaps (NoOps, then a
translog sync), updates its own local checkpoint and starts the resync. No
operation runs while the block is held, so `sys_promotion_activate` applies
the section as one step: `bump_terms_under_block` to the routing term,
`activate_primary_mode` with the engine's processed checkpoint,
`fill_seq_no_gaps_lcp` on the engine, `update_local_checkpoint_may_notify`
with the filled checkpoint, and the resync from tracker GCP + 1 to the
engine's max seqno. What this collapses is the wait before the block is
granted (pending term raised, new operations delayed, in-flight permits
drained), which B15 tracks. The free `sys_bump_terms_under_block` step is
removed: Java raises a copy's term only as part of its promotion
(`IndexShard.java:690` asserts it), so the operation term now rises only
here.

## D23 — A primary change restarts the per-write history

(Agent, M94, unattended.) `sys_accepted_writes`, `sys_acked_writes`,
`sys_refreshed_writes` and `sys_replications` record what the acting
primary's engine accepted, acked, made visible and replicated; T1–T3 and the
A3 invariants are proved over them against `sys_primary`. When a promoted copy
takes over (`sys_start_promotion`), `sys_primary` becomes that copy's replica
engine, so the history restarts, with `sys_restored_versions` set to the new
engine's current versions, as at a crash. T1–T3 and A3 therefore hold for
writes since the last crash or primary change. The promoted engine keeps every
op the copy applied, and `a4_failover_witness` shows an acked write served and
CAS-updated on the new primary, but a theorem that acked writes survive
failover needs a history that spans engines; that is A9's remaining claim
(and B11/B12 for copies that joined in-sync after a write's group was
sampled). Clients do not forget acks (D15), so the restart is a modelling
limit, listed in [open-decisions.md](open-decisions.md) as O4.

## D24 — The acting primary is a copy; the group skips it

(Agent, M94, unattended; refines D18.) `sys_primary_aid` names the copy whose
engine is `sys_primary`. The first `sys_tracker_activate_primary` sets it,
only for the routing primary, only before any promotion and with the
engine's processed checkpoint as local checkpoint; `sys_start_promotion`
moves it. `ReplicationOperation.performOnReplicas` skips the replication
target that is the same allocation as the primary running the operation
(`ReplicationOperation.java:264-276`), so the group is the tracker's in-sync
set ∩ the routing's assigned copies − `sys_primary_aid`, not − the routing
primary: between the master promoting r and r taking over, writes on the old
primary p still replicate to r, as in Java while r has not applied the new
routing. At takeover: the tracker becomes r's replica-mode tracker
(`tracker_as_replica`: same in-sync set, every tracked local checkpoint
`UNASSIGNED`, r's GCP, no primary mode, handoff or pending in-sync); permits, held uid locks, the
after-write action, the relocation and the realtime-get state go with the old
primary; `sys_terms` stays (one term pair per shard; the bump to the routing
term is in D22); `sys_listeners` stays (one searcher per shard, A9/B18); the
new engine has no translog or auto-id clock (A5, B2). r's entry in
`sys_replicas` stays but is not read while r is the acting primary. The old
primary stops at takeover; Java's deposed primary can run on at the old term
until it learns the new routing, and its replication to a copy with the
newer term fails the term check (B9, B13).

## D25 — The master fails and promotes in two steps

(Agent, M94, unattended.) Java promotes in the same routing change that fails
the primary: `RoutingNodes.failShard` → `unassignPrimaryAndPromoteActiveReplicaIfExists`
(`RoutingNodes.java:721-756`) picks the active promotable replica with the
highest node version, and `IndexMetadataUpdater.shardFailed` (`:89-99`) bumps
the term in the same update. The model keeps `sys_fail_shard_copy` and adds
`sys_master_promote_replica`, which needs a routing without a primary and
promotes a serving, non-failed, non-retired copy that is in-sync in the
master's view, bumping `srv_primary_term`. Failing then promoting at once is
one Java behaviour; the window in between, and the free choice among in-sync
copies, only add interleavings. The term rises at promotion rather than at
failure, so every promoted primary gets the term Java gives it; a primary
failed with no promotable copy is a routing without a primary until a copy is
assigned, and assigning one does not bump the term (Java bumps it at primary
initialization, `IndexMetadataUpdater.shardInitialized:53-56`; A4, M96).
