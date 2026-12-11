# Decisions

Index of modelling decisions. Newest first in the index; full text below.

| Id | Title | Settled |
| --- | --- | --- |
| D65 | M113: the primary's tracker keeps a removed copy until it applies the master's routing | M113 (agent, D16; replaces part of D19) |
| D64 | M112: every started copy processed every acked write; A9 closes with its limits | M112 (agent, D16) |
| D63 | M111: a write reaches every started copy; four of Java's orders become premises | M111 (agent, D16) |
| D62 | M110's line copies: a ghost set of the copies that agree with the line | M110 (agent, D16) |
| D61 | M109 follows Java's MSU rule and proves the Engine javadoc's MSU invariants | M109 (agent, D16) |
| D60 | A9 is proved for takeovers that need no rollback; a promoted copy reads its own engine | M108 (agent, D16) |
| D59 | M107 ties a write's after-write refresh to its refresh policy; A8 closed | M107 (agent, D16) |
| D58 | M106 gives each primary write its own after-write action; A7 closed | M106 (agent, D16) |
| D57 | A6 closed after M105; the primary's REQUEST durability moves to A7, other stores to B9/B10/B11, acks across failover to A9 | after M105 (agent, D16) |
| D56 | M104 proves T1 and T2 across restarts for stores of the copy's own line | M104 (agent, D16) |
| D55 | Commit and push every green checkpoint | during M104 (David) |
| D54 | M103 keeps a write history and an ack record across crashes; A6 gets a fourth part | M103 (agent, D16) |
| D53 | M102 restarts a crashed copy from its store, and the master allocates it there | M102 (agent, D16) |
| D52 | A6 in three parts; M101 gives each copy a durable store and lets any copy crash | M101 (agent, D16) |
| D51 | A5 closed after M100; the primary's location moves to A7, crash restore to A6 | after M100 (agent, D16) |
| D50 | Each copy has its own translog and an after-write action per write | M100 (agent, D16) |
| D49 | A4 closed after M99; existing-store allocation moves to A6, recovery limits to B11/B17, acks across failover to A9/A6 | after M99 (agent, D16) |
| D48 | The master fails and promotes in one routing change | M99 (agent, D16; replaces D25, D38) |
| D47 | Primary permits and writes need primary mode | M98 (agent, D16) |
| D46 | Prefer Java where the model diverges | during M97 (David) |
| D45 | The shard's terms never exceed the routing term | M97 (agent, D16) |
| D44 | The master keeps the last in-sync id | M97 (agent, D16) |
| D43 | Only a started copy is promoted | M97 (agent, D16) |
| D42 | Activation needs the started routing primary at the routing term | M97 (agent, D16) |
| D41 | The master starts a primary after the node's post-recovery | M97 (agent, D16) |
| D40 | What a store recovery resets | M97 (agent, D16) |
| D39 | A store recovery's source is the empty store | M97 (agent, D16) |
| D38 | The term rises when a primary initializes or a replica is promoted | M97 (agent, D16; replaced by D48 in M99) |
| D37 | A target's post-recovery leaves the primary's listeners alone | M96 (agent, D16) |
| D36 | The mark needs a permit to start but holds none while it waits | M96 (agent, D16) |
| D35 | The acting primary applies the master's current routing | M96 (agent, D16) |
| D34 | Fresh allocation ids, tracked by two ghost sets | M96 (agent, D16) |
| D33 | One recovery per allocation id; failure is final | M96 (agent, D16) |
| D32 | Recovery steps check what the source node knows | M96 (agent, D16) |
| D31 | A recovery copies the primary engine when tracking starts | M96 (agent, D16) |
| D30 | Operation blocks and tracker handoffs belong to their callers | M95 (agent, D16) |
| D29 | The node checks the master's routing before the handoff, not after | M95 (agent, D16) |
| D28 | Relocation needs the target in-sync and every write finished | M95 (agent, D16) |
| D27 | The master cancels a relocation by failing its target | M95 (agent, D16) |
| D26 | Relocation hands the source's engine and history to the target | M95 (agent, D16) |
| D25 | The master fails and promotes in two steps | M94 (agent, D16; replaced by D48 in M99) |
| D24 | The acting primary is a copy; the group skips it | M94 (agent, D16) |
| D23 | A primary change restarts the per-write history | M94 (agent, D16) |
| D22 | A promoted copy's blocked section is one step | M94 (agent, D16) |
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

Since M113 (D65) the tracker keeps the copy until the primary applies the
master's routing, and that update refuses no retired id, as in Java. The
other refusals stay (O27).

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

Replaced by D48 in M99.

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
allocated. Until M97 that allocation did not bump the term (Java bumps it at
primary initialization, `IndexMetadataUpdater.shardInitialized:53-68`); since
M97 it does (D38). Under D46 the two steps become one again in M99 (O5).

## D26 — Relocation hands the source's engine and history to the target

(Agent, M95, unattended.) In Java the relocation target is a separate copy
whose engine its peer recovery built: files, then the operations above the
starting seqno, then the operations replicated to it once it is tracked.
`RecoverySourceHandler.finalizeRecovery` marks it in-sync (`:1196-1201`) and
then calls `IndexShard.relocated` (`:1229`), which blocks every permit, so at
the handoff the target holds every operation the source processed. The model
does not build the target's engine (recovery is a private copy, B11). At the
end of the handoff (`system_complete_relocation_handoff`) the target's
primary engine is therefore the source's engine: `sys_primary`,
`sys_realtime`, `sys_listeners`, `sys_terms` and the per-write history
(accepted, acked and refreshed writes and their replication operations)
carry over, and the primary term does not change (Java never bumps it for a
relocation). The source's engine continues in `sys_replicas` as a replica
(`replica_engine_of_primary`, at the tracker's GCP): Java's target keeps
replicating to the relocated source until the master removes it
(`ReplicationGroup.java:47-73`, `ReplicationOperation.java:252-267`;
`IndexShard.assertReplicationTarget:2875-2878` excludes only copies in
primary mode). The target gets fresh permits, no uid locks and no promotion
state, as a new `IndexShard`. Unlike a failover (D23) the history does not
restart, so T1–T3 and A3 hold across relocation. That rests on recovery
delivering every operation to the target, which M96 must show or replace by
installing the target's own engine (O6).

## D27 — The master cancels a relocation by failing its target

(Agent, M95, unattended.) Java `RoutingNodes.failShard` removes the
initializing target when a relocating primary fails (`:665-679`), and cancels
or fails the source's relocation and removes the target when the target
fails (`:683-702`; `cancelRelocation`, `:793`). The model has one master fail
step and one unassign step and gives them these effects: failing or
unassigning the routing primary also fails or unassigns the target and clears
`srv_relocation_target` (`relocation_peers`; since M99 the unassign step
takes no routing primary, D48); failing or unassigning the
target clears `srv_relocation_target` and leaves the source primary
(`relocation_after_removal`). A cancellation is a fail of the target. Failed
copies stay in `srv_assigned` with `srv_failed`, the existing convention,
so a new relocation needs a fresh target id. The master's change does not
reach the node's relocation directly: the source finds out at its next
routing check (block, handoff start) or its block fails
(`sys_relocation_fail_blocked`, `sys_relocation_fail_drained`), as Java's
cancelled recovery fails `relocated`'s listener.

## D28 — Relocation needs the target in-sync and every write finished

(Agent, M95, unattended.) Two guards stand in for Java mechanisms the model
does not have yet.
(1) `sys_relocation_block_operations` needs the target in-sync in the shard's
tracker and the tracker in primary mode. Java calls `relocated` only from
`finalizeRecovery`, after `markAllocationIdAsInSync`, which runs under a
primary permit and so in primary mode. Until recovery is per copy (M96) a
free `begin_mark_allocation_in_sync` puts the target in-sync (B12).
(2) `sys_relocation_drain` needs `system_writes_finished`: no after-write
action pending and every accepted write's replication operation finished. A
Java primary write releases its permit only when its `ReplicationOperation`,
including the post-replication actions, completes
(`TransportReplicationAction.java:613-640`, release at `:635`;
`ReplicationOperation.java:203`), so no write is in flight when the block is
acquired. The model's writes hold no permit across replication (A10, M93),
so the drain checks the write history instead. This removes no Java
behaviour; it removes model runs where a write's replication or after-write
would continue during or after the handoff (O7).

## D29 — The node checks the master's routing before the handoff, not after

(Agent, M95, unattended.) Java's `verifyRelocatingState`
(`IndexShard.java:970-999`) reads the source's applied routing, which can lag
the master's; the model has one routing, the master's. The block and
handoff-start steps check it. A Java run where the master cancels and the
lagging source still starts the handoff has the same effect as the model's
run with the start first, because the cancel changes only the routing and
the start only the node's tracker and relocation. The end of the handoff does
not check it: Java re-checks the lagging routing (`:910-913`), which can still
pass after a cancel, and the cancelled target then acts as primary; the model
allows the same. After that, Java fails the relocated source as soon as it
applies a routing change (`updateShardState:653-663`,
`IndexShardRelocatedException`). The model leaves the source as the target's
replica until a master fail step removes it (O8). A block that times out
(30 min) makes Java fail the source shard (`:946-955`); other block failures
only fail the listener. The model's fail steps (abandon or release) cover
the second, and the shard failure is a separate master fail step.

## D30 — Operation blocks and tracker handoffs belong to their callers

(Agent, M95, unattended.) M70 added free steps that queued, acquired or
released a permit block (`sys_permits_begin_block`, `_acquire_block`,
`_release_block`) and started, aborted or completed a tracker handoff
(`sys_tracker_start_handoff`, `_abort_handoff`, `_complete_handoff`), with no
owner. In Java the tracker's handoff methods are called only from
`IndexShard.relocated`, and a block is released only by whoever holds it. A
free release could drop the relocation's block, and a free complete could
leave primary mode with no copy taking over. M95 removes these steps, and
relocation's own steps do this work. Java's other blockers are the
promotion's term bump (one step under the block, D22), the replica-side term
bump (the model keeps one term pair per shard, A9) and index-level actions
such as close and add-block verification (`acquireAllPrimaryOperationsPermits`).
Those are out of scope and only delay operations.

## D31 — A recovery copies the primary engine when tracking starts

(Agent, M96, unattended.) Java's source copies files or skips them (phase 1),
starts tracking the target under a primary permit, then samples `endingSeqNo`
and replays the operations up to it (phase 2,
`RecoverySourceHandler.java:306-318`). Every operation the primary processes
after tracking starts reaches the target by replication, and every earlier
one is in the files or in phase 2. `sys_recovery_initiate_tracking` does
phases 1 and 2 in the tracking step: the target's `sys_replicas` engine
becomes `replica_engine_of_primary` of the primary engine (version map,
checkpoint tracker, MSU, Lucene) with the tracker's GCP. So the target holds
exactly what the primary processed, as Java's target does once phase 2
finishes with a complete history. The model leaves out the file/operations
choice, retention leases, the history check, the target's translog, commit
and persisted GCP (A5), and recoveries that fail midway, which become
`sys_recovery_fail`. Between tracking and the mark the target can lag:
replication to it is the normal replica path, so the mark's checkpoint (the
target engine's processed checkpoint) can be below the GCP and the mark can
wait.

## D32 — Recovery steps check what the source node knows

(Agent, M96, unattended.) Java's source checks the target against the
routing table its tracker last applied, once, under a primary permit when
the recovery starts (`RecoverySourceHandler.java:181-196`), and delays the
recovery if the target is not listed. Later steps check only node-local
state: `initiateTracking` throws for an id the tracker does not know ("can
happen if replica was removed from cluster but recovery process is unaware
of it yet", `ReplicationTracker.java:1231-1235`), and `markAllocationIdAsInSync`
needs a checkpoint entry. `sys_recovery_start` needs the tracker to know the
target, which it does only after applying a routing that lists the target as
initializing (`sys_tracker_update_from_master`, D35). It also needs the
source to be the acting primary and the routing primary, serving, in primary
mode, with a permit available. Tracking, mark and finalize need the source to
be the acting primary, and the tracker functions refuse unknown ids. The
master's routing is read again only by `sys_master_start_replica` and
`sys_master_complete_relocation`. M96's plan asked for "a recovery whose
target the routing no longer lists as initializing can only fail". That is
false in Java (the source acts until it applies the change) and in the model,
so it was dropped. Instead, a copy the master failed or unassigned is never
started, and the next `update_from_master` drops it from the source's
tracker.

## D33 — One recovery per allocation id; failure is final

(Agent, M96, unattended.) `sys_recoveries` maps a target id to its recovery,
and `sys_recovery_start` needs no entry for the id. `sys_recovery_fail` sets
`prc_failed` at any phase before done and keeps the phase, so a failed
recovery that asked for its mark is still `recovery_marked`. The tracker may
still list that copy as in-sync or pending, and the invariant needs a
recovery for it. Java's target retries a recovery for the same allocation id
after some failures (`PeerRecoveryTargetService.retryRecovery:248-270`,
`resetRecovery`). A recovery that fails for good fails the shard, and the
master allocates a new copy with a fresh id. The model has only the second
path: the master fails the copy and initializes another. A retried Java
recovery repeats the same phases on the same node, so the model reaches the
same tracker and engine states under another id, with one more routing
change (O10). A failed or aborted relocation does not fail the target's
recovery (O11).

## D34 — Fresh allocation ids, tracked by two ghost sets

(Agent, M96, unattended.) Java gives every new copy a fresh allocation id
(`AllocationId.newInitializing()`, also when a replica is reinitialized,
`ShardRouting.reinitializeReplicaShard:645-664`). The ghost
`sys_used_allocations` holds every id the master ever assigned.
`sys_master_initialize_replica`, `sys_master_start_relocation` and
`sys_assign_shard_copy` (since M97 `sys_master_initialize_primary`) need an
id outside it, which stands in for UUID
uniqueness and is the only guard that reads it. `system_used_ok`
(reachable) says every id the tracker, routing, recoveries, relocation or
acting primary mention is used, so a fresh id is unknown everywhere. The
ghost `sys_peer_allocations` holds the ids assigned as replicas or
relocation targets. These are the copies whose in-sync entries must come
from a recovery (`system_peer_recovery_ok`). No guard reads it. Until M97,
`sys_assign_shard_copy` assigned only when the routing had no primary, and
only fresh ids; since M97 `sys_master_initialize_primary` also needs no
active copy and an empty in-sync set (D39). D19's retirement is unchanged.

## D35 — The acting primary applies the master's current routing

(Agent, M96, unattended.) `sys_tracker_update_from_master` passes the master's
in-sync set and its initializing copies (assigned, not serving, not failed)
to `update_from_master` at a free version. A version not above the applied
one changes nothing. Java applies the cluster states the master publishes,
in order, each with its own routing (`IndexShard.updateShardState`,
`ReplicationTracker.updateFromMaster:1158-1219`). The step can be taken at
any time, so a lagging node is covered. But the routing applied is always
the current one, so a node cannot apply an older published routing after the
master has moved on (O12). Failing a routing primary fails its initializing
replicas too (`copies_failed_with`, `RoutingNodes.failShard:637-663`),
because they were recovering from it.

## D36 — The mark needs a permit to start but holds none while it waits

(Agent, M96, unattended.) Java runs `markAllocationIdAsInSync` under a primary
permit and waits inside it until the target's checkpoint reaches the GCP
(`RecoverySourceHandler.java:1189-1201`,
`ReplicationTracker.markAllocationIdAsInSync:1248-1300`). A relocation's
block therefore waits for the mark. `sys_recovery_mark_in_sync` needs
`permit_available` and leaves the copy pending if it is behind. The wait is
the tracker's pending set, not a held permit. `start_relocation_handoff`
refuses while any copy is pending, so a handoff cannot overtake a pending
mark; the block and drain can, and they only delay. A promotion's handover
gives the promoted copy a replica-mode tracker (`tracker_as_replica`) with
nothing pending, like the promoted copy's own tracker in Java. The
relocation target takes over a tracker with nothing pending.
`sys_recovery_finalize` has no permit guard. Java's finalize takes one more
permit, for `updateGlobalCheckpointForShard` (`:1210-1219`), which the model
leaves out because its tracker keeps no per-copy global checkpoints, and
that permit only delays. Tracking also needs an available permit
(`:312-315`). `update_local_checkpoint_may_notify`
refuses unknown ids, where Java ignores them
(`ReplicationTracker.java:1332-1336`): an ignored update changes nothing, so
the reachable states are the same. Start, tracking and mark refuse retired
ids, and start refuses the source's own id.

## D37 — A target's post-recovery leaves the primary's listeners alone

(Agent, M96, unattended.) Before M96, `sys_recovery_post_recovery` enabled
the primary's refresh listeners when the shared recovery finished, and
`system_guarantee_holds` included `system_listeners_allowed_after_recovery`
(once that recovery reached post-recovery, the primary's listeners were
enabled). In Java a target's `postRecovery` acts on the target shard's own
listeners (`RecoveryTarget.markAsDone:293-300`). M96 removes the step and the
conjunct; `system_guarantee_holds` is now `system_gcp_ok` and
`primary_terms_well_formed`. The acting primary enables its own listeners in
`sys_primary_post_recovery`. A replica's own searcher and listeners are not
modelled (B18).

## D38 — The term rises when a primary initializes or a replica is promoted

Replaced by D48 in M99: the term now rises at an active primary's failure.

(Agent, M97, unattended.) Java raises the term once per routing change in
which a primary initializes (`IndexMetadataUpdater.shardInitialized:53-68`)
or an active primary fails (`shardFailed:90-99`); `increasePrimaryTerm` sets
a flag, so a failure and a promotion in one change raise it by one. The
model splits failure and promotion (D25) and raises the term at
`initialize_primary` and `promote_replica_to_primary`, not at the failure.
For a failure followed by a promotion both reach the same term. When an
active primary fails and no copy can be promoted, Java's term is one higher
than the model's until the next allocation. That allocation reuses an
in-sync copy's existing store, which the model does not have (D39), so the
difference has no effect on any modelled step. Java's terms start at 0 for
a new index and the first primary's initialization makes them 1, so the
witnesses use positive terms. Under D46 the split goes: M99 raises the term
at an active primary's failure, as Java does (O5).

## D39 — A store recovery's source is the empty store

(Agent, M97, unattended.) Java recovers a new primary from an empty store
(`RecoverySource.EMPTY_STORE`) for a new index or a forced empty primary,
and from its existing store otherwise (`ExistingStoreRecoverySource`). The
model allocates a primary only when the master's in-sync set is empty, and
`sys_recover_from_store` then builds an empty shard
(`StoreRecovery.java:452-463`). An existing-store allocation, an in-sync
copy taking over after the last active copy failed, needs a durable store
per copy, which crash recovery adds (A6). Java's operator commands that
force an empty or stale primary and reset the in-sync set
(`IndexMetadataUpdater.java:193-224`) are left out; they accept data loss by
design.

## D40 — What a store recovery resets

(Agent, M97, unattended.) `system_recover_from_store` gives the node a new
shard: an empty engine and durable baseline, a replica-mode tracker at GCP
`NO_OPS_PERFORMED`, primary terms from the routing (`IndexShard` constructor
`:464-473`), fresh permits, no promotion or relocation, no held document
locks, initial realtime, listener and max-seqno-of-updates state, and an
empty write history (accepted, acked and refreshed writes, replication
operations, restored versions), as at a hand-over (D23, O4). Clearing the
acked writes is only faithful if none exist when the step runs. In Java
nothing is acked before the first start, because primary permits need
primary mode (`IndexShard.java:4345-4349`) and primary mode needs a started
copy. The model's permits do not check primary mode yet (A10), so a
store-recovered copy can ack before it is started, and a second empty-store
allocation then drops those acks (A4, Not met (a); O14). M98 adds the
check (D47): since then the write history is empty whenever a store
recovery runs. `sys_crash` does not reset the listeners; A6 should revisit that
together with the rest of crash recovery.

## D41 — The master starts a primary after the node's post-recovery

(Agent, M97, unattended.) In Java the node sends shard-started after
`postRecovery` (`StoreRecovery.java:468-473`, `IndexShard.postRecovery`),
and the master then starts the copy (`RoutingNodes.startShard:552-559`) and
adds it to the in-sync set (`IndexMetadataUpdater.java:71`).
`sys_master_start_primary` needs the copy to be the initializing routing
primary, the node's acting primary and the listeners enabled. Store recovery
disables the listeners and only `sys_primary_post_recovery` enables them, so
this stands in for the shard-started message. The message itself is not
modelled.

## D42 — Activation needs the started routing primary at the routing term

(Agent, M97, unattended.) Java activates primary mode when the master starts
a recovering primary at the shard's pending term
(`IndexShard.updateShardState:682-688`: new routing primary and active,
current routing initializing and not a relocation target, same term).
`sys_tracker_activate_primary` needs the acting primary to be the routing
primary, serving, with its pending term equal to the routing term and no
promotion, and activates with the engine's processed checkpoint. It no
longer sets `sys_primary_aid`: the node takes over from the copy at its
store recovery.

## D43 — Only a started copy is promoted

(Agent, M97, unattended.) `sys_start_promotion` needs the promoted copy to be
serving. Java asserts that a primary whose term rises is not initializing
(`IndexShard.java:704`). Without the guard a freshly allocated primary,
whose term the allocation just raised above the node's pending term, could
be taken over by the promotion path instead of a store recovery.

## D44 — The master keeps the last in-sync id

(Agent, M97, unattended.) `in_sync_after_removal` keeps the master's in-sync
set when removing the copy would empty it, or when the copy is the active
primary and no other copy is active. Otherwise it removes the copy, as
before. This is Java's standard path (`IndexMetadataUpdater.java:262-276`):
the failed active primary's id comes back when no active copy remains, and
an empty set is never written. The model removes a failed copy's id at
every failure, which matches Java's failures marked stale
(`AllocationService.java:318-320`). Java does not remove the ids of copies
on a departed node (`:778-814`); the model's `fail_node_copies` does, unless
the rule above keeps them (O15).

## D45 — The shard's terms never exceed the routing term

(Agent, M97, unattended.) A store recovery sets the shard's terms to the
routing term, so the operation term would fall if the routing term could be
below it. `system_terms_ok` (reachable) says the shard's pending term, and a
running promotion's term, are at most the routing term. With it the
operation term never decreases on reachable states
(`system_reachable_operation_term_monotone`), and the M92 step lemma takes it
as a premise.

## D46 — Prefer Java where the model diverges

(David, 2026-12-10, after reviewing the open decisions.) Where the model
diverges from Java, it follows Java. This covers divergences chosen to keep a
step or a proof simple, interleavings Java does not have, and Java behaviour
left out. Each open decision is resolved toward Java when the gap it belongs
to is worked, in document order. A divergence that needs a part the model
does not have yet, such as durable per-copy stores (A6) or the master's own
copy of the in-sync set (A9), stays open until the gap that adds that part.
New decisions follow Java; when that is not yet possible they record the
divergence as an open decision, naming the gap that removes it.

Applied to the open decisions during M97 ([open-decisions.md](open-decisions.md)
names the gap for each):

- O13 is resolved: the model already does what Java does (the source keeps
  recovering until it applies the routing change), so the dropped criterion
  stays dropped.
- O5 (D25, D38) and O14 (D40) belong to A4, the current gap, and are
  resolved before A4 closes: primary permits are refused outside primary
  mode (M98), and the master fails an active primary and promotes an active
  replica in one routing change, with the term rising at the failure (M99).
- O15 belongs to B13; O3, O4 and O12 to A9 (O4 also to A6); O6 to B11; O7
  to A10; O8 and O11 to B16; O9 and O10 to B17; O16 to A6.
- O1 (formatting) and O2 (strength of A3's theorem) are not Java divergences
  and stay as they are.

## D47 — Primary permits and writes need primary mode

(Agent, M98, unattended.) Java hands a primary operation permit to its
holder only in primary mode: `IndexShard.acquirePrimaryOperationPermit`
(`:4310-4318`) passes the listener through
`wrapPrimaryOperationPermitListener` (`:4343-4352`), which otherwise
releases the permit and fails with `ShardNotInPrimaryModeException`, and
`TransportReplicationAction.java:537-547` retries the request. The check
runs when the permit reaches the listener, at once or when a block releases
it. In the model `sys_permits_try_acquire` grants a permit at once only in
primary mode, and `sys_primary_write_locked` needs primary mode too.

The write's check is needed because the other copies' replica permits
share `sys_permits` with the primary's (A9, A10), so the permit count does
not show that a write holds a primary permit. For primary permits it is the
same check as Java's. Every step that grants a permit, other than the
replica permit path, ends in primary mode
(`primary_permits_need_primary_mode`): the delayed permits are released
when the last block ends, by a relocation step, which runs in primary mode
(`system_relocation_ok`), or by the promotion's blocked step, which
activates primary mode. And the shard leaves primary mode only at a
hand-over or a store recovery, which both give it fresh permits
(`system_step_leaves_primary_mode`), so no permit granted in primary mode
is held outside it.

Consequences: until a copy has started the node is not in primary mode, so
nothing is accepted, replicated or acked (`unstarted_shard_has_no_writes`),
and a store recovery discards no accepted or acked write
(`takeover_keeps_writes`).
This resolves O14. Every witness that writes starts by creating the index
(`index_created_witness`), so the T3 witnesses need a positive term. The
replica permit path itself is unchanged until A9 and A10.

## D48 — The master fails and promotes in one routing change

(Agent, M99, unattended; replaces D25 and D38, resolves O5.) Java fails a
copy and promotes a replica in the same routing change
(`RoutingNodes.failShard:623-719`). When the failed copy is the active
primary, `unassignPrimaryAndPromoteActiveReplicaIfExists` (`:705-707`,
`:721-756`) promotes the active, promotable replica on the newest node
(`activePromotableReplicaWithHighestVersion`, `:410-427`), if there is one.
`IndexMetadataUpdater.shardFailed` raises the term when an active primary
fails, whether or not a replica is promoted, and not when an initializing
one does (`:90-99`). It sets a flag, so the term rises once per change
(`:141-149`).

`sys_fail_shard_copy` now applies `fail_and_promote`. When the active
primary fails, the same step promotes one of the started, non-failed copies
in the master's in-sync set, if there is one, and raises the routing term
whether or not it promotes. Every started copy is in that set on reachable
states (`system_serving_in_sync_ok`), so these are Java's active replicas.
The model has no node versions, so the step names the copy to promote, and
if that copy is not a candidate another one is promoted: a copy is promoted
exactly when Java promotes one. `sys_fail_node_copies` fails a node's copies
one at a time in one change (`AllocationService.disassociateDeadNodes:778-814`),
with the same promotion for each, and the term ends at most one above its
value before the change. No step raises the routing term by more than one
(`system_step_routing_term_at_most_one`). `sys_master_promote_replica` is
gone.
`sys_unassign_shard_copy` takes only a copy other than the routing's
primary: outside a failure Java removes only replicas
(`IndexRoutingTable.removeReplica:692-720`, `:712`).

Java also promotes when an initializing primary fails
(`RoutingNodes.java:682-686`), but no copy is active then: a replica is
allocated only once its primary is active
(`ReplicaAfterPrimaryActiveAllocationDecider.java:29-38`), and initializing
replicas fail with their primary. The model proves the same on reachable
states: a started copy, or an initializing copy other than the primary,
exists only while the routing's primary is started (`started_primary_ok`,
theorem `started_copy_has_started_primary`), so no state lies between a
primary's failure and a replica's promotion. A copy promoted at a failure
was started and in-sync, is still started and not failed after the change,
and the term rises in that change (`failure_promotes_started_copy`). A
relocation target is never a candidate: it is not started until the
relocation completes (`relocation_target_ok`). When no copy can be promoted,
Java also fails the copies still assigned, which it asserts are unpromotable
(`RoutingNodes.java:731-751`). The routing view has no unpromotable copies
(M62's unpromotable refresh is a stub outside it), and by
`started_primary_ok` no other copy is left assigned and not failed then.

Consequences: when an active primary fails and no copy can be promoted, the
term is Java's, not one lower as under D38. The M94 failover witness fails
p and promotes r in one step, and in the last-copy-failure witness the term
rises at the failure. When several copies of a departed node fail in one
change, Java writes back the first failed active primary's id to the
in-sync set if no active copy remains (`IndexMetadataUpdater.java:262-268`),
while the model keeps the last one; that difference is part of O15 (B13).

## D49 — A4 closed after M99; existing-store allocation moves to A6, recovery limits to B11/B17, acks across failover to A9/A6

(Agent, M99, unattended, D16.) Promotion, resync, relocation and recovery
are reachable in System, each only through Java's trigger: the master fails
the active primary and promotes a started in-sync copy in the same change
(D48), relocates a started primary, or allocates a copy that then recovers
from the primary or from an empty store. The witnesses reach each of them
from index creation with an acked write, which the new primary serves and
then updates under CAS. O5 and O14, which D46 assigned to A4, are resolved
(D48, D47). The other divergences A4 met need parts the model does not have
yet, so under D46 they stay open in the gaps that add those parts:
allocation from an existing store needs per-copy durable stores (A6, O16);
recovery's file and operation phases, history check and retries, the
target's own engine at the handoff and the reinitialization of replicas
are recovery (B11, B17; O6, O9, O10); and acks surviving a failover need a
write history that spans engines (A9, A6; D23, O4). This is the same
pattern as D14, D17 and D21.

## D50 — Each copy has its own translog and an after-write action per write

(Agent, M100, unattended.) Java's engine appends every operation whose
origin is not the translog to its own translog: an index for every SUCCESS
result, including stale and already-processed ones
(`InternalEngine.java:1410-1428`), before the version map (`:1429-1446`)
and `markSeqNoAsProcessed` (`:1447`); a delete after the version map
(`:2513-2516`). An operation from the translog is marked persisted at once
(`:1448-1452`, `:2518-2522`). A replica answers a write only after its own
`AsyncAfterWriteAction` (`TransportWriteAction.runPostReplicaActions:349-365`),
which fixes at construction whether it must refresh (the request's policy
is not NONE) and whether it must sync (REQUEST durability and a location,
`:416-439`), and answers success only when neither failed (`maybeFinish:442-457`).
The sync needs a held permit (`IndexShard.syncAfterWrite:4656-4660`), and
the permit is released just before the response is sent
(`TransportReplicationAction.java:794-799`).

The model now has the same parts:
- Each replica engine has its own translog (`res_translog`), and
  `replica_apply_step` appends the operation in Java's order on every path,
  unless its origin is the translog. The translog holds concrete operations
  (`translog_op_of_replica_op`, matching `Translog.Index`, `Delete`, `NoOp`);
  the primary and no-op appends no longer write `undefined`.
- Where a copy's engine gets the primary engine's state, at recovery's
  tracking start and at the relocation handoff, the copy keeps the translog
  of its `sys_replicas` entry (`replica_engine_of_primary` takes it as an
  argument), and a promoted copy's translog becomes the primary engine's
  (`engine_of_replica`). At recovery start that is a fresh copy's empty
  translog, as in Java's file-based recovery, which then replays operations
  into it; the model's copy does not replay (B11). At the handoff Java's
  source keeps the translog its engine had as primary. The model's target
  takes over that engine with its translog (D26), so the source's entry
  keeps the translog of its time as a replica, and its after-write actions
  from then stay valid. Installing the target's own engine at the handoff
  (O6) would give both copies their Java translogs.
- `sys_replica_after_writes aid w` is copy `aid`'s after-write action for
  write `w`. `sys_replica_write` is the only step that applies a write on a
  copy: it runs `w`'s own operation on a target of `w`'s live replication
  operation, under a permit, once per copy and write, and records an action
  whose location is the one the append used. Separate steps sync (under a
  permit; syncs the copy's translog up to the location and marks persisted),
  fail the sync, refresh and fail the refresh. `sys_replica_respond_success`
  needs a finished action without failures (`after_write_may_respond`) and a
  permit. Failure responses stay free (`sys_replication_record_failure`),
  since a transport failure can end any request.
- The free `sys_replica_apply aid op` is removed (D46): no copy applies an
  operation that no primary sent.
- The actions are cleared exactly where the replication operations are
  (crash, takeover by a new primary, store recovery), since each belongs to
  its write's live operation.

The plan's event lemma (`system_step_replica_success_event`) became the
second half of the invariant `system_replica_after_writes_ok`: a copy is
replicated for a live write only with a finished action. With the first
half (an action exists only for a live write, its copy has processed the
write, and the operation is in the copy's translog, synced once a REQUEST
action has synced) this gives the event form on reachable states, and the
state form is what `acked_write_durable_on_replicas` needs. Limits that
belong to other gaps: the replica's `needs_refresh` is free and its refresh
only clears the flag, since the model has no replica searcher (A8, B18);
the sync marks persisted at the processed checkpoint (B19); and the
tracker takes processed checkpoints, where a Java replica reports its
persisted one (`IndexShard.getLocalCheckpoint:3452-3453`, B14).

## D51 — A5 closed after M100; the primary's location moves to A7, crash restore to A6

(Agent, M100, unattended, D16.) A5's fill is in place: every engine has a
translog in its record, written in Java's order (primary since M75,
replicas since M100); replica apply and after-write are System steps on
the write's own operation; and a replica's success is gated on that copy's
after-write. On reachable states alone, every copy an acked write's
operation targeted finished its own after-write for the write, and under
REQUEST holds the write's operation at a synced location of its translog,
or it was removed from the in-sync set and stays out of it
(`acked_write_durable_on_replicas`). The witness
`a5_replica_durability_witness` shows that under REQUEST a copy cannot
answer before its sync, so the write cannot be acked, and that after the
sync, the answer and the ack the copy holds the write durably. What is left
needs parts of other gaps: the primary's after-write location is still a
free step argument (A7); restoring a crashed copy from its synced
translog is crash recovery (A6); refresh on replicas is A8 and B18; the
recovery target's own translog is B11, and the relocation source's follows
D26 (O6); and persisted checkpoints are B14 and B19. This is the same
pattern as D49.

## D52 — A6 in three parts; M101 gives each copy a durable store and lets any copy crash

(Agent, M101, unattended, D16, D46.) A6 is worked in three parts:

- M101: crashes and stores.
- M102: restarting a crashed copy from its store. The master allocates
  the in-sync copy as primary from its existing store, under the same
  allocation id (O16). The node replays the synced translog
  (`LOCAL_TRANSLOG_RECOVERY`) and takes writes at the new term.
- M103: acks and write history across crashes and restarts, with T1–T3
  proved there (David's requirements for A1, A2 and A6), and REQUEST
  against ASYNC on replica stores.

The primary's own REQUEST durability needs the after-write location
(A7). Acks across a failover need A9, B9 and B13 (O4).

Java at the pin:

- A crash ends the process: engine, permits, tracker and pending actions
  are gone.
- On disk remain the Lucene commits and the translog. Recovery reads the
  translog only up to its checkpoint (`Translog.recoverFromFiles`,
  `Translog.java:250-270`), which `TranslogWriter.syncUpTo` writes after
  the fsync (`TranslogWriter.java:556-559`), so an unsynced operation is
  lost even when its bytes reached the file.
- A restarted node rejoins under a new ephemeral id. The master removes
  the old node and fails its copies (`AllocationService.disassociateDeadNodes`,
  `AllocationService.java:354`, NODE_LEFT at `:787`), so the old routing
  entries never run again.
- `IndexShard.sync()` syncs everything written so far
  (`IndexShard.java:4673-4676`, `TranslogWriter.java:397-398`). Under
  ASYNC it runs periodically (`IndexService.java:1154-1168`, `:1269-1282`).
- A flush rolls the translog generation, which syncs first
  (`InternalEngine.java:3158`, `Translog.java:2066`). It then commits with
  the processed checkpoint, the max seqno and the max unsafe auto-id
  timestamp as user data (`InternalEngine.java:3167`, `:4003-4005`).

What M101 builds:

- `sys_stores aid` is copy `aid`'s store. It holds the last commit and,
  once the copy has crashed, the durable part of its translog. A live
  copy's translog is in its engine, so `system_durable_store` reads the
  synced part from there. The crash writes that part into the store
  (`store_after_crash`). Each step then changes one record, and at every
  state the view equals what Java's disk holds.
- `sys_crash_primary` and `sys_crash_replica` fire in any state for the
  acting primary or any other live copy the master assigned. The primary's
  crash ends the acting primary and resets the node's in-memory state; the
  terms stay. The write history and replication operations are cleared
  too, as before M101. That is an interim choice until M103 (O19).
- A crashed replica's engine entry and after-write records stay as they
  were. No step reads or changes them: every step a copy takes on its own
  behalf (replica permit, write, after-write sync and refresh, success
  response, recovery as target, promotion, store recovery, relocation
  target) needs the copy live. The failure steps stay free, since Java's
  primary sees a dead replica's requests fail. The master learns of the
  crash only through its existing fail steps, as Java's master does
  through NODE_LEFT.
- `sys_primary_flush` replaces `sys_capture_baseline`. It syncs the whole
  translog (`translog_last_location`), marks persisted and commits.
  `sys_primary_translog_sync` and `sys_replica_translog_sync` are the
  periodic sync. `sys_after_write_sync` syncs the primary's translog up to
  the action's location, which is still free (A7).
- Recovery's tracking start writes the target's store as the commit of
  the primary engine it copies, with the target's own durable translog.
  Java copies the safe commit and replays the later operations (B11).
  Store recovery writes the empty store.
- `sys_crashed_copies` holds the crashed ids. `system_crashed_ok` (the
  acting primary is live, and only assigned ids crash) holds on every
  reachable state. Before M102 no crashed copy comes back.

## D53 — M102 restarts a crashed copy from its store, and the master allocates it there

(Agent, M102, unattended, D16, D46.) Part 2 of A6 (D52). The choices
follow Java at the pin.

- Master. `sys_master_initialize_existing_primary aid` fires when the
  routing has no primary and no started copy, and `aid` is in the master's
  in-sync set. It assigns `aid` again, clears its failure, makes it the
  primary and raises the term (`initialize_existing_primary`). Java's
  `PrimaryShardAllocator` handles an unassigned primary whose recovery
  source is EXISTING_STORE (`PrimaryShardAllocator.java:60-66`), allocates
  only to a node whose shard state reports an in-sync id (`:103-123`) and
  uses that id (`:162`, `:396`); `RoutingNodes.initializeShard`
  (`RoutingNodes.java:467-478`) and `ShardRouting.initialize`
  (`ShardRouting.java:526-533`) keep it, and
  `IndexMetadataUpdater.shardInitialized` raises the term for any
  initialized primary (`IndexMetadataUpdater.java:53-56`). The node's
  shard-state fetch is not modelled: the master may pick any in-sync id,
  and only a crashed copy with that id can restart (below). This resolves
  O16.
- Restart. `sys_restart_from_store aid locs` fires when `aid` is the
  routing's initializing primary, the in-sync set is non-empty, `aid` has
  crashed, no copy acts as primary, and `locs` lists each store location
  above the commit's local checkpoint once. It follows
  `StoreRecovery.internalRecoverFromStore` (`StoreRecovery.java:390-482`):
  - The engine opens on the commit (`store_engine`;
    `InternalEngine.java:290-390`): the tracker at the commit's max seqno
    and local checkpoint (`:311`, `:381-391`), an empty version map (lookups
    go to Lucene, `:1119-1152`), max-seqno-of-updates the larger of the
    commit's max seqno and the replayed operations' (`:347`; an operation
    at or below the local checkpoint cannot raise it), and the translog on
    its synced operations with a new generation (`Translog.java:215-223`).
  - Each listed operation is replayed with origin LOCAL_TRANSLOG_RECOVERY
    (`IndexShard.java:2481-2512`, `:2550`) through the non-primary plan
    (`replay_translog_op`). It is not appended again and is persisted at
    once (`:1410-1413`, `:1448-1451`). Java's snapshot returns each seqno
    once, newest generation first (`MultiSnapshot.java:56-70`); the step
    takes any order, which covers Java's.
  - The replay ends with a flush (`recoverFromTranslogInternal`, `:706`),
    so the store becomes `primary_commit` of the replayed engine, and the
    seqno gaps are filled at the shard's term (`StoreRecovery.java:470`,
    `fillSeqNoGaps:607-633`; the no-ops' translog entries are B8). The
    auto-id clock is the commit's (`:313`, `:635-644`).
  - The shard is new (`IndexShard.java:464-473`): terms at the routing's
    term, a replica-mode tracker, fresh permits and uid locks, no
    promotion or relocation, and listeners off until its post-recovery
    (`StoreRecovery.java:472`). The tracker's global checkpoint is
    `NO_OPS_PERFORMED`; Java reads it from the translog checkpoint
    (`IndexShard.java:2515-2527`). That is O20.
  - The write history restarts, as at any change of acting primary. With
    no acting primary there is nothing to discard (`system_idle_ok`), so
    the restart loses no write the model records; keeping the history
    across the crash itself is M103 (O19).
- One acting primary. The restart needs `sys_primary_aid st = None`,
  because the model has one primary engine (A9). A copy the master failed
  but whose node is still up must first crash (or be closed, below), as
  Java's node closes the old shard before it creates the new one for the
  same shard id.
- Close at promotion. `system_hand_over_primary` closes the acting primary
  it replaces: that copy's store keeps its commit and the synced part of
  its translog (`closed_primary_stores`) and the copy joins
  `sys_crashed_copies` (`closed_primary_copies`). Java's node removes a
  shard the routing no longer lists and keeps its data
  (`IndicesClusterStateService.java:928-943`). The removal does not flush
  (`IndexService.closeShard` flushes only when the whole index service
  closes, `IndexService.java:706`); the engine closes the translog, which
  syncs it (`InternalEngine.closeNoLock:3598`, `Translog.close`,
  `Translog.java:411-427`), and rolls back the index writer, so the store
  keeps its last commit. A `sys_primary_translog_sync` just before the
  promotion gives Java's close. Without it the close stands for the old
  node crashing before it applies the change, which Java also allows.
  Without this close the replaced copy would keep a live engine nobody
  models, and the restart could not reach it.
- Start. `sys_master_start_primary` now needs the shard's pending term to
  equal the routing's term. Java's master ignores a shard-started entry
  whose term is not the index's current term
  (`ShardStartedTaskExecutor.java:113-133`), and the shard reports the
  term it was created with (`IndicesClusterStateService.java:1664-1678`).
  Without the guard the master could start an older, still running shard
  of an id it has allocated again at a higher term.
- Invariant. `system_idle_ok`: with no acting primary, the node is not in
  primary mode and has no promotion, relocation, replication operation,
  accepted or acked write. A primary crash clears them and only an acting
  primary starts them.
- `restart_from_store_enabled` needs the store's replay set to be finite
  so the step can list it. Every reachable translog is finite, but no
  invariant says so yet (O21).

## D54 — M103 keeps a write history and an ack record across crashes; A6 gets a fourth part

(Agent, M103, unattended, D16, D46.) Part 3 of A6 (D52).

- Records. `sys_history` holds every write the primary accepted and
  `sys_ack_history` every ack a client saw. No step removes from either.
  The ack record that David asked to survive a crash is
  `sys_ack_history`. `sys_accepted_writes`, `sys_acked_writes` and
  `sys_refreshed_writes` stay per engine. They restart when another
  engine takes over (crash, close at promotion, restart, store recovery),
  because they describe what the current engine shows; the invariants
  behind T1–T3 since the last change are stated over them.
- Terms. Java's master raises the term whenever it initializes a primary
  and whenever an active primary fails (`IndexMetadataUpdater.java:53-56`,
  `:90-99`). A promoted copy raises its operation term under the permit
  block (`IndexShard.java:682-727`), and a restarted copy is a new shard
  at the index's term (`:464-473`). So every period in which a copy is in
  primary mode starts at a term that no earlier write has, and within the
  period seqnos grow from the engine's max seqno
  (`LocalCheckpointTracker.java:65-87`). The model proves this as the
  invariants `system_history_sets_ok` and `system_history_terms_ok`, and
  from them that no (seqno, term) names two writes of the history.
- Provenance. After a crash or a promotion the current version of a
  document can come from a replica engine or a store. T3 over the history
  needs every such version to be a history write's
  (`system_provenance_ok`, over the version map, Lucene doc values and
  translog of the primary, every replica engine and every store).
- Fourth part. Java keeps an acked write over a restart exactly when its
  operation is durable in the store the restart reads, in the commit or
  in the synced translog. Proving the model does the same needs an
  invariant tying each store's commit to its translog, and a replay
  lemma. That is M104. REQUEST against ASYNC on replica stores (D52's
  third item) needs the same and moves with it.

## D55 — Commit and push every green checkpoint

(David, during M104.) Whenever the whole session checks green after
meaningful progress, commit and push that state, then continue. Do not
wait for a FIDELITY_GAPS item to close, and do not keep a large green tree
uncommitted. A checkpoint commit names its milestone and says
"checkpoint"; the milestone's own commit, with its R and C files, still
closes it.

## D56 — M104 proves T1 and T2 across restarts for stores of the copy's own line

(Agent, M104, unattended, D16, D46.) Part 4 of A6 (D54).

- Scope. Java keeps an acked write over a restart when its operation is
  durable in the store the restart reads. The model proves that for a
  store of the copy's own line (`sys_own_stores`): one that, since an
  empty-store recovery, only that copy's primary engine has written. For
  other stores the model, not Java, is wrong. A replica's translog can
  hold two operations with one seqno after a promotion that reissues a
  seqno at a higher term, because the model has no engine rollback (B9)
  and no trim (B10), and a recovery target's store is the source's commit
  with the target's own translog (B11). Such stores leave the own line at
  the hand-over, the relocation handoff and the start of recovery
  tracking, and T1 and T2 across their restarts move to B9, B10 and B11.
- Kept writes. The restarted engine shows the store's writes, but the
  engine's write sets restart (D54). The ghost `sys_kept_writes` holds the
  history writes whose operation is in the own-line store at the restart,
  and T1 and T2 are proved for them as for accepted writes until the
  engine ends. A restart from any other store keeps nothing, so the
  theorems claim nothing there.
- Commit and translog. No translog generation is ever trimmed in the
  model, so a consistent store's commit has no history write its
  translog lacks (`store_commit_has_op`). The kept writes are therefore
  read from the translog alone; when B10 models trimming, they must also
  come from the commit.
- Searcher. The restart now opens the listeners' searcher on the
  restarted engine's Lucene, as Java opens its reader managers on the
  engine's index writer (`InternalEngine.java:329`, `:856-864`). Before
  M104 the restart kept the initial searcher, so a search after the
  post-recovery refresh showed none of the replayed documents.
- REQUEST against ASYNC on replicas. The theorem covers an in-sync, live
  copy other than the acting primary. A relocation target can be the
  acting primary while it is still a target of earlier writes; the
  primary's own after-write location is A7's. A copy that was removed
  from the in-sync set may not have finished the write
  (`acked_write_durable_on_replicas`), as in Java.

## D57 — A6 closed after M105; the primary's REQUEST durability moves to A7, other stores to B9/B10/B11, acks across failover to A9

(Agent, M105, unattended, D16, D46.) M105 is A6's fifth part and its
closure review. It proves that every reachable translog holds finitely many
operations (`system_translogs_finite`), which resolves O21: on reachable
states the restart needs only its own guards (`reachable_restart_enabled`).
With no routing primary, no started copy and no acting primary, a crashed
in-sync copy can be allocated from its store and restart
(`crashed_in_sync_copy_restarts`), keeping, when it is of its own line,
every acked write whose operation its store holds
(`crashed_copy_restart_keeps_acks`).

A6's fill and required semantics then hold on reachable states:

- Any copy can crash in any state. The crash resets that node's memory and
  keeps every copy's durable store: its last commit and the synced part of
  its translog. An unsynced ASYNC ack is lost (M101, M104).
- A crashed copy takes no step until the master allocates it from its store
  and it restarts, replaying the synced translog over the commit (M102,
  M105).
- The ack record and the write history survive every crash. After a crash
  a copy takes writes only at a higher term, so no seqno and term name two
  writes, and T3 holds over the whole history (M103).
- T1 and T2 hold across a restart for the acks the store keeps, for stores
  of the copy's own line; under REQUEST an acked write survives the crash
  of every in-sync live replica it targeted, and under ASYNC it can be lost
  there (M104).

What is left needs other gaps. The primary's own REQUEST durability needs
the after-write location tied to the write (A7), which now has a note to
prove it. T1 and T2 across restarts of other stores need the engine
rollback, the translog trim and the recovery target's own translog (B9,
B10, B11; O19): there the model, not Java, is wrong. Acks across a failover
need A9, B9 and B13 (O4). The restart's global checkpoint is B19 (O20); gap
no-ops' translog entries are B8. This is the same pattern as D49 and D51;
O22 records the closure for a second look.

## D58 — M106 gives each primary write its own after-write action; A7 closed

(Agent, M106, unattended, D16, D46.)

- One action per write. `sys_after_write` (one global action) becomes
  `sys_primary_after_writes`, keyed by the write receipt, as the replicas'
  actions have been since M100 (D50). Java builds one
  `AsyncAfterWriteAction` per request in
  `WritePrimaryResult.runPostReplicationActions`
  (`TransportWriteAction.java:304-322`).
- When it starts. The start step needs the write accepted, its replication
  operation present, the write not yet acked, no action yet for it, and a
  permit held. Java builds the action right after it sends the replica
  requests (`ReplicationOperation.java:194-203`) and the response waits
  for it. The "not acked" guard keeps a write acked through the no-action
  shortcut below from getting an action afterwards.
- Location. The start takes a location that holds the write's own
  operation in the primary's translog, where the primary's append put it.
  Java passes the primary result's location. The model does not prove that
  the operation has only one location; the guarantees need only that the
  synced location holds it.
- Durability. The action reads the index's durability when it starts and
  keeps it, as Java fixes `sync` in the constructor
  (`TransportWriteAction.java:433`). The REQUEST guarantee is about actions
  built under REQUEST: an ack after a flip from ASYNC to REQUEST does not
  sync, in Java as in the model.
- No action. The ack of a write with no action needs ASYNC. Java's action
  under ASYNC with no refresh finishes as soon as it runs (`:459-467`), so
  a missing action stands for one built at the ack, after any flip of the
  durability. Once A8 ties `needs_refresh` to the request's policy, this
  shortcut must also need the policy NONE (O23).
- Failures. Sync failure and refresh failure are steps of their own. They
  leave the translog as it is and fail the action, which then never
  responds, so the write is never acked by this engine (`maybeFinish`,
  `:442-457`). Java also marks the engine failed at the next translog
  append after an fsync failure (`ReplicationOperation.java:220-222`); the
  model's crash and shard-failure steps, enabled at any time, stand for
  that.
- Engine changes. The hand-over, the store recovery, the restart and the
  crash drop every primary action with the engine's accepted and acked
  writes. The relocation handoff keeps them, because the target takes over
  the source's engine (D26); the drain needs every started action to have
  nothing pending. A write whose action has not started can pass the
  drain, which O7 (A10) covers.
- Fresh appends. A primary append must not overwrite a location an action
  points to. M105's finiteness invariant becomes `system_translogs_bounded`
  (every operation and the synced point lie before the next location), and
  `system_translogs_finite` stays as its corollary.
- Closure. A7's fill and the A6 residual (D57) hold on reachable states:
  under REQUEST an acked write's location is synced
  (`reachable_acked_request_primary_synced`), so the write is in the acting
  primary's durable store (`acked_request_write_durable_on_primary`),
  survives its crash, and is kept by a restart from a store of its own line
  (`acked_request_write_kept_by_primary_restart`). What is left is A8's
  (`needs_refresh`, the policy, O23), A10's (the write's permit, O7) and
  B19's (the translog's tragic close). This is the pattern of D49, D51 and
  D57; O24 records the closure for a second look.

## D59 — M107 ties a write's after-write refresh to its refresh policy; A8 closed

(Agent, M107, unattended, D16, D46.)

- Where the policy lives. The request carries it (`pwr_refresh_policy`,
  Java's `WriteRequest.getRefreshPolicy`) and so does the receipt
  (`wr_refresh_policy`). The engine ignores it. The primary's and each
  replica's action need a refresh exactly when it is not NONE
  (`TransportWriteAction.java:426`): the start and the replica write take
  `needs_refresh` from it, as Java's replica action reads the same
  request's policy (`:488-498`).
- No action. An ack with no primary action needs ASYNC and policy NONE.
  Java's action with neither a sync nor a refresh finishes as soon as it
  runs; with a refresh it waits for it (O23, resolved).
- IMMEDIATE. The refresh step for an IMMEDIATE write is an external
  refresh of the primary's reader (`PostWriteRefresh.immediate`,
  `PostWriteRefresh.java:92-94`), which marks every accepted write
  refreshed when reads are allowed. When reads are not allowed the
  model's refresh changes no searcher; Java's would, but no search runs
  until the post-recovery refresh, which covers every accepted write.
- WAIT_UNTIL. Java registers a listener for the write's location; it
  answers once an external refresh covers the location, or at once when
  reads are not allowed (`IndexShard.java:4998-5020`,
  `RefreshListeners.java:132-167`). The location is assigned when the
  write is accepted and only external refreshes move the last refreshed
  location (`IndexShard.java:4281`), so "covered" is "an external refresh
  ran after the write was accepted", which is `w ∈ sys_refreshed_writes`.
  The step needs that while reads are allowed, and nothing while they are
  not. The listener list and `rls_synced_through` stay abstract: no step
  reads them except the forced refresh, whose listener cap is free, so
  registering the listener would add no behaviour. Reads never stop being
  allowed while an action exists (every step that resets the listeners
  drops the actions), so judging at the finish rather than at the
  registration gives Java's runs. Java's post-recovery publishes
  `postRecoveryComplete` at its start and completes it after its refresh,
  and a listener added in between waits for it (`IndexShard.java:2182-2187`);
  the model's post-recovery is one step, after which such a listener's
  write is covered.
- Two steps. `sys_after_write_finish_refresh` with its free policy becomes
  `sys_after_write_refresh_immediate` and `sys_after_write_refresh_wait_until`,
  one per Java code path. The refresh failure step stays as it was.
- Replicas. A replica's refresh still only clears its flag: replicas have
  no searcher (B18).
- Closure. A8's fill holds on reachable states: while reads are allowed, an
  action that finished its refresh without failing, and so an acked write
  with policy IMMEDIATE or WAIT_UNTIL, is refreshed
  (`system_refresh_policies_ok`), and T1 then needs no refreshed premise
  (`acked_refresh_policy_search_visible_on_reachable`). What is left is
  A9's (one listener set for the acting primary, so a promoted copy runs
  with the old primary's listeners, or with reads disallowed after a crash
  until its post-recovery) and B18's (replica searchers, the listener
  list, unpromotable shards). This is the pattern of D49, D51, D57 and
  D58; O25 records the closure for a second look.

## D60 — A9 is proved for takeovers that need no rollback; a promoted copy reads its own engine

(Agent, M108, unattended, D16, D46.)

- Scope. A9's headline, that acked writes survive a failover, cannot hold
  for every takeover in this model. When a copy learns a new primary term,
  Java rolls it back to the global checkpoint if it has operations above
  it, and the new primary resyncs its own history
  (`IndexShard.java:4594-4612`, B9, B10). The model has neither: a copy
  holding a deposed primary's unacked operation at sequence number s skips
  the new primary's operation at s, and an acked write is lost if that copy
  is promoted later. So A9 is proved for takeovers by a copy that needs no
  rollback: a ghost set records the copies that hold a sequence number
  above the promoted copy's maximum at a takeover, and the theorem covers
  takeovers by copies outside it. Takeovers by such copies are B9's and
  B10's.
- B3's replica half moves forward. The replication request carries the
  primary's max sequence number of updates and deletes, and the replica
  advances its own before it applies the operation
  (`IndexShard.java:4575-4576`). Without that, a replica that applies two
  writes to one id out of order can take the append-only path and
  overwrite the newer document, and no copy-coverage invariant holds. M109
  carries it, as D47 pulled A10's primary mode into A4.
- Searcher at a takeover (M108). Java promotes the copy's own engine
  (`IndexShard.java:751`), whose searchers are its own reader managers
  (`InternalEngine.java:329`). The model's takeover kept the old primary's
  searcher and listeners, so a search after a takeover read the deposed
  primary's Lucene. Now the searcher opens on the promoted copy's Lucene
  and shows nothing until the next external refresh, as after a restart;
  Java's shows the copy's last refresh as a replica, which is not modelled
  (B18), so the model claims less visibility. The copy is started, so reads
  are allowed and no listener waits.
- Kept writes at a takeover (M108). They are the history writes that the
  promoted engine's realtime get and Lucene store show, or show a later
  history write for, at a sequence number at or below the engine's
  maximum. Defining them by what the engine shows, rather than by its
  translog as at a restart, makes them realtime- and search-consistent
  without B11 (a recovered copy's translog lacks the copied operations).
  Which acked writes the promoted engine shows is M109's and M110's.
- Kept writes become search-visible once the acting searcher has run an
  external refresh, not once reads are allowed: after a restart that is the
  post-recovery refresh, as before; after a takeover, the new primary's next
  refresh.

## D61 — M109 follows Java's MSU rule and proves the Engine javadoc's MSU invariants

(Agent, M109, unattended, D16, D46.)

- Primary rule. M75 advanced the primary's MSU for every index that was not
  an append-only create. Java advances it iff the operation is not appended
  to Lucene (`toAppend`, `InternalEngine.java:1388-1391`): every delete
  (`:2482`), and an index that `processNormally` plans as `updateDocument`,
  which it does only when the document is live (`:2377-2393`, `:2122-2123`).
  An index of a deleted or missing document is appended and leaves the MSU
  alone. The model now uses Java's rule (`primary_advances_msu`). M75's rule
  was safe, since it only raised the MSU, but it would let the proofs lean
  on advances Java does not make.
- Sampling. The request samples the primary's MSU when the write is marked
  applied (`sys_mark_primary_applied`; Java's `handlePrimaryResult`,
  `ReplicationOperation.java:187`). Other primary writes may run in
  between; that only raises the value, and the invariants hold for any
  sample taken at or after the write.
- The copy advances its MSU to the request's before planning
  (`IndexShard.java:4575-4576`). The permit step keeps its free MSU marker,
  which can only raise a copy's MSU and so only turns the shortcut off. The
  global `sys_msu` and `sys_advance_msu` stay for B3; no engine reads them.
- Stale check. The replica compares an operation with the version map, else
  with the Lucene document's seqno (`compareOpToLuceneDocBasedOnSeqNo`,
  `:1119-1154`), B5's replica half. It now coincides with the restart
  replay (`replay_outcome_non_primary_plan`).
- Invariants. `system_msu_ok` is the Engine javadoc's argument
  (`Engine.java:2670-2703`) over the current line: I1 (the MSU carried with
  a write covers every earlier write on its document), I2 (when it is below
  the write's seqno, the latest earlier write on the document is a delete,
  or there is none and the document was not live at the line's start), and
  per copy (a copy that applied a write holds at least its carried MSU).
  The javadoc's step "MSU(O') is at least seqno(O')" is false for an index
  of a deleted document; the argument holds through I1 (JAVA-1).
- Seqno bounds. Every accepted write has a seqno of at least 0 (Java asserts
  it, `InternalEngine.java:1396`), so advancing to it is never ignored.
- Tombstones. The model never prunes them (B5). The MSU argument needs only
  whether a document is live, and a pruned delete reads as not found, which
  is not live either, so pruning would leave it unchanged.
- Split. D60 named M109 and M110. The work is M109 (this), M110 (each copy
  of the line covers the acked writes it applied, under the line's ghost of
  copies that need no rollback) and M111 (acked writes across such a
  takeover, T1 and T2 across it, A9's closure with its limits).

## D62 — M110's line copies: a ghost set of the copies that agree with the line

(Agent, M110, unattended, D16, D46.)

- The set. D60 planned a ghost of the copies that hold a seqno above the
  promoted copy's maximum, with the theorem about copies outside it. M110
  records the complement, strengthened: `sys_line_copies` holds the copies
  that agree with the acting primary's line. At each line start (a
  takeover, the empty-store recovery, a restart from the store, the
  primary's crash) it becomes the copies whose engine processed nothing
  above the new engine's max seqno, resolves every document to the version
  the new engine resolves and covers its kept writes (`line_start_ok`).
  Agreement on versions is added so that, on a document the line has not
  written, a copy of the line resolves the line's base. No guard reads the
  set; it only selects the copies the theorems are about.
- Why not every copy. A copy that processed a seqno above the new engine's
  max skips the new primary's operation at that seqno
  (`hasBeenProcessedBefore`); Java rolls it back first
  (`IndexShard.java:4598-4612`). A copy that lacks an operation the new
  engine has gets it from the resync (`:768`). Neither is modelled (B9,
  B10).
- Who joins mid-line. A peer recovery target joins when tracking starts,
  where the model copies the primary's engine (D31, B11); a relocation
  handoff's source joins, since its engine becomes the target's replica
  entry. Every replica write after that is the line's.
- Well-formedness. The per-copy invariant needs every engine's version-map
  and Lucene seqnos at most its max seqno and a version-map delete to hide
  the Lucene document (`system_engines_ok`), and the line's restored
  versions and kept writes below its writes (`system_line_base_ok`). Both
  are reachable invariants, so the theorems assume neither.
- Coverage shape. Per document, the invariant tracks the latest line write
  the copy processed (`latest_processed`): the copy resolves its version,
  and its realtime get and Lucene show it. Coverage of earlier writes
  follows (`engine_covers_write` allows a later write of the id). On a
  document with no processed line write, the copy resolves the line's
  restored version and covers the kept writes.
- Witness. Leaving a copy out at a takeover needs a third copy: `q`
  recovers from `p` after `p`'s write, the master fails `p` (and the still
  initializing `q`, as Java does) and promotes `r`, whose engine lacks the
  write. `two_copy_state` gained three facts for it: `r` is in the line
  set, the used allocations are `{p, r}`, and only `r` has a recovery.
- Split unchanged: M111 proves that a takeover by a copy of the line keeps
  every acked write, and closes A9 with its limits.

## D63 — M111: a write reaches every started copy; four of Java's orders become premises

(Agent, M111, unattended, D16, D46.)

- Two holes. Planning M111's takeover theorem showed that a write could skip
  a started copy, so a takeover by that copy could lose an acked write.
  (1) A completed fail-shard or mark-stale retired the copy on the primary
  while the master's routing still had it in-sync, so the master could
  later promote it. Java's primary goes on only once the master has failed
  the copy or removed it from the in-sync set
  (`ShardFailedTaskExecutor.java:83-148`, `ReplicationOperation.java:242-246`,
  `:332-337`). (2) A promoted copy's tracker could enter primary mode before
  it applied the master's in-sync set, so its writes skipped the other
  started copies. Java applies the routing table first
  (`IndexShard.java:634-636`, before `:686` and `:741`).
- Four premises, each one of Java's orders: a completion needs the copy
  neither in the master's in-sync set nor initializing; both activations of
  primary mode need the tracker's in-sync set to hold the master's, other
  than the copy itself; the master starts the routing's primary only as a
  primary (`sys_master_start_primary`, `ShardStartedTaskExecutor.java:113-136`);
  a peer recovery starts only from a source whose pending term is the
  routing's term (`PeerRecoverySourceService.java:186-189`: the source is an
  active primary, which applied the routing that initialized the target at
  that routing's term, `IndexShard.java:682-727`). The completion premise
  reads the master's routing directly and has no term check; Java's master
  rejects a request from an older term (B13), so the model allows more.
  None of the four blocks a Java run: the tracker reaches the master's
  in-sync set through `sys_tracker_update_from_master`, whose premise holds
  because retired copies are out of that set.
- Invariant (`system_started_copies_ok`, theory `Started_Copies`). Retired
  copies are neither in the master's in-sync set nor initializing; started
  copies are assigned; an initializing copy other than the routing's
  primary has a recovery record only while the acting primary's pending
  term is at least the routing's term; in replica mode an acting primary has no such
  record and nothing is accepted, replicated or acked; in primary mode the
  tracker tracks every started copy, the acting primary while the master
  knows it, every such copy whose recovery was finalized, and the
  relocation target while the master knows it. The third part is what lets
  a promotion start in replica mode: its pending term is below the routing's,
  so no recovery record can be one the new primary's tracker lacks.
- Split. D62's M111 becomes two steps: M111 (this) proves that each write's
  replication targets every started copy other than the acting primary;
  M112 proves that every such copy processed every acked write, that a
  takeover by a copy of the line keeps every acked write, T1 and T2 across
  it, and closes A9 with its limits.

## D64 — M112: every started copy processed every acked write; A9 closes with its limits

(Agent, M112, unattended, D16, D46.)

- The copies followed (`covered_copies`, theory `Acked_Copies`): the started
  copies, and the initializing copies other than the routing's primary that
  the acting primary's tracker tracks, all without the acting primary. Java's
  replication targets are the tracked copies (`ReplicationGroup.java:47-73`),
  so a tracked initializing copy receives every write from the moment it is
  tracked, and the master starts it only once its recovery is finalized,
  when the tracker already tracks it (M111). Following those copies too is
  what lets the master's start of a replica keep the invariant. The routing's
  primary and the acting primary are left out: the master starts the
  routing's primary only as a primary and completes a relocation only for
  the acting primary, and the acting primary's processed writes are the
  primary engine's (`system_primary_processed_ok`).
- The invariant (`acked_copies_ok`) has two parts: each write's replication
  operation targets every followed copy unless that copy has processed the
  write, and every followed copy has processed every acked write. The first
  is what makes an ack imply processing: an operation acks only when every
  target was replicated or removed (`replication_may_ack_resolved`), a
  removed target is retired, and a retired copy is never started or
  initializing (`retired_copy_never_started`). No step premise was added;
  M111's premises are enough.
- How a copy joins the set: when tracking starts the model copies the
  primary's engine to it (D31, B11), so it has processed every accepted
  write, and so every replicated and acked one (`system_write_receipts_ok`);
  a relocation handoff's source keeps its engine as its replica entry; the
  master starts an initializing copy the tracker already tracks; a fresh id
  is never tracked. Failures, unassignments and the primary's routing
  updates only shrink the set; in replica mode nothing is replicated or
  acked (M111); a line start resets the per-write history.
- The takeover (`takeover_keeps_acked_writes`): a started copy of the line
  other than the acting primary has processed every acked write, so as a
  copy of the line it covers it (`line_copy_covers_acked_writes`) and every
  kept write (`line_copy_covers_kept_writes`), and the takeover keeps them
  all as kept writes. Java promotes only a started replica
  (`RoutingNodes.java:758-763`) and keeps its engine (`IndexShard.java:751`).
  A relocation handoff keeps the line, so acked writes stay acked and T2
  holds for them on the target (`relocation_keeps_acked_writes`).
- A9 closes. Its headline, no lost acked writes across failover, recovery
  and relocation, is proved within these limits, each another gap's:
  - Takeovers by copies outside the line need Java's rollback and resync
    (B9, B10). Java also restores a rolled-back copy's history from its
    translog when it is promoted (`IndexShard.java:744-756`); without
    rollback the model has nothing to restore.
  - The deposed primary stops at the takeover; Java's keeps running at the
    old term until it learns the new routing (B9, B13).
  - The new primary's search shows nothing until its first external
    refresh (B18), and its auto-id clock starts initial (B2).
  - The replica permit is still the shared `sys_permits` (A10). The
    replication group reads the master's routing, not the routing the
    tracker last applied (B12, B13).
  - T1–T3 and A3 hold per line. An acked write of an earlier line survives
    as a kept write: its realtime get and, after a refresh, its search
    show it or a later write of its id. A chain of takeovers by copies of
    the line keeps every write acked in any of those lines.
  - Restarts are A6's (T1 and T2 across restarts from consistent stores).
- Open decisions filed under A9:
  - O4 (the history restarts at a primary change) is resolved: the
    per-line sets still restart, but the takeover carries every acked and
    kept write over as a kept write, so clients' acks survive the failover.
  - O3 (the tracker drops a failed copy at the master's acknowledgement) is
    resolved toward Java in M113, before A10. Java's tracker drops an id
    only in `updateFromMaster` (`ReplicationTracker.java:1172-1180`), and
    since M111 the master has dropped the copy before the completion, so
    the model's routing update can do the same.
  - O12 (the acting primary applies only the master's current routing)
    moves to B13. Applying an older published routing needs the master's
    published states and their versions, which is B13's stale-view
    question; the runs it adds end in a failed recovery or a copy the
    master never starts.

## D65 — M113: the primary's tracker keeps a removed copy until it applies the master's routing

(Agent, M113, unattended, D16, D46; replaces D19's removal at the completion
and its refusal in the routing update.)

- Java: once `failShardIfNeeded` or `markShardCopyAsStaleIfNeeded` answers,
  the primary goes on without touching its tracker
  (`ReplicationOperation.java:242-246`, `:332-337`). An entry leaves the
  tracker only in `updateFromMaster`, which drops every id the master lists
  neither in-sync nor initializing (`ReplicationTracker.java:1158-1219`,
  `:1172-1180`) and has no check for failed ids.
- The model now does the same. A completed fail-shard or mark-stale retires
  the copy and leaves `sys_tracker` alone; `sys_tracker_update_from_master`
  has no retired-id premise. Since M111 a completion needs the copy out of
  the master's in-sync set and not initializing (D63), and the master never
  lists a retired copy in-sync again (`retired_copy_never_started`), so the
  primary's next routing update drops the copy.
- What changes in the proofs. `system_replication_ok` no longer says that
  the tracker's in-sync set holds no retired copy, because Java's can until
  the routing update. Theorems about in-sync copies read the master's set:
  `acked_write_on_in_sync_copies` and the REQUEST replica-durability
  theorems (`acked_request_write_durable_in_replica_stores`,
  `acked_request_write_survives_replica_crash`), with
  `retired_copy_never_started` excluding retired copies.
  `acked_write_replicated_or_removed` and `acked_write_durable_on_replicas`
  say a removed copy is retired. `a3_replication_witnesses` (3) reaches an
  acked write whose removed copy is out of the master's in-sync set and
  still in the tracker's, and (5) the routing update that drops it.
- Effect on runs. Until the routing update the removed copy stays tracked,
  so later writes still target it and the global checkpoint waits for it.
  Java's replication group also drops a copy only when `updateFromMaster`
  recomputes it (`:1210-1211`). A failed answer from the copy leads to another fail-shard
  completion, which the master's state already allows. The A9 invariant
  (`acked_copies_ok`) needed no change: it follows started and tracked
  initializing copies, never retired ones.
- Not changed: the recovery start, tracking start, mark in-sync and notify
  steps still refuse a retired id, where Java's tracker accepts it until
  the routing update removes its entry. That is O27 (B14, B17).
