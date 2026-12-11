# Document write in Isabelle/HOL: plan

Isabelle/HOL model of Elasticsearch’s document-write path (ack, refresh,
realtime get, seqno OCC), with machine-checked safety proofs. Rituals follow
the snapshots model (`2026/11/27/snapshots-model`), with corrections: **no thin
monolith**; **one component per milestone**; **no T1–T3 until after system
composition**; plus [DESIGN.md](DESIGN.md) §2 modeling conventions.

**Start here for process:** [steps/README.md](steps/README.md), [CONVENTIONS.md](CONVENTIONS.md).  
**Design / composition:** [DESIGN.md](DESIGN.md).  
**Traceability:** [TRACEABILITY.md](TRACEABILITY.md).  
**Java issues:** [JAVA_ISSUES.md](JAVA_ISSUES.md).

Coordinator-facing plan copy (keep in sync when milestones change): store
`plans/document-write-formal-model.plan.md`.

## Elasticsearch pin

Compared against: `63c8c5e8a0cca33bcdb3b60e6a422e8783327666`
(2026-12-09 14:55:45 +0000, Europe/London 14:55; message: *Avoid stale
repository in create-snapshot retry*). Checkout branch at pin time:
`2026/12/09/create-snapshot-retry-stale-repository`. Merge-base with `main`:
`51aba69b57731330787e16b9ee7cf2415ef61596`. Diffs under inventory paths vs that
base are minor (`BulkShardRequest`, recovery throttling) — treat the pin as
usable for engine/seqno/get/refresh/replication modelling. Read with:

```sh
git -C /Users/davidturner/src/elasticsearch-main show 63c8c5e8a0cc:<path>
```

## Status

| Milestone | Status |
| --- | --- |
| M0 | done |
| M0-R | done |
| M1 | done |
| M1-R | done |
| M2 | done |
| M2-R/C | done |
| M3 | done |
| M3-R/C | done |
| M4 | done |
| M4-R/C | done |
| M5 | done |
| M5-R/C | done |
| M6 | done |
| M6-R/C | done |
| M7 | done |
| M7-R/C | done |
| M8 | done |
| M8-R/C | done |
| M9 | done |
| M9-R/C | done |
| M10 | done |
| M10-R/C | done |
| M11 | done |
| M11-R/C | done |
| M12 | done |
| M12-R/C | done |
| M13 | done |
| M13-R/C | done |
| M14 | done |
| M14-R/C | done |
| M15 | done |
| M15-R/C | done |
| M16 | done |
| M16-R/C | done |
| M17 | done |
| M17-R/C | done |
| M18 | done (T3) |
| M18-R/C | done |
| M19 | done (T2) |
| M19-R/C | done |
| M20 | done (T1) |
| M20-R/C | done |
| M21 | done (Primary_Promotion faults) |
| M21-R/C | done |
| M22 | done (Recovery faults) |
| M22-R/C | done |
| M23 | done (Relocation faults) |
| M23-R/C | done |
| M24 | done (Phase F wrap-up) |
| M24-R/C | done |
| Further F | by bug yield only |
| M25 | done (TRACEABILITY fill) |
| M25-R/C | done |
| M26 | done (System LTS skeleton) |
| M26-R/C | done |
| M27 | done (Doc_Id_Lock in System / A5) |
| M27-R/C | done |
| M28 | done (fillSeqNoGaps fidelity) |
| M28-R/C | done |
| M29 | done (PrimaryReplicaSyncer stream) |
| M29-R/C | done |
| M30 | done (peer-recovery file phase) |
| M30-R/C | done |
| M31 | done (peer-recovery translog / finalize / post) |
| M31-R/C | done |
| M32 | done (deepen Relocation) |
| M32-R/C | done |
| M33 | done (shard failure) |
| M33-R/C | done |
| M34 | done (node failure) |
| M34-R/C | done |
| M35 | done (unassign shard) |
| M35-R/C | done |
| M36 | done (reassign + start peer-recovery) |
| M36-R/C | done |
| M37 | done (A3 message bag) |
| M37-R/C | done |
| M38 | done (A4 crash / durability) |
| M38-R/C | done |
| M39 | done (A13 stale Cluster_State) |
| M39-R/C | done |
| M40 | done (refine Predicates) |
| M40-R/C | done |
| M41 | done (T3 across disruption) |
| M41-R/C | done |
| M42 | done (T2 across disruption) |
| M42-R/C | done |
| M43 | done (T1 across disruption) |
| M43-R/C | done |
| Phase G | complete through M43 |
| M44 | done (Phase H docs/inventory) |
| M44-R/C | done |
| M45 | done (Auto_Id core) |
| M45-R/C | done |
| M46 | done (Auto_Id append-only vs update) |
| M46-R/C | done |
| M47 | done (Auto_Id commit userData) |
| M47-R/C | done |
| M48 | done (Safe_Commit) |
| M48-R/C | done |
| M49 | done (trimUnsafeCommits) |
| M49-R/C | done |
| M50 | done (maxSeqNoOfUpdatesOrDeletes) |
| M50-R/C | done |
| M51 | done (replica OpVsLucene / MSU plan) |
| M51-R/C | done |
| M52 | done (LCP processed bitset + out-of-order mark) |
| M52-R/C | done |
| M53 | done (Operation.Origin + tragic by origin) |
| M53-R/C | done |
| M54 | done (NoOp Lucene+translog+LCP) |
| M54-R/C | done |
| M55 | done (safe commit → recovery starting seqno) |
| M55-R/C | done |
| M56 | done (public Refresh API) |
| M56-R/C | done |
| M57 | done (refresh sources + WAIT_UNTIL forceRefresh) |
| M57-R/C | done |
| M58 | done (VersionType / MATCH_* primary OCC) |
| M59 | done (LiveVersionMap dual current/old) |
| M60 | done (Translog Durability REQUEST/ASYNC) |
| M61 | done (Retention leases + SoftDeletesPolicy) |
| M62 | done (rare misc: auto_id=-1 / optimize off / unpromotable) |
| M63 | done (ReplicationTracker mode bits) |
| M64 | done (pendingInSync wait/notify alphabet) |
| M65 | done (updateFromMaster ‖ handoff) |
| M66 | done (dual primary terms pending vs operation) |
| M67 | done (IndexShardOperationPermits) |
| M68 | done (ReplicationOperation pendingActions) |
| M69 | done (replica permit side effects before apply) |
| M70 | done (System Phase H wire-up + concurrent steps) |
| M71 | done (Phase H characterizing invariants) |

## 1. Goals (T1–T3 — prove only after composition)

1. **T1 — Acked + refreshed ⇒ search-visible.** EXTERNAL searcher presence after
   completed `WAIT_UNTIL`/`IMMEDIATE`, across failover/recovery/relocation.  
2. **T2 — Acked ⇒ realtime-get-visible.** Without EXTERNAL refresh, on a correct
   serving copy (and across promotion when truly acked).  
3. **T3 — Seqno OCC correct.** Primary `if_seq_no`/`if_primary_term` iff live
   match; rejects unchanged; no stale-term accepts after disruption.

**No T1–T3 proofs before M17.** Freeze shapes at M1. Through M16 prove only
component- (or composition-) characterizing theorems.

Non-goals: liveness; query DSL; mapping/ingest/multi-shard/CCR; Lucene
segment/merge fidelity; re-proving consensus behind cluster state; `NONE` ⇒
search-visible.

## 2. Modeling conventions

See [DESIGN.md](DESIGN.md) §2 (Cluster_State RMW; abstract Lucene;
faithful subjects + ghosts; Java-close names; shared theories).

## 3. Predicates

Define at M1: `acked`, `realtime_visible`, `search_visible`, `refreshed_for`,
`occ_match`. Ack ⇏ search unless refreshed; INTERNAL ≠ EXTERNAL.

## 4. Headline sketches (freeze at M1; prove M18–M20)

```text
theorem seqno_occ_correct_on_reachable: (* T3 — M18, restated M92 *)
theorem acked_realtime_get_visible_on_reachable: (* T2 — M19, restated M90 *)
theorem acked_refreshed_search_visible_on_reachable: (* T1 — M20, restated M91 *)
theorem acked_write_on_in_sync_copies: (* ack ⇒ sampled copies the master lists in-sync applied — M93, restated M113 *)
theorem peer_copy_in_sync_only_after_recovery: (* replica in-sync only via its recovery — M96 *)
theorem in_sync_never_empty_after_start: (* no empty-store primary once a copy was active — M97 *)
theorem unstarted_shard_has_no_writes: (* nothing accepted or acked before a copy started — M98 *)
theorem started_copy_has_started_primary: (* fail and promote in one change: no started copy without a started primary — M99 *)
theorem acked_write_durable_on_replicas: (* ack ⇒ each targeted copy finished its after-write, under REQUEST with the write synced in its translog — M100 *)
theorem crash_keeps_durable_stores: (* a crash at any time keeps every copy's commit and synced translog — M101 *)
theorem crashed_copy_inert: (* a crashed copy changes only by a restart from its store — M101, M102 *)
theorem restart_replays_store: (* a restart opens the commit, replays the synced translog and acts at the routing term — M102 *)
theorem history_seqno_term_unique: (* no (seqno, term) names two writes of the whole run's history — M103 *)
theorem writes_after_crash_use_higher_term: (* after a crash every new write has a higher term than every earlier one — M103 *)
theorem seqno_occ_on_history: (* T3 over the whole run's history, across crashes and restarts — M103 *)
theorem restart_keeps_durable_acks: (* a restart from the copy's own store keeps the acks it holds, realtime-visible — M104 *)
theorem kept_write_search_visible: (* T1 for the writes a restart or takeover kept, once the acting searcher has refreshed — M104, M108 *)
theorem acked_request_write_durable_in_replica_stores: (* REQUEST: acked ⇒ on disk at every in-sync replica it targeted — M104 *)
theorem crashed_copy_restart_keeps_acks: (* with no primary and no started copy, a crashed in-sync copy can restart and keep its durable acks — M105 *)
theorem acked_request_write_durable_on_primary: (* primary action built under REQUEST: acked ⇒ the write's own location is synced, so it is on the acting primary's disk — M106 *)
theorem acked_request_write_kept_by_primary_restart: (* the primary's crash and a restart from its own store keep that write — M106 *)
theorem failed_primary_after_write_not_acked: (* a failed sync or refresh on the primary fails the write's response — M106 *)
theorem acked_refresh_policy_refreshed_on_reachable: (* IMMEDIATE or WAIT_UNTIL: acked while reads are allowed ⇒ refreshed — M107 *)
theorem acked_refresh_policy_search_visible_on_reachable: (* T1 for IMMEDIATE and WAIT_UNTIL writes with no refresh premise — M107 *)
theorem finished_refresh_covers_write_on_reachable: (* the primary's refresh finishes only once a refresh covers the write — M107 *)
theorem takeover_reads_promoted_engine: (* a takeover gives the new primary the promoted copy's own searcher; nothing visible until its next refresh — M108 *)
theorem takeover_keeps_covered_writes: (* a takeover keeps every history write the promoted engine covers, realtime-visible — M108 *)
theorem replicated_write_msu_covers_earlier_writes: (* I1: the MSU a request carries covers every earlier write on its document — M109 *)
theorem replicated_write_msu_below_seq_no: (* I2: an MSU below the write's seqno means the document was not live before it — M109 *)
theorem replica_append_only_has_no_gap: (* a copy appends a write only after every earlier write on its document, with the document not live — M109 *)
theorem replica_no_append_only_after_later_write: (* a copy that applied a later write on the document does not append the earlier one — M109 *)
theorem line_copy_covers_processed_writes: (* a copy of the acting primary's line covers every accepted write it processed — M110 *)
theorem line_copy_covers_acked_writes: (* so it covers every acked write it processed — M110 *)
theorem line_copy_covers_kept_writes: (* and every write the line kept from before it started — M110 *)
theorem promoted_copy_in_new_line: (* a copy that takes over is a copy of the line it starts — M110 *)
theorem retired_copy_never_started: (* a retired copy is never in the master's in-sync set, started or initializing — M111 *)
theorem replica_mode_writes_nothing: (* in replica mode nothing is accepted, replicated or acked — M111 *)
theorem primary_tracks_started_copies: (* in primary mode the tracker tracks every started copy — M111 *)
theorem new_replication_targets_started_copies: (* a write's new replication operation targets every started copy other than the acting primary — M111 *)
theorem acked_write_on_started_copies: (* every started copy other than the acting primary processed every acked write — M112 *)
theorem acked_write_on_tracked_copies: (* so did every tracked initializing copy other than the routing's primary — M112 *)
theorem takeover_keeps_acked_writes: (* a takeover by a started copy of the line keeps every acked and kept write — M112 *)
theorem takeover_acked_writes_visible: (* T2 for them on the new primary; T1 once it has refreshed — M112 *)
theorem relocation_keeps_acked_writes: (* a relocation handoff keeps every acked write, with T2 on the target — M112 *)
theorem acked_request_write_durable_in_replica_stores: (* REQUEST: a targeted copy the master lists in-sync has the acked write in its store — M104, restated M113 *)
lemma a3_replication_witnesses: (* (3) the tracker keeps a removed copy after the ack; (5) the routing update drops it — M93, M113 *)
```

## 5. Assumptions (initial A\*)

| Id | Assumption |
| --- | --- |
| A1 | Single logical shard for the subject model. |
| A2 | Register contents obey sensible allocation/primary-term discipline; register **mechanics** are M2. |
| A3 | Replication/recovery messages may be delayed, reordered, duplicated, or dropped. |
| A4 | Crash loses only non-durable state per durability model; the last commit + synced translog = recovery baseline (per copy since M101); a crashed copy restarts from it (M102). Clients keep the acks they saw: the ack record is not node state (M103). A restart from the copy's own store keeps the acked writes whose operation it holds (M104), and is always possible once the master allocates the copy (M105). Under REQUEST each copy's after-write action, the primary's included, syncs the write's own location before the copy answers (M100, M106). |
| A5 | Same-id primary mutates serialize under uid lock. |
| A6 | Replica/recovery ops never carry `ifSeqNo`/`ifPrimaryTerm`. |
| A7 | Primary seqno assign only after successful OCC plan. |
| A8 | `RefreshPolicy.NONE` does not claim EXTERNAL visibility. IMMEDIATE and WAIT_UNTIL do once the write is acked and reads are allowed (M107). |
| A9 | EXTERNAL vs INTERNAL scopes distinct. |
| A10 | Refresh listeners inert until post-recovery / reads allowed; a WAIT_UNTIL write then answers at once, as Java's `addRefreshListener` does (M107). |
| A11 | GCP over in-sync only; `pendingInSync` blocks GCP. |
| A12 | Promotion gap-fill before contiguous LCP needed. |
| A13 | Master failover = failed/late `Cluster_State` RMW / stale views. |

## 6. Inventory

Shared: Foundations (M1), `Cluster_State` (M2), `Lucene` (M3).  
Subject: `Local_Checkpoint_Tracker` (M4), `Live_Version_Map` (M5), `Translog` (M6),
`Engine_Searcher` (M7), `Primary_Write` (M8), `Replica_Apply` (M9),
`Replication_Tracker` (M10), `Replication_Operation` (M11), `Realtime_Get` (M12),
`Refresh_Listeners` (M13), `Primary_Promotion` (M14/M21/M28),
`PrimaryReplicaSyncer` (M29), peer `Recovery` (M15/M22/M30–M31),
`Relocation` (M16/M23/M32).  
Then System composition (M17), T3/T2/T1 (M18–M20), Phase F (M21–M24),
Phase G (M25–M43): System LTS, syncer/peer-recovery fidelity, shard/node
failure, unassign/reassign, A3/A4/A13, Predicates, T1–T3 across disruption.
Phase H (M44–M71): raise fidelity from independent Java vs model audit —
engine/replica gaps; auto-ID / safe-commit / public refresh; fine-grained
multi-thread shared-state interleavings (ReplicationTracker, dual primary
terms, permits, pendingActions). Prefer faithfulness over thin abstractions.
Lucene segments remain out of scope unless a rare path needs a minimal
commit userData hook.

Full table and characterizing theorems: store plan / [DESIGN.md](DESIGN.md);
Java loci: [steps/M0-java-notes.md](steps/M0-java-notes.md).

## 7. Modelling approach

LTS + inductive invariants; Contract/Rely/Steps/Guarantees; HOL-Library;
one shared-object effect per step when interleaving matters. Session:
`Elasticsearch_Document_Write` ([ROOT](ROOT)).

## 8. Milestones

| M | Focus |
| --- | --- |
| M0 | Pin, docs, Java inventory notes |
| M1 | Foundations; freeze T1–T3 shapes |
| M2–M16 | One component / shared object each (see inventory) |
| M17 | System composition — no T1–T3 |
| M18–M20 | T3, T2, T1 |
| M21–M23 | Expand promotion / recovery / relocation |
| M24 | Phase F wrap-up (further faults by bug yield) |
| M25 | TRACEABILITY fill |
| M26 | System LTS skeleton |
| M27 | Doc_Id_Lock in System (A5) |
| M28 | `fillSeqNoGaps` fidelity |
| M29 | PrimaryReplicaSyncer (real resync stream) |
| M30 | Peer-recovery file phase |
| M31 | Peer-recovery translog / finalize / postRecovery |
| M32 | Deepen Relocation (drain + tracker handoff) |
| M33 | Shard failure |
| M34 | Node failure |
| M35 | Unassign shard |
| M36 | Reassign shard (starts peer-recovery) |
| M37 | A3 message bag |
| M38 | A4 crash / durability |
| M39 | A13 stale Cluster_State |
| M40 | Refine Predicates over reachable |
| M41–M43 | Strengthen T3 / T2 / T1 across disruption |
| M44 | Phase H docs/inventory (Java loci) |
| M45 | Auto_Id core (timestamps + maxSeen/maxUnsafe) |
| M46 | Auto_Id append-only vs update (+ isRetry) |
| M47 | Auto_Id durable commit userData + restore/propagate |
| M48 | Safe_Commit findSafeCommitPoint / SafeCommitInfo |
| M49 | trimUnsafeCommits |
| M50 | `maxSeqNoOfUpdatesOrDeletes` clock + advance |
| M51 | Replica plan: skipLucene / staleOp / append-only / normal |
| M52 | LCP processed bitset + out-of-order mark |
| M53 | `Operation.Origin` + tragic failure by origin |
| M54 | NoOp as first-class Lucene+translog+LCP op |
| M55 | Safe commit → recovery starting seqno |
| M56 | Public Refresh API (EXTERNAL shard refresh) |
| M57 | Refresh sources + WAIT_UNTIL forceRefresh |
| M58 | VersionType / MATCH_* primary OCC |
| M59 | LiveVersionMap dual current/old |
| M60 | Translog Durability REQUEST/ASYNC + syncAfterWrite |
| M61 | Retention leases + SoftDeletesPolicy.minRetainedSeqNo |
| M62 | Rare misc (auto_id=-1; optimize off; unpromotable refresh) |
| M63 | Tracker mode bits (primaryMode / handoff / relocated) |
| M64 | pendingInSync wait/notify alphabet |
| M65 | updateFromMaster ‖ handoff interleaving |
| M66 | Dual primary terms (pending vs operation) |
| M67 | IndexShardOperationPermits vs in-flight writes |
| M68 | ReplicationOperation pendingActions fan-out |
| M69 | Replica permit side effects before apply |
| M70 | System wire-up of H + concurrent steps |
| M71 | H characterizing invariants (incl. interleaving safety) |

Close each M≥1 with M\<n\>-R then M\<n\>-C; tag `m<n>`. Phase G/H keep Lucene
segment/merge out of scope (except minimal commit userData hooks in H).
Milestones from independent audit (engine + shared-state interleavings), not
only named auto-ID / safe-commit / public-refresh examples.

## 9. Decisions recorded at M0

See [doc/decisions.md](doc/decisions.md) (D1–D9): no monolith; one component per
milestone; headlines after composition; Cluster_State RMW; abstract Lucene;
faithful subjects; Java-close names; shared theories; elasticsearch pin.

## 10. Layout

```
README.md DESIGN.md CONVENTIONS.md TRACEABILITY.md JAVA_ISSUES.md CLAUDE.md ROOT
Identifiers.thy
steps/  doc/
```
