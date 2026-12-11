# Fidelity gaps: document-write model vs Elasticsearch Java

Reviewed at model HEAD `8214841a` (M73) against Elasticsearch pin `63c8c5e8a0cc`.
Method: six independent reviewers each read the `.thy` files and the Java for one
area (primary engine; replica/translog/durability; replication/permits/tracker;
refresh/get; promotion/recovery/relocation; System/Safety composition). Line
references are from the reviewers; the headline structural findings (A1, A2, A4
below) were re-checked by grep. Items marked *(single reviewer)* were not
independently re-verified. Nothing was run in Isabelle.

**Status: every gap below is OPEN except A1 (closed after M91), A2 (closed
after M92), A3 (closed after M93), A4 (closed after M99), A5 (closed
after M100), A6 (closed after M105), A7 (closed after M106), A8 (closed
after M107) and A9 (closed after M112).** *Attempted*
notes record model changes made after the review (M74 onward); an attempt does
not close a gap. A gap may be marked closed only after its key theorem
statements are quoted and checked: no premise assumes the conclusion,
`system_reachable` carries real inductive content where claimed, and the
ack/OCC criterion matches this file's wording under reachability alone.
Where the model diverges from Java it is to follow Java (D46); each open
decision is resolved when the gap it names in `doc/open-decisions.md` is
worked.

## Summary

Per-component theories are mostly faithful to Java (see "Checked and faithful"
at the end). The problem is **composition**: `System` wires components together
loosely, so the headline theorems T1–T3 say much less than the README claims.

1. **T1, T2, T3 are tautological** (A1–A3). T1/T2 take the visibility conclusion
   as a premise; T3 restates `primary_write_step`'s definition.
2. **Most of the write path is not connected in System** (A4–A8): no translog, no
   Lucene write, no replica apply, no promotion/relocation reachable, ack not tied
   to any replica group.
3. **Several Java behaviours are missing or more permissive/restrictive**, some of
   which would change safety conclusions (B-section).

Suggested fix order: A1/A4 (give System one real engine per copy that a write
actually mutates) unblocks most of the rest.

---

## A. Structural / composition gaps (High)

### A1. T1 and T2 are vacuous: no System step produces their premises — **CLOSED** (M90–M91; crash survival is A6)
- Model: `Safety.thy:~83-148` — `system_acked_id_live` requires
  `lvm_get (rgs_version_map (sys_realtime st)) id = Some v` as a hypothesis;
  `system_acked_refreshed_indexed` has `engine_visible_in_scope … = Some content`
  as a conjunct of the hypothesis, so T1 is `P ⟹ P`. `Predicates_System.thy:34-39`
  likewise. `sys_realtime` is assigned only by `sys_crash` (reset to initial;
  re-verified). `engine_index_tracked` (`Engine_Searcher.thy:74`) has no use in
  `System.thy`. `sys_primary_write_locked` (`System.thy:~861`) updates only
  `sys_primary`.
- Java: `InternalEngine.index` writes Lucene + translog, then the live version
  map, under the uid lock; get/refresh read the same engine.
- Why it matters: the premises are unsatisfiable on reachable states, so the
  theorems hold vacuously. TRACEABILITY still says "wiring assume until M42/M43".
- Fill: one engine record per copy (Lucene, version map, translog, LCP) that the
  write step mutates; restate T1/T2 as "for every ack event, in every later state
  the op is visible (unless superseded)", without the conclusion in the premise.
- Attempted since review (M75, M80, M81): the primary engine mutates
  Lucene/translog/map; the write step syncs the realtime map+translog and
  updates listener/realtime searchers on accepted index/delete;
  `system_acked_id_live` and `system_acked_refreshed_indexed` restated over
  engine ingredients; establishment lemmas
  `primary_write_establishes_acked_id_live` and
  `primary_index_then_refresh_establishes_t1` added.
- Before M90: `acked_realtime_get_visible_on_reachable` *assumed*
  `system_acked_id_live st document_id v` (ack ∧ live ∧ synced) and did not use
  `system_reachable`.
- Attempted in M90 (T2 half): accepted primary writes record receipts
  (`sys_accepted_writes`); `sys_mark_primary_applied` binds an accepted receipt
  to the replication op; new step `sys_ack_write` records the bound receipt in
  `sys_acked_writes` when `system_ack_ok`; crash clears receipts, binding and
  acks. `system_realtime_get` follows Java's primary realtime get
  (`InternalEngine.java:931-1083`, `getVersionForRead` 1189-1228). Reachable
  invariant `system_write_receipts_ok` (induction over every step). T2 is now
  `system_reachable st ∧ w ∈ sys_acked_writes st ⟹ realtime get of wr_id w =
  result of w or of a later accepted write to the same id`;
  `system_acked_id_live` and its lemmas are removed; `acked_write_reachable`
  shows the premise is satisfiable. Limits: acks since the last crash only
  (crash durability is A6); add-document writes rely on Java's
  `assertDocDoesNotExist` (`InternalEngine.java:2234`, 2417-2435); the get
  reads `pes_lucene` as the refreshed INTERNAL view.
- Attempted in M91 (T1 half): ghost `sys_refreshed_writes`, set to the
  accepted writes by every step that runs an EXTERNAL refresh on the primary's
  listeners (refresh API or scheduled, forced at the listener cap, IMMEDIATE
  post-write, post-recovery) and cleared by crash; `sys_recovery_post_recovery`
  no longer erases the searcher (A9); new `sys_primary_post_recovery`
  (`IndexShard.java:2182-2215`). Reachable invariants `system_search_receipts_ok`
  and `system_refreshed_allowed` (induction over every step). T1 is now
  `system_reachable st ∧ w ∈ sys_acked_writes st ∧ w ∈ sys_refreshed_writes st
  ⟹ EXTERNAL search of wr_id w = result of w, or a later write to the same id
  was accepted`; for an index write the corollary gives `system_search_visible`
  (search allowed and returns the content). `system_acked_refreshed_indexed`
  and its lemmas are removed; `acked_refreshed_write_reachable` shows the
  premises are satisfiable. Limits: the primary's searcher only (B18); for a
  superseded write the search result is unconstrained (the searcher keeps only
  the latest doc, not Java's point-in-time reader); whether an IMMEDIATE or
  WAIT_UNTIL ack implies the refresh is A8 (since M107 it does while reads
  are allowed: `acked_refresh_policy_refreshed_on_reachable`).
- Bar check after M91: (1) the premises of T1/T2 are reachability, the ack
  event and (T1) the refresh event, with no visibility premise; (2) both follow
  from reachable invariants proved over every step; (3) the ack ⟹ visible
  criterion holds in every later state up to the next crash. Crash clears
  acks, so nothing is claimed across a crash; an acked write surviving a crash
  needs translog replay (A6).
- Closed after M91 (David, 2026-12-09): T1/T2 as stated meet A1; crash
  resilience is deferred to A6.

### A2. T3 only restates the definition of the primary step — **CLOSED** (M92; crash survival is A6)
- Model: `Safety.thy:15-57` proves `accept ⟷ primary_occ_ok`, where
  `plan_as_primary` is literally `if primary_occ_ok …`. `seqno_occ_correct_on_reachable`
  assumes `system_reachable` and never uses it. The live map is the oracle.
- Gap: README T3 promises "no stale-term accepts after disruption" and "iff live
  match"; neither is proved (and see B1).
- Fill: reachable-state invariant relating each accepted write to the last
  accepted write for that id; seqno uniqueness; term monotonicity.
- Attempted since review (M82): live-match characterization
  (`seqno_occ_iff_live_match`); fresh seqno / LCP max increase; accept updates
  live seqno+term. The write step's `primary_op_term_bounded pt` (M76) is
  `pt ≤ pts_operation`, so a lower (stale) `pt` is still accepted: not a
  stale-term fence (Java writes with `getOperationPrimaryTerm()`,
  `IndexShard.java:1039,1350`, after requiring request term = pending term,
  `TransportReplicationAction.java:526-527`).
- Before M92: `seqno_occ_correct_on_reachable` concluded accept ⟷
  `system_primary_occ_ok` about one step on `sys_primary` and did not use
  `system_reachable`.
- Attempted in M92: the write step requires `pt = pts_operation` (Java's
  `getOperationPrimaryTerm()`). OCC is decided on the resolved current version,
  version map else Lucene doc values (`resolveDocVersion`, B5); receipts carry
  the term and the assigned version. Reachable invariant `system_occ_history_ok`
  (induction over every step): accepted seqnos are unique; a higher seqno never
  carries a lower term; every accepted term is at most the operation term; the
  current version of every id is that of its last accepted write, or, with none
  since the last crash, the version that crash restored (ghost
  `sys_restored_versions`). The operation term never decreases
  (`system_step_operation_term_monotone`; since M97 a store recovery sets the
  terms to the routing term, so the step lemma needs `system_terms_ok` and
  the reachable form is `system_reachable_operation_term_monotone`). Key
  statements (`Safety.thy`):
  `seqno_occ_correct_on_reachable`: `system_reachable st`, a CAS request
  (`ifSeqNo = s`, `ifPrimaryTerm = t`, internal versioning, MATCH_ANY, the only
  shape Java accepts, `DocWriteRequest.java:315-347`), and
  `last_accepted_write (sys_accepted_writes st) w` with `wr_id w = pwr_id req`
  ⟹ the primary step accepts ⟷ `wr_kind w = Primary_index ∧ wr_seq_no w = s ∧
  wr_term w = t`. `seqno_occ_unwritten_on_reachable`: with no accepted write to
  the id, accept ⟷ the restored version is a live doc with seqno `s` and term
  `t`. `accepted_write_uses_operation_term_on_reachable`: a write newly accepted
  by a step carries the operation term of the state it was accepted in, and a
  seqno above and a term at least those of every earlier accepted write.
  `accepted_seq_no_unique_on_reachable`, `accepted_terms_monotone_on_reachable`,
  `accepted_term_le_operation_term_on_reachable`. Non-vacuity:
  `seqno_occ_correct_on_reachable_witness` (a reachable state with one accepted
  write where CAS with its term is accepted and with another term rejected) and
  `append_only_cas_on_reachable_witness` (CAS against an append-only write,
  decided on Lucene doc values with no version-map entry).
- Bar check after M92: (1) the premises are reachability, the request's CAS
  shape and the last accepted write to the id, a fact about the write history
  and not about the version map or the OCC predicate; (2) the conclusion follows
  from `system_occ_history_ok`, proved over every step; (3) the Fill criteria
  (relation to the last accepted write for the id, seqno uniqueness, term
  monotonicity) hold on reachable states, and a write can no longer be accepted
  with a term below the operation term.
- Not met (crash): the history and these guarantees run since the last crash.
  A crash keeps `sys_terms` and restarts seqnos from the captured baseline, so a
  seqno accepted but not captured before a crash can be issued again after it
  under the same term, and a CAS carrying the lost write's seqno and term then
  matches the new write. Java rules this out: the restarted copy takes writes
  again only as a newly assigned primary with a higher term. Needs A6's crash
  semantics (and re-assignment, A4).
- Closed after M92 (David, 2026-12-10): T3 as stated meets A2; the cross-crash
  case is deferred to A6.

### A3. Ack is a global flag, not an event tied to a write and a replication group — **CLOSED** (M93; copies that become in-sync later are B11/B12; crash survival is A6)
- Model: `System.thy:97-101` (`system_ack_ok`), `sys_mark_primary_applied` (~606)
  is unguarded and independent of any write; `sys_replication` is one object never
  reset; `sys_after_write` is only enabled when `None` and is never reset, so
  effectively one write per run. `rop_required_replicas` is a free constant.
  `complete_pending_action` decrements a nat (0-1=0 sets finished).
  `record_replica_response` needs no matching fan-out and `replica_id` need not
  be in any group. "Ack ⇒ primary applied" (`System.thy:113`) holds by definition.
- Java: `ReplicationOperation.java` — samples the replication group after the
  primary op; every replica either responds or `failShardIfNeeded` /
  `markShardCopyAsStale` succeeds at the master (removing it from in-sync);
  there is **no "N successes" rule** (`wait_for_active_shards` is checked up front).
  Only `onNoLongerPrimary` fails the op.
- Gap: the central no-lost-acked-writes path (replica failed → removed from
  in-sync → ack still sent) is **blocked** in the model (`fail_pending_action`
  sets `rop_failed` permanently), while forged success counts are **allowed**.
  The invariant that matters — ack ⇒ every in-sync copy applied or was removed
  from in-sync — cannot be stated.
- Fill: derive the group from the tracker at primary completion; per-op
  replication state; success tied to replica apply; failure + mark-stale/fail-shard
  allowed and removes from in-sync; guard `mark_primary_applied` on a real write.
- Attempted since review (M83–M87): `sys_mark_primary_applied` requires
  `pes_last_translog_loc ≠ None`; N-successes rule removed from
  `replication_may_ack`; mark-stale/fail-shard complete without `rop_failed`
  and remove the allocation from tracker in-sync; `sys_after_write_clear`;
  `sys_replication_reset` after ack; `rop_targets` sampled from `rt_in_sync` at
  mark-primary, fan-out/response/stale/fail gated on it, `allocation_id`
  replaces `replica_id` (M86); `Replica_success` recorded only together with a
  replica apply (M87). M90 (for A1) replaced the `pes_last_translog_loc ≠ None`
  guard: `sys_mark_primary_applied` now needs an accepted write receipt and an
  op not yet primary-applied, and binds that receipt; `sys_ack_write` acks only
  the bound receipt; crash resets the replication op.
- Before M93 (not met): `system_ack_ok` was still a global flag, not an event
  tied to a write. `mark_primary_applied` completed the primary's pending
  action without acquiring one per target, so `replication_may_ack` held right
  after `sys_mark_primary_applied` with no replica contacted. Java
  (`ReplicationOperation.java:144-293`) acquires a pending listener per
  replication target and per unavailable in-sync copy in `handlePrimaryResult`
  before the coordination listener can be released.
- Attempted in M93: `Replication_Operation` tracks each copy
  (`rop_copies`: replica-pending, fail-shard-pending, mark-stale-pending,
  replicated, removed, no-longer-primary) instead of a pending counter.
  `mark_primary_applied targets unavailable` takes every copy's ref at once
  (`ReplicationOperation.java:144-250`); a response, fail-shard, mark-stale or
  no-longer-primary step needs that copy to be pending; `replication_may_ack` ⟷
  primary applied ∧ not failed ∧ no copy pending. System runs one operation per
  write (`sys_replications : write_receipt ⇀ replication_operation`), created
  by `sys_mark_primary_applied` for an accepted write. It samples the targets
  (tracker in-sync ∩ routing assigned − routing primary) and the unavailable
  in-sync copies (in-sync − assigned − routing primary), as
  `ReplicationGroup.java:33-74` does for in-sync copies. Each allocation id has
  its own replica engine (`sys_replicas`); `sys_replica_apply_success` runs the
  write's own replica op (`replica_op_of_receipt w`) on that copy's engine. A
  replica failure leads to fail-shard (every write-replica failure calls
  `remoteShardFailed`, `TransportWriteAction.java:518-546`). Completing
  fail-shard or mark-stale removes the copy from tracker in-sync and retires
  its allocation id (`sys_retired_allocations`); tracker steps never put a
  retired id back in-sync (D19; since M113 the tracker drops the copy at the
  routing update instead, see (d)). `system_ack_ok st w` reads w's own operation
  and `sys_ack_write` acks that one write. Reachable invariant
  `system_replication_ok` (induction over every step). Key statements:
  `acked_write_replicated_or_removed` (`System.thy`): `system_reachable st ∧ w
  ∈ sys_acked_writes st ⟹` w's operation may ack, every target has processed
  w's seqno on its own engine or is retired and out of in-sync, and every
  unavailable copy is retired and out of in-sync. `acked_write_on_in_sync_copies`
  (`Safety.thy`): every sampled copy still in-sync has processed w.
  `system_step_new_replication_group`: the operation a step creates covers
  exactly tracker in-sync − routing primary, and may ack iff that set is empty;
  `no_ack_right_after_mark_primary`; `system_step_keeps_replication_group`;
  `system_step_ack_event` (a write is acked only by a step where
  `system_ack_ok st w` holds). Non-vacuity: `a3_replication_witnesses` (a
  reachable two-copy run: the write is not ackable after the primary op; it is
  acked after the replica applies it; or the replica fails, the master removes
  it from in-sync, and the write is still acked).
- Bar check after M93: (1) the reachable theorems' premises are reachability
  and the ack event; the step lemmas' premises are the step and the write's
  operation appearing; none is a replication or ack fact. (2) Both reachable
  theorems follow from `system_replication_ok`, proved over every step. (3) The
  ack is a per-write event; right after the primary op a write whose sampled
  group is non-empty cannot be acked; on reachable states every copy that was
  in-sync (other than the primary) when the group was sampled has applied the
  write or was removed from in-sync by the master, so every such copy still
  in-sync has applied it.
- Limits: (a) a copy that becomes in-sync after the group was sampled is not
  covered. Java covers it through recovery: copies are tracked from recovery
  start and tracked initializing copies are replication targets; earlier ops
  arrive by phase-2 replay. The model's targets omit tracked initializing
  copies and copies enter in-sync freely (B11, B12). (b) "Applied" means the
  copy's checkpoint tracker has processed the write's seqno; the free
  `sys_replica_apply` step can still apply some other op with that seqno (A5,
  B9). Since M100 that step is gone: a copy applies only the operation of a
  write whose replication operation targets it (`sys_replica_write`), and
  `acked_write_durable_on_replicas` names the write's own operation in the
  copy's translog. A seqno issued again after a crash (A2, A6) can still
  count as processed. (c) The after-write part of `system_ack_ok` is the single global
  `sys_after_write` (A7). (d) The model drops the copy from the primary's
  tracker when the master acknowledges fail-shard or mark-stale; Java's tracker
  drops it when it applies the next cluster state (D19). Fixed in M113 (D65):
  the completion leaves the tracker, and the primary drops the copy when it
  applies the master's routing (`ReplicationTracker.java:1172-1180`). A
  removed target is retired, and `acked_write_on_in_sync_copies` reads the
  master's in-sync set, which never lists a retired copy again
  (`retired_copy_never_started`). (e) The group reads
  the current routing view, not the routing table the tracker last applied
  (A9). (f) The operation holds no primary operation permit, so it can span a
  term bump (A10, B15); `onNoLongerPrimary` does not fail the primary shard
  (B13). (g) A crash clears operations and acks (A6).
- Closed after M93 (agent decision D21, unattended mode): the criterion holds
  for the group Java's `ReplicationOperation` is responsible for; extending it
  to copies that join in-sync later belongs with recovery and in-sync entry
  (B11, B12), as crash survival does with A6.

### A4. Promotion and relocation are unreachable in System — **CLOSED** (M94–M99; existing-store allocation is A6; recovery limits are B11/B17; acks across failover are A9/A6)
- Model: `sys_promotion`/`sys_relocation` start `None` (`System.thy:55-57`); every
  promotion/resync/relocation step (`:675-769`) is guarded by `= Some _`; no step
  sets either from `None` (re-verified by grep). There is not even a *successful*
  term-bump step, only `sys_promotion_bump_failed_step`. Only
  `sys_reassign_shard_start_recovery` creates `sys_recovery`, once per run
  (`sys_recovery` never returns to `None`).
- Why it matters: "T1–T3 across failover/relocation" covers none of failover,
  resync or relocation. `system_step_preserves_guarantee` is over a smaller
  alphabet than advertised.
- Fill: steps that create `sys_promotion` (from routing/CS term bump) and
  `sys_relocation` (from `sys_primary`/`sys_tracker`).
- Attempted since review (M79): `sys_start_promotion` / `sys_start_relocation`
  create the component state from `None` (only guard: currently `None`);
  `sys_promotion_bump_term_step` performs a successful CS term bump from
  `Promotion_idle`. (Both replaced: promotion in M94, relocation in M95.)
- Attempted (M94, promotion half): the routing view carries the primary term
  (`srv_primary_term`). `sys_master_promote_replica` promotes a serving,
  non-failed, non-retired copy that is in-sync in the master's view when the
  routing has no primary, and bumps the routing term (Java
  `RoutingNodes.failShard` → `unassignPrimaryAndPromoteActiveReplicaIfExists`
  `:721-756`; `IndexMetadataUpdater.shardFailed` `:89-99`; D25; merged into
  the failure step in M99).
  `sys_start_promotion` (`IndexShard.updateShardState:682-795`) fires only
  when the routing primary is another copy with a term above the shard's
  pending term: that copy's replica engine becomes `sys_primary`,
  `sys_primary_aid` names it, and the tracker becomes its replica-mode
  tracker; the per-write history resets (D23). `sys_promotion_activate` is
  `bumpPrimaryTerm`'s blocked section as one step (`:4425-4483`, D22):
  `bump_terms_under_block` to the routing term, `activate_primary_mode` with
  the engine's processed checkpoint, gap fill on the engine's checkpoint
  tracker, `update_local_checkpoint_may_notify`, resync from tracker GCP + 1 to
  the engine's max seqno. The private cluster-state term-bump steps, the
  private gap-fill steps, the free-start resync step and the free
  `sys_bump_terms_under_block` step are gone, so the operation term rises
  only at promotion (Java asserts this, `IndexShard.java:690`); free
  `sys_tracker_activate_primary` is limited to the routing primary before any
  promotion. Witness `a4_failover_witness`: from a state with p's acked
  write of d (seqno 0, term t) the system reaches a state where r is routing
  and acting primary, p is failed, routing and operation terms are t + 1, the
  tracker is in primary mode with r in-sync, and realtime get returns p's
  content (run: p writes, r applies, ack, master fails p and promotes r, r
  takes over and activates); and a reachable state exists where r, at term
  t + 1, has accepted a write conditional on (seqno 0, term t) with seqno 1.
- Attempted (M95, relocation half): the routing view carries the relocation
  target (`srv_relocation_target`). `sys_master_start_relocation` moves a
  serving, non-failed routing primary to relocating and assigns a fresh,
  unretired target (Java `RoutingNodes.relocateShard:519-541`);
  `sys_master_complete_relocation` starts the target once it is the acting
  primary, removes the source and moves the in-sync id
  (`RoutingNodes.startShard:552-572`, `IndexMetadataUpdater:71, 102-103`).
  The term does not change. Failing or unassigning either end clears the
  relocation, and failing the source also fails the target
  (`RoutingNodes.failShard:665-702`, D27). On the node, only
  `sys_relocation_block_operations` creates `sys_relocation`: the acting
  primary is the routing primary, the routing names the target, the target
  is in-sync in the tracker (stand-in for `finalizeRecovery`, D28), the
  tracker is in primary mode, and the block is queued on the shared
  `sys_permits` (`IndexShard.relocated:874-968`). `sys_relocation_drain`
  acquires the block once no permit is active and every accepted write's
  replication and after-write are done (D28). `sys_relocation_start_handoff`
  checks the routing, that no resync runs, that the target is tracked, and
  `start_relocation_handoff` (`verifyRelocatingState:970-999`,
  `ReplicationTracker.startRelocationHandoff:1398-1419`).
  `sys_relocation_complete_handoff` makes the target the acting primary: the
  tracker takes `activate_with_primary_context`
  (`ReplicationTracker.activateWithPrimaryContext:1457-1477`), the target
  gets fresh permits, the source's engine continues as the target's replica,
  and the primary engine and write history carry over at the same term
  (D26). Abort clears the handoff flag and releases the block; a block that
  fails before or after draining releases the delayed operations
  (`abandon_block_operations`, `release_block_operations`). The private
  relocation copies (`rel_searcher`, `rel_listeners`, `rel_tracker`,
  `rel_inflight`) are gone. Invariant `system_relocation_ok` and theorem
  `relocation_blocks_writes`: from the drain until the relocation ends no
  permit is active and no step accepts a write. Witness
  `a4_relocation_witness`: from p's acked write of d (seqno 0, term t) the
  system reaches a state where q is routing and acting primary, p has left
  the routing, routing and operation terms are still t, the tracker is in
  primary mode with q in-sync, p's engine (now a replica) has processed the
  write and realtime get returns p's content; the drained and handoff states
  are reachable; and q, at term t, accepts a write conditional on (seqno 0,
  term t) with seqno 1.
- Attempted (M96, recovery half): a peer recovery is per copy and runs on
  the shared state. `sys_master_initialize_replica` adds a fresh, unretired
  id as an initializing replica of an active primary
  (`RoutingNodes.initializeShard`); a relocation target is a fresh id too
  (ghost `sys_used_allocations`, D34). The acting primary applies the
  master's routing (`sys_tracker_update_from_master`: the master's in-sync
  set and initializing copies; `ReplicationTracker.updateFromMaster:1158-1219`),
  which gives its tracker an entry for the new copy. `sys_recovery_start`
  creates `sys_recoveries aid`, once per id (D33), on the acting primary that
  is the routing primary, when its tracker knows the target and a primary
  permit is available (`RecoverySourceHandler.recoverToTarget:181-196`
  checks the replication group's routing table under a permit).
  `sys_recovery_initiate_tracking` (`:312-315`,
  `ReplicationTracker.initiateTracking:1227-1239`) tracks the target, which
  is a replication target from then on (tracked ∩ routing − acting primary,
  `ReplicationGroup.java:47-73`), and sets the target's own `sys_replicas`
  engine to the primary's (phases 1 and 2 in one step, D31).
  `sys_recovery_mark_in_sync` (`finalizeRecovery:1189-1201`) runs
  `begin_mark_allocation_in_sync` with the target engine's processed
  checkpoint: in-sync at once, or pending until the GCP is reached.
  `sys_recovery_finalize` needs the target in-sync; `sys_recovery_done`
  (`RecoveryTarget.markAsDone:293-300`) needs, for a primary relocation, that
  the handoff made the target the acting primary; `sys_master_start_replica`
  makes an initializing copy serving and in-sync in the master's view once
  its recovery is done (`RoutingNodes.startShard:552-559`,
  `IndexMetadataUpdater.java:71`). `sys_recovery_fail` fails a running
  recovery at any time and interrupts its pending mark; failing a routing
  primary also fails its initializing replicas
  (`RoutingNodes.failShard:637-663`). The relocation block needs the
  target's recovery finalized from this source as a primary relocation, in
  place of D28's free mark, and the master completes a relocation only once
  that recovery is done. The private recovery copies,
  `sys_reassign_shard_start_recovery`, the free mark and interrupt steps and
  the target post-recovery that enabled the primary's listeners are gone
  (A9, D37). Theorem
  `peer_copy_in_sync_only_after_recovery`: in a reachable state, a copy the
  master allocated as a replica or relocation target that is in-sync or
  pending in the tracker, in-sync or primary in the routing, or the acting
  primary has a recovery that asked for its mark (inductive invariants
  `system_used_ok` and `system_peer_recovery_ok`). Witnesses:
  `a4_recovery_witness` runs r through every phase (once tracked it is a
  replication target and not in-sync; while marking it is in-sync in the
  tracker and still initializing in the routing; then finalized, done and
  started). The A3 and failover witnesses start from its two-copy state. In
  the relocation witness q recovers from p, and once tracked, before it is
  in-sync, q's own engine has processed p's acked write.
- Before M97: when the routing had no primary, `sys_assign_shard_copy` made
  a fresh copy routing primary at the same term, serving and in-sync at
  once, and the node never took over from it (no term rise, no store
  recovery).
- Attempted (M97, primary allocation): `sys_assign_shard_copy` is gone.
  When the routing has no primary, no active copy and an empty in-sync set,
  `sys_master_initialize_primary` assigns a fresh id as an initializing
  primary and bumps the routing term
  (`IndexMetadataUpdater.shardInitialized:53-68`,
  `RoutingNodes.initializeShard:467-488`; D38). The node takes over from it
  only by `sys_recover_from_store` (`IndexShard.recoverFromStore:3009-3016`):
  a new shard with the routing term (`IndexShard` constructor `:464-473`), a
  replica-mode tracker at GCP `NO_OPS_PERFORMED`, an empty engine and durable
  store (`StoreRecovery.internalRecoverFromStore:452-463`), fresh permits, no
  promotion or relocation, listeners off until its post-recovery, and a
  fresh write history (D39, D40). `sys_master_start_primary` starts it once
  the node has taken over and run the post-recovery, which adds it to the
  master's in-sync set (`RoutingNodes.startShard:552-559`,
  `IndexMetadataUpdater.java:71`; D41). `sys_tracker_activate_primary` needs
  the acting primary to be the started routing primary at the routing term
  with no promotion (`IndexShard.updateShardState:682-688`; D42), and
  `sys_start_promotion` needs the promoted copy started (Java asserts it,
  `IndexShard.java:704`; D43). Failing or unassigning a copy keeps the
  master's in-sync set when it would become empty, or when the copy is the
  active primary and no other copy is active
  (`IndexMetadataUpdater.updateInSyncAllocations:262-276`; D44). Reachable
  invariants `system_terms_ok` (the shard's pending term and a promotion's
  term are at most the routing term; D45) and `system_serving_in_sync_ok`
  (active copies are in the master's in-sync set). Theorems:
  `in_sync_never_empty_after_start` (once a copy is active the master's
  in-sync set is never empty again, so no empty-store allocation follows);
  `new_primary_after_start` (after that, a new routing primary is a started
  in-sync copy promoted at a higher term, or the relocation target at the
  same term); `system_step_new_routing_primary` (any new routing primary is
  promoted or freshly allocated at a higher term, or the relocation target);
  `system_step_new_acting_primary` (the node takes over only by a hand-over,
  a store recovery of an initializing routing primary with an empty in-sync
  set, or a relocation handoff). Witnesses: `index_created_witness` (from
  the initial state at term t the master allocates p at t + 1, the node
  recovers it from the empty store and runs the post-recovery, the master
  starts it, it activates), from which the A4 recovery, A3, failover and
  relocation witnesses now start (their terms are positive);
  `a4_reallocation_witness` (a first primary fails while initializing and a
  second copy, allocated from an empty store at t + 2, is taken over at that
  term); `a4_last_copy_failure_witness` (the only, started copy fails, keeps
  its id in-sync, and the in-sync set is never empty again).
- Before M98: a store-recovered primary could accept and ack writes before
  the master started it, because primary permits did not need primary mode
  (A10). If it then failed while initializing, the next empty-store
  allocation's store recovery reset the write history, and those acks were
  gone without any theorem noticing (O14).
- Attempted (M98, primary mode): primary permits and writes need primary
  mode (D47). `sys_permits_try_acquire` grants a permit at once only in
  primary mode, and `sys_primary_write_locked` checks primary mode too,
  because the other copies' replica permits share `sys_permits` (A9, A10)
  (`IndexShard.wrapPrimaryOperationPermitListener:4343-4352`,
  `TransportReplicationAction.java:537-547`). Theorems:
  `primary_permits_need_primary_mode` (on reachable states, a step that
  grants a permit ends in primary mode unless it is the replica permit path;
  delayed permits are released by a relocation step, in primary mode, or by
  the promotion's blocked step, which activates it);
  `system_step_leaves_primary_mode` (a step that leaves primary mode gives
  the shard fresh permits); `unstarted_shard_has_no_writes` (while the
  master's in-sync set is empty the node is not in primary mode and has no
  replication operation, accepted write or acked write; reachable
  invariant `system_unstarted_ok`); `takeover_keeps_writes` (when the node
  takes over as primary it keeps every accepted and acked write, unless it
  hands over to a promoted copy, D23). `index_created_witness` now comes before
  T2 and the T1–T3 non-vacuity witnesses start from it, so the T3 witnesses
  need a positive term and T1's witness uses a public refresh.
- Before M99: the master failed an active primary in one step and promoted
  a replica in another (`sys_master_promote_replica`), so a started replica
  could exist with no primary, and the term rose at the promotion or at the
  next allocation, not at the failure (D25, D38, O5).
- Attempted (M99, failure with promotion): `sys_fail_shard_copy` applies
  `fail_and_promote`. When the active primary fails, the same step promotes
  a started, non-failed copy in the master's in-sync set, if there is one,
  and raises the routing term either way; an initializing primary's failure
  does not raise it (`RoutingNodes.failShard:623-719`, `:705-707`,
  `:721-756`; `IndexMetadataUpdater.shardFailed:90-99`). The step names the
  copy, which stands in for Java's choice by node version (`:410-427`).
  `sys_fail_node_copies` fails a node's copies one at a time in one change
  with the same promotion, and the term ends at most one higher
  (`AllocationService.java:778-814`, `IndexMetadataUpdater.java:141-149`).
  `sys_master_promote_replica` is gone, and `sys_unassign_shard_copy` takes
  only a copy other than the routing's primary
  (`IndexRoutingTable.removeReplica:692-720`; D48). Reachable invariants
  `relocation_target_ok` (a relocation target is not started or failed, and
  the primary is another copy) and `started_primary_ok` (started copies are
  not failed; a started copy, or an initializing copy other than the
  primary, exists only while the primary is started). Theorems:
  `started_copy_has_started_primary` (no reachable state has a started copy
  without a started primary, as Java's
  `ReplicaAfterPrimaryActiveAllocationDecider:29-38` and atomic promotion
  ensure); `failure_promotes_started_copy` (a copy promoted at a failure was
  started and in-sync, is still started and not failed, and the term
  rises); `system_step_routing_term_at_most_one` (no step raises the
  routing term by more than one). `system_step_new_routing_primary` and
  `new_primary_after_start` keep their statements. Witnesses: `a4_failover_witness` fails p and
  promotes r in one step at term t + 1; `a4_reallocation_witness` fails an
  initializing primary without a term rise; `a4_last_copy_failure_witness`
  now also shows the term rising at the failure (t + 2).
- Bar check after M99: (1) the witnesses assume only distinct ids and a
  positive term. The theorems assume reachability and a step, a fail
  step's routing, a started copy, a relocation past its block, or a peer
  copy that some part of the system treats as in-sync. None assumes the
  promotion, relocation or recovery fact it concludes. (2) Each theorem
  rests on an inductive invariant proved over every step:
  `system_terms_ok`, `system_serving_in_sync_ok`, `system_unstarted_ok`,
  `system_used_ok` with `system_peer_recovery_ok`, `system_relocation_ok`,
  `relocation_target_ok` and `started_primary_ok`. (3) Promotion, resync,
  relocation and recovery are reachable only through Java's triggers. A
  new routing primary is a started in-sync copy promoted when the active
  primary failed, or a fresh copy allocated from an empty store, at a
  higher term, or the relocation target at the same term
  (`system_step_new_routing_primary`). The node takes over only by a
  hand-over to the routing primary, a store recovery or a relocation
  handoff (`system_step_new_acting_primary`). A copy is in-sync only after
  its recovery asked for the mark (`peer_copy_in_sync_only_after_recovery`).
  The witnesses reach each of these from index creation with an acked
  write, which the new primary serves and then updates under CAS.
- Limits after M99: (a) Allocation from an existing store (an in-sync
  copy allocated as primary after the last active copy failed) needs a
  durable store per copy, which is crash recovery (A6, D39, O16).
  (b) Recovery's own limits are in B11 and B17: there is no file/operations
  split, history-completeness check or retry for the same id, the
  relocation target's primary engine is still the source's at the handoff,
  and replicas are not reinitialized when a relocation completes (D26, O6,
  O9, O10). A recovery may continue on the source after the master stops
  listing its target, as in Java (D32; O13 resolved). (c) T1–T3 and A3
  cover writes since the last primary change: a promoted copy's takeover
  restarts the write history, so acks surviving a failover need a history
  that spans engines (A9, A6; D23, O4). A relocation keeps the history, so
  T1–T3 hold across it.
- Closed after M99 (agent decision D49, unattended mode): the criterion
  holds, and O5 and O14, which D46 assigned to A4, are resolved (D48,
  D47). The limits belong to the gaps that add the missing parts, as crash
  survival did for A1 and A2 (D14, D17) and later in-sync copies did for A3
  (D21).

### A5. No translog, Lucene write or replica apply in the System write path — **CLOSED** (M100; the primary's after-write location is A7; crash restore from the translog is A6)
- Model: `apply_primary_accept` (`Primary_Write.thy:111-135`) = LCP generate+mark,
  version-map put, auto-id clocks. No translog append; `sys_capture_baseline`
  copies the *old baseline's* translog; `sys_after_write_start` takes a free `loc`.
  `sys_replica`, `replica_apply_step`, `acquire_replica_permit_with_effects`,
  `post_write_refresh`, `lcp_mark_persisted` have no System uses (grep). Replica
  success is an arbitrary `record_replica_response`.
- Java: `InternalEngine.java:1415-1447` — `translog.add`, then map put, then
  `markSeqNoAsProcessed`; replica path `planIndexingAsNonPrimary`, translog add,
  replica `AsyncAfterWriteAction` (REQUEST fsync + refresh) before responding
  (`TransportWriteAction.java:348-366`).
- Why it matters: "acked ⇒ durable on replicas under REQUEST" has no model; the
  ordering translog→map→processed is not represented.
- Fill: translog in the engine record; replica apply/after-write steps; gate
  `Replica_success` on replica after-write.
- Attempted since review (M75): primary engine has `pes_lucene` /
  `pes_translog` / `pes_last_translog_loc`; accept does Lucene → translog
  append → map → mark processed; capture/crash use the primary's
  Lucene/translog.
- Attempted (M87): `sys_replica_apply` runs `replica_apply_step`;
  `Replica_success` only via `sys_replica_apply_success` (apply + record);
  failures via `sys_replication_record_failure`. The applied `op` is a free
  step argument, not the primary's accepted op; one `sys_replica` stands for
  every target.
- Attempted (M88): `res_global_checkpoint`; `sys_replica_permit_acquire` runs
  `acquire_replica_permit_with_effects` with free `op_term`/`gcp`/`msu_marker`
  on the shared `sys_permits`/`sys_terms`; replica apply/success require
  `op_active > 0`.
- Attempted (M89): after-write sync marks primary LCP persisted at the
  processed checkpoint (not the seqnos the sync covered); refresh finish with a
  location runs `post_write_refresh` with a free policy.
- Attempted (M93, for A3): one replica engine per allocation id
  (`sys_replicas`, D20); `sys_replica_apply_success` for write w on copy `aid`
  runs w's own replica op (`replica_op_of_receipt w`: the seqno, term and
  version the primary assigned) on `aid`'s engine. The free
  `sys_replica_apply aid op` step remains, so a copy can still apply an op no
  primary accepted.
- Attempted (M94, for A4): replica ops carry the document content
  (`ro_content`) and each replica engine has a Lucene store (`res_lucene`).
  Applying an op writes Lucene as `InternalEngine` does for non-primary
  origins (index adds or updates the doc, delete removes it; stale and skipped
  ops leave Lucene alone), so a promoted copy's engine holds the documents.
  Recovery replay writes the target's Lucene copy.
- Not met: no replica translog or replica after-write; `Replica_success` not
  gated on replica after-write; after-write `loc` still free (A7); free
  replica ops (above).
- Attempted (M100): each replica engine has its own translog
  (`res_translog`), and the translog holds concrete operations
  (`translog_op_of_replica_op`, as `Translog.Index` / `Delete` / `NoOp`; the
  primary and no-op appends no longer write `undefined`).
  `replica_apply_step` appends the operation on every path Java does
  (applied, stale, already processed) unless its origin is the translog:
  Lucene, then the translog, then the version map and processed
  (`InternalEngine.java:1398-1447`), and persisted at once for an operation
  from the translog (`:1448-1452`). Java's delete puts the version map before
  the translog (`:2500-2514`); within the model's single step the two touch
  different parts of the engine, so the order makes no difference. The free
  `sys_replica_apply` is gone (D46, D50):
  `sys_replica_write` applies a write's own operation
  (`replica_op_of_receipt w`) on a target of the write's live replication
  operation, under a permit, once per copy, and records the copy's
  after-write action in `sys_replica_after_writes aid w`. The action's
  location is the copy's own append; sync is REQUEST with a location and
  refresh is the free `needs_refresh` (A8), both fixed at the write
  (`TransportWriteAction.java:416-439`). Steps sync it (under a permit:
  `replica_sync_translog` syncs up to the location and marks persisted,
  `IndexShard.syncAfterWrite:4656-4660`), fail the sync, refresh, and fail
  the refresh. `sys_replica_respond_success` is the only step that records
  `Replica_success`, and it needs a finished action with no failure
  (`maybeFinish:442-457`) and a permit (`TransportReplicationAction.java:794-799`).
  Where a copy's engine gets the primary engine's state (recovery's tracking
  start, the relocation handoff) the copy keeps the translog of its
  `sys_replicas` entry; a promoted copy's translog becomes the primary
  engine's. At the handoff Java's source keeps the translog its engine had
  as primary, which here stays with the engine the target takes over (D26,
  O6). The actions are cleared where the replication operations are (crash,
  takeover, store recovery).
- Theorems (M100): `system_replica_after_writes_ok` (reachable,
  `system_reachable_replica_after_writes_ok`): an action belongs to a live
  replication operation, its copy has processed the write, the write's own
  operation is in the copy's translog at the action's location, and synced
  there once a REQUEST action's sync finished without failure; and a copy is
  replicated for a write only with a finished action. The A3 invariant
  `system_replication_ok` is now proved with it. Statement of the key theorem:
  ```
  theorem acked_write_durable_on_replicas:
    assumes "system_reachable st" and "w ∈ sys_acked_writes st"
    shows "∃rop. sys_replications st w = Some rop ∧ replication_may_ack rop
             ∧ (∀aid ∈ rop_targets rop.
                  (∃awa. sys_replica_after_writes st aid w = Some awa
                     ∧ after_write_may_respond awa
                     ∧ (awa_durability awa = Durability_request ⟶
                          replica_holds_durably (sys_replicas st aid) (replica_op_of_receipt w)))
                  ∨ (aid ∈ sys_retired_allocations st ∧ aid ∉ rt_in_sync (sys_tracker st)))"
  ```
  where `replica_holds_durably e op` says `op` is in `e`'s translog at a
  location the translog has synced. Non-vacuity: `a5_replica_durability_witness`
  (`Safety.thy`): under REQUEST, after the copy applies the write its action
  waits for the sync, so the copy cannot answer and the write cannot be
  acked; after the sync, the answer, the primary's after-write and the ack,
  the copy holds the write durably.
- Bar check after M100: (1) the premises are reachability and the ack; none
  is a replication, after-write or translog fact. (2) Both invariants used
  (`system_replica_after_writes_ok`, `system_replication_ok`) are proved by
  induction over every system step; the witness reaches the REQUEST case
  from index creation. (3) "acked ⇒ durable on replicas under REQUEST":
  every copy the acked write's operation targeted either was removed from
  in-sync and stays out of it, or finished its own after-write for the
  write, and when that action was REQUEST the write's own operation is at a
  synced location of the copy's translog. The durability is the one the
  copy fixed at its write, as Java's action reads it at construction. The
  translog → map → processed order is in both engines' apply functions.
- Limits: (a) the primary's after-write location is still free and its
  action global (A7). (b) Durable means synced in the copy's translog; no
  step restores a crashed copy from it (A6). (c) A replica's refresh only
  clears its flag; the model has no replica searcher (A8, B18). (d) The
  recovery target keeps its own translog, which lacks the operations copied
  from the primary (B11). (e) The sync marks persisted at the processed
  checkpoint (B19), and the tracker takes processed checkpoints where a Java
  replica reports its persisted one (B14). (f) At a relocation handoff the
  source's replica entry keeps the translog of its time as a replica, not
  the one its engine had as primary (D26, O6).
- Closed after M100 (agent decision D51, unattended mode): the fill is in
  place and the durability criterion holds on reachable states; the limits
  above belong to the gaps named, as for A4 (D49).

### A6. Crash model is detached; durability claims untested — **CLOSED** (M101–M105; the primary's REQUEST durability is A7; restarts of stores outside the own line are B9/B10/B11; acks across failover are A9)
- Model: `System.thy:831-841`, `Crash_Durability.thy:28-66`. `sys_crash` resets
  `sys_primary`, locks, `sys_realtime`; leaves `sys_listeners` (searcher, `rls_allowed`),
  `sys_replication`, `sys_after_write`, `sys_permits`, `sys_tracker`, `sys_terms`.
  `capture_baseline` copies *all* Lucene docs (unflushed ones count as durable);
  `lucene_flush` keeps all docs. `db_lcp_persisted` stays -1 (no `lcp_mark_persisted`).
  Version map restored to `lvm_initial`, no translog replay.
  Since M90/M91 `sys_crash` also resets the replication op and clears write
  receipts, acks and refresh events (so T1/T2 cover acks since the last
  crash); the listener searcher is still kept. Since M93 it clears every
  write's replication operation (`sys_replications`); replica engines,
  the tracker and the retired allocation ids are kept.
- Java: restart from last commit + translog replay; unsynced ASYNC ops are lost;
  in-flight ops/permits die with the node; crashed primary does not keep serving
  at the old term.
- Gap: unsynced docs survive crash; a crashed primary can regenerate seqnos from 0
  over replicated history; REQUEST vs ASYNC difference never shows; Safety proves
  only that the *premise* fails after crash. No "acked survives crash" theorem.
- Fill: committed-vs-uncommitted docs in `Lucene`; crash restores from commit +
  synced translog and marks the copy failed (forcing recovery/promotion).
- Required crash semantics (David, 2026-12-09): a crash resets all in-memory
  state on one node and leaves its durable state in place; it can happen at
  any time; clients do not forget acks they observed, so the ack record
  (`sys_acked_writes`) must survive a crash and T1/T2 must be re-proved across
  crashes for the acks Java keeps.
- Since M92 the crash also sets the ghost `sys_restored_versions` and the primary
  resolves versions from the restored Lucene doc values. Because the crash keeps
  `sys_terms` (and `sys_permits`), writes after it reuse the old operation term,
  and seqnos not captured before it are issued again: the same (seqno, term)
  can name two different writes across a crash, so T3 holds only since the last
  crash (A2).
- Required for A2's crash case (David, 2026-12-10): after a crash the copy takes
  writes again only at a higher primary term, so no (seqno, term) names two
  writes, and T3 is re-proved over a write history that a crash does not clear.
- Since M101 (part 1 of 3, D52):
  - Each copy has a durable store (`sys_stores`). It holds the last commit
    (`capture_baseline`: flushed Lucene, the processed checkpoint, max seqno
    and max unsafe auto-id timestamp, as `commitIndexWriter` writes them).
    A live copy's store also has the synced part of its own translog
    (`translog_durable`); `system_durable_store` is that view.
  - The translog is synced by the primary's after-write sync (up to the
    action's location, still free: A7), by a periodic sync of a live copy's
    whole translog (`sys_primary_translog_sync`, `sys_replica_translog_sync`)
    and by the flush (`sys_primary_flush`, which syncs everything, then
    commits). The in-place `sys_crash` and `sys_capture_baseline` are gone.
  - `sys_crash_primary` (the acting primary) and `sys_crash_replica` (any
    other live copy the master assigned) can fire in any state
    (`crash_enabled`). They write the copy's durable translog into its store
    and add the copy to `sys_crashed_copies`. The primary crash also ends
    the acting primary and resets that node's memory: engine, tracker,
    permits, promotion, relocation, uid locks, realtime map, listeners,
    max-seqno-of-updates, after-write actions and replication operations.
  - A crashed copy takes no step. Each step a copy takes on its own behalf
    requires the copy to be live; the replication failure path still lets
    the primary drop a dead replica.
  - Theorems: `crash_keeps_durable_stores` (the step that crashes a copy
    leaves every copy's durable store unchanged), `crash_resets_primary_node`,
    `crashed_copy_inert` (reachable: a crashed copy stays crashed, never
    acts as primary again, and its engine entry and store do not change),
    invariant `system_crashed_ok`. `a6_crash_durability_witness` is the
    non-vacuity witness: a write acked under ASYNC with no sync is in
    neither the translog nor the commit of the crashed primary's store,
    and with a periodic sync before the crash its operation is in the store.
  - Still open: the write history and acks are cleared at the primary's
    crash (O19), and no crashed copy restarts. M102 adds the store restart
    with local translog recovery and the term bump. M103 keeps acks and
    history across crashes and re-proves T1–T3 there. The primary's own
    REQUEST durability needs A7's location. Acks across failover need A9,
    B9 and B13.
- Since M102 (part 2 of 3, D53):
  - With no routing primary and no started copy, the master allocates an
    in-sync copy as primary from its own store, under the same allocation
    id, and raises the term (`sys_master_initialize_existing_primary`,
    `initialize_existing_primary`; `PrimaryShardAllocator.java:60-66,
    103-123, 162`, `RoutingNodes.initializeShard`, `ShardRouting.initialize`
    with the existing id, `IndexMetadataUpdater.shardInitialized`). O16 is
    resolved.
  - A crashed copy that the master allocated this way restarts from its
    store while no copy acts as primary (`sys_restart_from_store`,
    `system_restart_from_store`; `StoreRecovery.internalRecoverFromStore`,
    `IndexShard.openEngineAndRecoverFromTranslog`):
    - the engine opens on the commit (`store_engine`): checkpoint tracker
      at the commit's max seqno and local checkpoint, empty version map,
      max-seqno-of-updates from the commit and the replayed operations, and
      the translog reopened on its synced operations with a new generation;
    - each store operation above the commit's local checkpoint is replayed
      once, in an order the step picks, with origin LOCAL_TRANSLOG_RECOVERY
      through the non-primary plan, which compares with the version map and
      then with Lucene (`replay_translog_op`, `restart_engine`); a replayed
      operation is not appended again and is persisted at once;
    - the engine flushes, so the store's commit becomes the replayed
      engine's, and the seqno gaps are filled; the auto-id clock is the
      commit's;
    - the shard is new: terms at the routing's term, a replica-mode tracker,
      fresh permits and uid locks, no promotion or relocation, listeners off
      until post-recovery. The copy leaves `sys_crashed_copies`.
  - A promotion closes the acting primary it replaces
    (`system_hand_over_primary`): that copy's store keeps its commit and
    the synced part of its translog, and the copy joins
    `sys_crashed_copies`, as Java's node closes a copy the master removed
    (`IndicesClusterStateService.java:928-943`).
  - The master starts a primary only from a shard created at the routing's
    term (`sys_master_start_primary` needs the shard's pending term to be
    the routing term; `ShardStartedTaskExecutor.java:113-133`), so an older
    shard of a re-allocated id is never started.
  - Theorems: `existing_store_primary_enabled`, `restart_from_store_enabled`
    (needs the store's replay set to be finite, O21; M105 shows it is on
    every reachable state), `restart_replays_store`
    (on reachable states a step that brings a crashed copy back is such a
    restart; afterwards the copy acts as primary at the routing term, its
    translog holds the store's operations in a new generation, every
    operation in the store is processed, a document no replayed operation
    names is the commit's, and the store's commit has the engine's
    documents), `crashed_copy_inert` (a crashed copy changes only by that
    restart), `crash_keeps_durable_stores` and `crash_resets_primary_node`
    (also for the promotion's close), and the invariant `system_idle_ok`
    (with no acting primary there is no primary mode, promotion,
    relocation, replication operation, accepted or acked write), so the
    restart discards no write and `takeover_keeps_writes` keeps its
    statement. `a6_restart_witness` is the non-vacuity witness: a write
    acked and synced before the primary's crash is again visible to a
    realtime get after the restart, and the restarted primary accepts a
    new write at a higher term.
  - Still open (M103): the primary's crash still clears the write history
    and acks (O19), so T1–T3 still cover writes since the last crash; M103
    keeps them across crashes and restarts and re-proves T1–T3 there,
    including that no (seqno, term) names two writes. The restart's global
    checkpoint is `NO_OPS_PERFORMED`, not the translog checkpoint's (O20).
    The gap no-ops write no translog entries (B8).
- Since M103 (part 3; D54 splits A6 into four parts):
  - Two ghost records span the whole run: `sys_history`, every write a
    primary accepted, and `sys_ack_history`, every write a client saw
    acked. No step removes from them (`history_keeps_writes`), so the ack
    record survives every crash, restart and promotion. The engine's sets
    (`sys_accepted_writes`, `sys_acked_writes`, `sys_refreshed_writes`)
    still restart with each engine and lie inside the records
    (`ack_record_in_history`; invariant `system_history_sets_ok`).
  - No seqno and term name two writes of the history
    (`history_seqno_term_unique`; invariant `system_history_terms_ok`). A
    copy enters primary mode only at an operation term above every term in
    the history (`primary_mode_entry_above_history`), because the master
    raises the term when it initializes or promotes a primary
    (`IndexMetadataUpdater.java:53-56, 90-97`), a restarted shard starts
    at that term (`IndexShard.java:464-465`) and a promoted copy bumps to
    it before it activates (`IndexShard.java:727-741`). So once a copy is
    out of primary mode, every write that enters the history later has a
    higher term than every write already in it
    (`writes_after_primary_mode_ends_use_higher_term`); in particular after
    the acting primary crashes or is closed
    (`writes_after_crash_use_higher_term`).
  - Every version a compare-and-set can be checked against comes from the
    history: the version maps, Lucene doc values and translog operations of
    the primary engine, every replica engine and every store
    (`system_provenance_ok`). So the current version of a document is the
    version of a history write (`system_current_version_in_history`).
  - T3 over the history. A compare-and-set naming (s, t) is accepted only
    if the history has an index of the request's id with seqno s and term t
    whose version is the id's current one
    (`seqno_occ_accept_names_history_write`). With internal versioning and
    no expected version that is also enough (`seqno_occ_on_history`). For a
    history write `w`, a compare-and-set naming `w`'s seqno and term is
    accepted iff `w` indexes the request's id and is its current version
    (`seqno_occ_names_history_write`). One naming no history write is
    rejected (`seqno_occ_unknown_rejected`).
  - `a6_history_witness` is the non-vacuity witness. A write acked under
    ASYNC before any sync is lost from the crashed primary's store but
    stays in the ack record. After the restart the shard gives seqno 0 to a
    new write of the same document at a higher term, the history has both
    writes, and a compare-and-set naming the lost write's seqno and term is
    rejected.
  - Still open (M104): T1 and T2 across restarts for the acks whose
    operation is durable in the store the restart reads (O19), and REQUEST
    against ASYNC on replica stores (D52, D54). The primary's own REQUEST
    durability needs A7's location; acks across a failover need A9, B9 and
    B13. O20, O21 and B8 are as after M102.
- Since M104 (part 4, D56):
  - A store is of its copy's own line when, since an empty-store recovery,
    only that copy's primary engine has written it, through its crashes and
    restarts (ghost `sys_own_stores`). The empty-store recovery adds the
    copy and drops the copy that acted before it. A promotion's hand-over
    drops the promoted copy, a relocation handoff drops source and target,
    and the start of recovery tracking drops the target, because their
    engine or store then came from another copy.
  - A restart from a store of the copy's own line keeps, as the ghost
    `sys_kept_writes`, every history write whose operation is in the
    store's translog. Every other restart keeps nothing; a crash of the
    primary, a hand-over and a store recovery end the kept writes with the
    engine. The restart opens the listeners' searcher on the restarted
    engine's Lucene, as Java opens its reader managers on the engine's
    index writer (`InternalEngine.java:329`, `:856-864`), so the
    post-recovery refresh shows the replayed documents.
  - New theory `Restart_Durability`. A store is consistent
    (`store_consistent`) when its translog has one operation per seqno,
    each document of the commit has its operation in the translog at a
    synced location, and a document whose operations are all at or below
    the commit's local checkpoint shows the latest of them. A restart from
    a consistent store shows each history write whose operation the store
    holds, or a later write of its id whose operation the store holds too
    (`restart_kept_shown`). Reachable invariant `system_own_stores_ok`: a
    live copy of its own line is the acting primary, and its engine and
    store agree (`engine_store_ok`) through writes, syncs, flushes and gap
    fills; a crashed copy of its own line has a consistent store.
  - T2 and T1 across restarts (Safety). `restart_keeps_durable_acks`: when
    a crashed copy of its own line restarts, every write of the ack record
    whose operation is in its store becomes a kept write, and a realtime get
    on the restarted primary returns it or a later kept write of its id.
    `restart_keeps_committed_acks`: the same holds for the acked writes the
    store's commit shows, since a consistent store's commit has no history
    write its translog lacks (no translog generation is trimmed, B10).
    `kept_write_realtime_visible` (invariant `system_kept_writes_ok`) and
    `kept_write_search_visible` (invariant `system_kept_search_ok`, once
    the acting searcher has refreshed: the post-recovery refresh, M108)
    give T2 and T1 for the kept writes on every
    reachable state, through later writes, refreshes, syncs and flushes,
    until the engine ends.
  - REQUEST against ASYNC on replica stores.
    `acked_request_write_durable_in_replica_stores`: an in-sync, live
    replica that an acked write targeted has finished its after-write
    action, and under REQUEST its durable store has the write's operation.
    `acked_request_write_survives_replica_crash`: that replica's crash keeps
    the operation in its store. `a6_async_replica_loss_witness`: under
    ASYNC a replica answers before any sync, the write is acked, and the
    replica's crash leaves its store without the operation.
  - Witnesses. `a6_restart_witness` now also exhibits the restart of a
    crashed copy of its own line with a synced ack in its store: the
    restart keeps the write, a realtime get returns it, and after the
    post-recovery refresh a search returns it. `a5_replica_durability_witness`
    shows the REQUEST theorem's premises together on a reachable state.
  - Still open: T1 and T2 across restarts of stores outside the copy's own
    line (a promoted copy's, a relocation target's, a recovery target's).
    There the model, not Java, is wrong: a replica's translog can hold two
    operations with one seqno after a promotion that reissues seqnos (no
    engine rollback, B9; no trim, B10), and a recovery target's store is
    the source's commit with the target's own translog (B11). The primary's
    own REQUEST durability needs A7's location; acks across a failover need
    A9, B9 and B13. O20, O21 and B8 are as after M102.
- Since M105 (part 5, D57):
  - Every translog of the primary engine, of a replica engine and of a
    store holds finitely many operations (`system_translogs_finite`), so
    every store's replay set is finite (`reachable_store_replay_finite`)
    and O21 is resolved. On reachable states the restart needs only its
    own guards (`reachable_restart_enabled`).
  - With no routing primary, no started copy and no acting primary, the
    master can allocate a crashed in-sync copy as primary from its store,
    and the copy restarts in the next step (`crashed_in_sync_copy_restarts`).
    A copy of its own line then keeps every acked write whose operation its
    store holds, and a realtime get returns it or a later write of its id
    (`crashed_copy_restart_keeps_acks`).
- Bar check after M105 (D13):
  1. No premise assumes a conclusion. The crash theorems assume a step that
     crashes a copy. The restart theorems assume the master's and the
     restart's guards: no routing primary, no started copy, no acting
     primary, a crashed in-sync copy. The ack theorems assume an ack in the
     ack record and its operation in the store the restart reads, or an
     acked write, a targeted in-sync live replica and REQUEST.
  2. Reachability does the work. `system_crashed_ok`, `system_idle_ok`,
     `system_history_sets_ok`, `system_history_terms_ok`,
     `system_provenance_ok`, `system_own_stores_ok`, `system_kept_writes_ok`,
     `system_kept_search_ok` and `system_translogs_finite` are each proved
     by induction over every step. Each part has a non-vacuity witness
     from index creation (`a6_crash_durability_witness`,
     `a6_restart_witness`, `a6_history_witness`,
     `a6_async_replica_loss_witness`, `a5_replica_durability_witness`).
  3. The criterion, item by item:
     - "Unsynced docs survive crash": a crash keeps the last commit and the
       synced part of the translog; an unsynced ASYNC ack is in neither
       (M101).
     - "A crashed primary can regenerate seqnos from 0 over replicated
       history": it reissues a seqno only at a higher term, so no seqno and
       term name two writes, and T3 holds over the whole history (M103).
     - "REQUEST vs ASYNC difference never shows": on replicas REQUEST keeps
       an acked write's operation through the replica's crash and ASYNC can
       lose it (M104); on the primary ASYNC loses an unsynced ack and a
       sync keeps it (M101). The primary's own REQUEST guarantee is A7's.
     - "No 'acked survives crash' theorem": `restart_keeps_durable_acks`,
       `crashed_copy_restart_keeps_acks`,
       `acked_request_write_survives_replica_crash`.
     - Fill, "crash restores from commit + synced translog and marks the
       copy failed": the restart replays the synced translog over the
       commit (`restart_replays_store`) and is possible once the master
       allocates the copy (`crashed_in_sync_copy_restarts`); a crashed copy
       takes no step until then.
     - The required semantics: one node's memory resets and its durable
       state stays, at any time (`crash_enabled`,
       `crash_resets_primary_node`, `crash_keeps_durable_stores`); the ack
       record survives every crash (`history_keeps_writes`); T1 and T2 hold
       across restarts for the acks a store of the copy's own line keeps
       (M104); after a crash writes use a higher term (M103).
- Limits: (a) the primary's own REQUEST durability needs the after-write
  location tied to the write (A7; proved in M106, D58). (b) T1 and T2 across restarts of a
  promoted copy's, a relocation target's or a recovery target's store:
  there the model, not Java, is wrong, and the fix is the engine rollback,
  the translog trim and the recovery target's own translog (B9, B10, B11;
  O19). (c) Acks across a failover need A9, B9 and B13 (O4). (d) The
  restart's global checkpoint is `NO_OPS_PERFORMED` (B19, O20). (e) Gap
  no-ops write no translog entries (B8). (f) The kept writes come from the
  translog alone, which holds while nothing trims it (B10).
- Closed after M105 (agent decision D57, unattended mode): the fill is in
  place and the criterion holds on reachable states for stores of the
  copy's own line; the limits above belong to the gaps named, as for A4
  (D49) and A5 (D51).

### A7. After-write action is free-floating — **CLOSED** (M106; the refresh policy and `needs_refresh` are A8's; the permit a write holds through its action is A10's)
- Model: `System.thy:872-893`, `Write_Durability.thy:36-90`. `loc`, `needs_refresh`,
  policy chosen freely; `sync_after_write` clears `sync_pending` even if
  `translog_sync_up_to` was a no-op (loc not in log); no step resets
  `sys_after_write`; failure branches (`sync_after_write_fail`,
  `after_write_fail_refresh`) have no System step; `sys_set_durability` can flip
  mid-write.
- Java: `TransportWriteAction.java:400-500` — one `AsyncAfterWriteAction` per
  request, `sync`/`needsRefreshAction` fixed at construction, location from the
  engine result; failures fail the response.
- Fill: tie to the accepted write's seqno/location; reset per request; require
  `synced_covers loc` for ack under REQUEST.
- Since M100 (A5) each copy has a per-write action
  (`sys_replica_after_writes aid w`) whose location is the copy's own
  append and whose sync is fixed when the copy writes, with sync and
  refresh failure steps that block the copy's success; under REQUEST a
  finished action means the location is synced (`system_replica_after_writes_ok`).
  The primary's `sys_after_write` is unchanged: one global action with a free
  location, `needs_refresh` and translog snapshot.
- From A6 (D57): once the primary's location is the write's own, prove the
  primary's counterpart of `acked_request_write_survives_replica_crash`:
  under REQUEST an acked write's operation is in the acting primary's
  durable store, so the primary's crash keeps it and
  `restart_keeps_durable_acks` applies to it.
- Since M106 (D58):
  - The primary keeps one after-write action per write
    (`sys_primary_after_writes w`). It starts once
    (`sys_after_write_start`): after the write is accepted and its
    replication operation exists, before its ack, with a permit held, at a
    location that holds the write's own operation in the primary's
    translog, as `WritePrimaryResult.runPostReplicationActions` builds it
    with the primary result's location (`TransportWriteAction.java:304-322`)
    after the replica requests are sent (`ReplicationOperation.java:194-203`).
    Its durability is read when it starts and stays fixed, as Java fixes
    `sync` in the constructor (`TransportWriteAction.java:433`). The ack of
    `w` reads `w`'s own action; with none it needs ASYNC, since Java's
    action under ASYNC with no refresh finishes as soon as it runs
    (`:459-467`). The global `sys_after_write` and its clear step are gone;
    the hand-over, store recovery, restart and crash drop every action
    with the engine's writes.
  - The sync step syncs the primary's translog up to the action's location
    and marks the processed checkpoint persisted, with a permit held
    (`IndexShard.syncAfterWrite`, `IndexShard.java:4656-4660`). New steps
    fail the sync or the refresh; a failed action fails the write's
    response (`maybeFinish`, `TransportWriteAction.java:442-457`;
    `ReplicationOperation.java:216-230`).
  - Every reachable translog is bounded: its operations and its synced
    point lie before its next location (`system_translogs_bounded`, which
    replaces M105's invariant; `system_translogs_finite` follows from it).
    So a primary append never lands on an existing location.
  - Reachable invariant `system_primary_after_writes_ok`: an action's write
    is accepted, its location holds the write's operation, a REQUEST
    action whose sync finished without failure has its location synced,
    and an acked write's action may respond.
  - Safety: `acked_request_write_durable_on_primary`,
    `acked_request_write_survives_primary_crash`,
    `acked_request_write_kept_by_primary_restart` (a store of the primary's
    own line, down for any number of steps), and
    `failed_primary_after_write_not_acked` with
    `failed_primary_after_write_stays_failed`.
    `a5_replica_durability_witness` (2) now also has the primary's REQUEST
    action for the acked write, and (3) is a reachable state where the
    replica has answered but the primary's REQUEST sync is pending, so the
    write cannot be acked.
- Bar check after M106 (D13):
  1. No premise assumes a conclusion. The durability theorems assume
     reachability, an acked write, its primary action with durability
     REQUEST and the acting primary; then a step that crashes it, and for
     the restart a run that keeps it down and a step that revives it. The
     failure theorems assume a failed action. None assumes a synced
     location or a store holding the operation.
  2. Reachability does the work. `system_primary_after_writes_ok` and
     `system_translogs_bounded` are each proved by induction over every
     step; the primary write case needs the bounded translog for a fresh
     location. `a5_replica_durability_witness` (2) has every premise of
     `acked_request_write_durable_on_primary` on one reachable state, and
     (3) shows the primary's REQUEST sync blocking an ack the replicas
     allow.
  3. The criterion, item by item:
     - "`loc` chosen freely": the start guard and the invariant tie the
       location to the write's own operation.
     - "`sync_after_write` clears `sync_pending` even if
       `translog_sync_up_to` was a no-op": the location holds the
       operation, so the sync covers it (`translog_sync_up_to_covers`).
     - "No step resets `sys_after_write`": actions are per write and are
       dropped with the engine's writes.
     - "Failure branches have no System step": `sys_after_write_sync_fail`
       and `sys_after_write_refresh_fail`; a failed action stays failed and
       its write is not acked.
     - "`sys_set_durability` can flip mid-write": the action's durability
       is fixed when it starts.
     - Fill, "require `synced_covers loc` for ack under REQUEST":
       `reachable_acked_request_primary_synced`.
     - From A6: the three durability theorems above.
- Limits: (a) `needs_refresh` and the policy at the refresh step stay free,
  and the ack with no action under ASYNC presumes no refresh is needed
  (Java's `needsRefreshAction` is `policy != NONE`, `:426`); A8 ties both
  to the request's policy (O23). (b) A write holds no permit of its own:
  the start and the sync check that some permit is held, and a write whose
  action has not started can pass the relocation drain (A10, O7). (c)
  After an fsync failure Java fails the engine at the next translog append
  (`ReplicationOperation.java:220-222`); the model fails only the response,
  and its crash and shard-failure steps stand for the engine failure (the
  translog's tragic close is B19's). (d) No one witness run chains a
  REQUEST ack, the primary's crash and its restart: the REQUEST ack is
  witnessed (`a5_replica_durability_witness`), and a one-copy crash and
  restart under ASYNC with a sync (`a6_restart_witness`).
- Closed after M106 (agent decision D58, unattended mode): the fill is in
  place and the criterion holds on reachable states; the limits belong to
  A8, A10 and B19.

### A8. Ack not coupled to refresh policy (T1's central obligation absent) — **CLOSED** (M107; per-copy listeners and read-allowed flags are A9's; replica refresh and the listener list are B18's)
- Model: WAIT_UNTIL/IMMEDIATE can be acked with `needs_refresh=False`, or after
  `finish_refresh` with no EXTERNAL refresh ever done. `post_write_refresh`,
  `add_refresh_listener`, `advance_synced_through` unused in System.
- Java: `PostWriteRefresh.java:45-89`, `AsyncAfterWriteAction` — WAIT_UNTIL waits
  for the listener, IMMEDIATE for `externalRefresh`.
- Fill: carry policy + location in the action; finish only when covered.
- Since M107 (D59):
  - A write carries its request's refresh policy (`pwr_refresh_policy`,
    `wr_refresh_policy`). The primary's and each replica's after-write
    action needs a refresh exactly when the policy is not NONE
    (`TransportWriteAction.java:426`, `:488-498`): `sys_after_write_start`
    and `sys_replica_write` take `needs_refresh` from it. With no primary
    action an ack needs ASYNC and policy NONE (O23).
  - The primary's refresh step follows the policy
    (`PostWriteRefresh.refreshShard`, `PostWriteRefresh.java:43-76`).
    `sys_after_write_refresh_immediate` refreshes the external reader
    (`immediate`, `:92-94`). `sys_after_write_refresh_wait_until` finishes,
    while reads are allowed, only once the write is refreshed, that is once
    an external refresh ran after the write was accepted; while reads are
    not allowed it finishes at once (`waitUntil`, `:96-102`;
    `IndexShard.addRefreshListener`, `IndexShard.java:4998-5020`;
    `RefreshListeners.addOrNotify`, `RefreshListeners.java:132-167`).
    `RefreshListeners` is an external refresh listener
    (`IndexShard.java:4281`), and the write's location is assigned when it
    is accepted, so this is Java's "location at or before the last
    refreshed location".
  - Reachable invariant `system_refresh_policies_ok`: while reads are
    allowed, a primary action whose write's policy is not NONE and whose
    refresh finished without failing has its write refreshed, and so does
    every acked write whose policy is not NONE.
  - Safety: `finished_refresh_covers_write_on_reachable`,
    `acked_refresh_policy_refreshed_on_reachable`,
    `acked_refresh_policy_search_visible_on_reachable` (T1 with the policy
    in place of the refreshed premise) and its index corollary;
    `system_refresh_without_after_write_blocks_ack` and
    `system_pending_refresh_blocks_ack`; `a8_refresh_policy_witness`.
- Bar check after M107 (D13):
  1. No premise assumes a conclusion. The theorems assume reachability, an
     acked write (or a primary action that finished its refresh without
     failing), a policy other than NONE, and reads allowed. None assumes
     the write refreshed or visible.
  2. Reachability does the work. `system_refresh_policies_ok` is proved by
     induction over every step; it needs the start to take `needs_refresh`
     from the policy, the WAIT_UNTIL guard, the IMMEDIATE refresh, the
     no-action ack's NONE, and the post-recovery refresh of every accepted
     write. `a8_refresh_policy_witness` holds for each policy other than
     NONE: (1) a reachable state where the write's refresh is pending,
     reads are allowed, the write is not refreshed and it cannot be acked;
     (2) a later reachable state where it is acked with reads allowed and
     search returns its content; (3) a reachable state with every premise
     of `finished_refresh_covers_write_on_reachable`.
  3. The criterion, item by item:
     - "WAIT_UNTIL/IMMEDIATE can be acked with `needs_refresh=False`":
       `needs_refresh` comes from the policy, and a write with no action
       needs NONE to be acked.
     - "or after `finish_refresh` with no EXTERNAL refresh ever done":
       IMMEDIATE's finish is an external refresh, and WAIT_UNTIL's needs
       one since the write while reads are allowed
       (`acked_refresh_policy_refreshed_on_reachable`).
     - "`post_write_refresh`, `add_refresh_listener`,
       `advance_synced_through` unused in System": `post_write_refresh` has
       been the refresh step's effect since M89 and is now IMMEDIATE's.
       WAIT_UNTIL's listener is modelled by its firing condition, so the
       listener list and `rls_synced_through` stay abstract (B18); they
       only steer the forced refresh, whose listener cap is already free.
     - Fill, "carry policy + location in the action; finish only when
       covered": the policy is the write's, the location the action's
       (M106), and `finished_refresh_covers_write_on_reachable`.
- Limits: (a) While reads are not allowed an acked WAIT_UNTIL or IMMEDIATE
  write need not be refreshed, as in Java; the post-recovery refresh that
  allows reads refreshes it. The model's post-recovery is one step, so a
  WAIT_UNTIL listener never waits for one in progress, as Java's may
  (`IndexShard.java:2182-2187`, `:4998-5020`). The model has one listener set, the acting
  primary's: after a failover the promoted copy keeps the old primary's
  listeners, or after a crash has reads disallowed until
  `sys_primary_post_recovery`, where Java's promoted shard has its own,
  already allowed (A9). (b) A replica's refresh only clears its flag;
  replicas have no searcher (B18). (c) Unpromotable shards
  (`refreshUnpromotables`, `sendUnpromotableRequests`) are not modelled
  (B18, `Rare_Paths`). (d) As for T1, the theorems cover the acting
  engine's writes since its last change (A6, A9).
- Closed after M107 (agent decision D59, unattended mode): the fill is in
  place and the criterion holds on reachable states; the limits belong to
  A9 and B18.

### A9. Components are private copies, not coupled to the engine Safety reads — **CLOSED** (M108–M112; takeovers by copies outside the line are B9/B10; the deposed primary is B9/B13; per-copy permits are A10; per-copy searchers are B18; the auto-id clock is B2)
- Promotion (`pps_lcp`), Recovery (`rec_lcp`, `rec_version_map`, `rec_target_lucene`),
  Relocation (`rel_searcher`, `rel_listeners`, unused `rel_tracker`) are copies.
  Gap-fill, resync, recovery and handoff never touch `sys_primary`/`sys_replica`.
  `sys_recovery_post_recovery` *overwrote* `sys_listeners` with
  `rec_listeners` (the only way `rls_allowed` became true), erasing searcher
  history. Since M90's snapshot it only enables the existing `sys_listeners`,
  and `sys_primary_post_recovery` models the primary's own `postRecovery`
  (`IndexShard.java:2182-2215`: refresh, then read-allowed). Still conflated: a
  peer target's post-recovery enables the primary's listeners (in Java the
  source primary is already started), and the target's own listeners stay a
  private copy in `rec_listeners`. Two unrelated trackers: `sys_tracker` vs `srv_tracker` in `sys_routing`;
  `system_gcp_ok` is only about `sys_tracker`; `fail_shard_copy`/recovery do not
  feed it.
- Why it matters: "no lost acked writes across failover/recovery/relocation" is
  not stated, let alone proved.
- Fill: per-allocation-id engine map; one tracker; roles/data move between them.
- Since M93 (A3) replica engines are per allocation id (`sys_replicas`), but
  recovery, resync and promotion do not use them yet. The replication group
  reads the routing view (`srv_assigned`, `srv_primary`), not the routing
  table `sys_tracker` last applied, and the replica permit is still the
  shared `sys_permits`.
- Since M94 (A4) promotion uses them: the promoted copy's replica engine
  becomes `sys_primary` (`pps_lcp` is gone), gap fill and the resync start
  read that engine, and the group skips the acting primary `sys_primary_aid`
  rather than the routing primary (D24). Still open here:
  (a) at a primary change the per-write history (accepted, acked and
  refreshed writes and their replication operations) resets (D23, O4), so
  T1–T3 and A3 hold for writes since the last primary change; "acked writes
  survive failover" needs that history to span engines, and for copies that
  joined in-sync after a write's group was sampled it also needs B11/B12;
  (b) `sys_listeners` (searcher, `rls_allowed`) stays at handover, so the new
  primary inherits the old primary's searcher (B18);
  (c) the replica engine keeps no translog or auto-id clock, so the new
  primary starts with an empty translog and initial auto-id state (A5, B2).
  Since M100 the replica engine has its own translog, which becomes the
  new primary's; the auto-id clock is still initial (B2);
  (d) the old primary is gone at handover: Java's deposed primary can keep
  running at the old term until it learns the new routing, and its
  replication to a copy with the newer term fails the term check (B9, B13).
  Recovery and resync still act on private copies.
- Since M95 (A4) relocation uses them too. `Relocation` keeps only its phase
  and target; `rel_searcher`, `rel_listeners`, `rel_tracker` and
  `rel_inflight` are gone. The block is on the shared `sys_permits`, the
  handoff flag on `sys_tracker`, and the end of the handoff moves
  `sys_primary_aid` to the target, gives the tracker the target's primary
  context and puts the source's engine into `sys_replicas` as the target's
  replica. The target's primary engine is the source's engine (D26, O6), so
  the engine, `sys_realtime`, `sys_listeners` and the per-write history carry
  over: unlike failover, relocation does not restart the history, and T1–T3
  and A3 hold across it. That rests on recovery giving the target every
  operation the source processed (B11, M96). The target's own entry in
  `sys_replicas` is not read while it is the acting primary. Items (a)–(d)
  above are unchanged.
- Since M96 (A4) recovery uses them too. `Recovery` keeps only a per-target
  lifecycle (phase, failed flag, source, primary relocation); the file and
  translog copies (`rec_lcp`, `rec_version_map`, `rec_target_lucene`,
  `rec_listeners`) are gone. Recovery reads the acting primary's tracker and
  permits and the routing, tracks and marks the target in `sys_tracker`,
  and builds the target's engine in `sys_replicas`. A target's post-recovery
  no longer touches the primary's listeners: `sys_recovery_post_recovery`
  and the `system_guarantee_holds` conjunct
  `system_listeners_allowed_after_recovery` are gone, and the primary
  enables its own listeners in `sys_primary_post_recovery` (D37). A
  replica's own searcher and listeners are not modelled (B18).
  `srv_tracker` stays the master's in-sync view; the acting
  primary applies it with `sys_tracker_update_from_master`. Items (a)–(d)
  above are unchanged; resync still sends seqno sets (B10).
- Since M108 item (b) is fixed. A takeover gives the new primary the
  promoted copy's own searcher, as Java keeps the copy's engine
  (`IndexShard.java:751`, `InternalEngine.java:329`): the listeners hold a
  searcher over the promoted copy's Lucene store, reads are allowed and no
  listener waits (`takeover_reads_promoted_engine`). It shows nothing until
  the next external refresh; Java's shows the copy's last refresh as a
  replica (B18). The takeover keeps, as the new engine's kept writes, the
  history writes the promoted engine covers: its realtime get and Lucene
  show the write or a later history write of its id
  (`takeover_keeps_covered_writes`; T1 after the next refresh,
  `kept_write_search_visible`). Item (a) is still open: which acked writes
  the promoted engine covers. D60 scopes it to takeovers by copies that need
  no rollback (B9, B10) and pulls B3's replica half forward.
- Since M109 a copy's append-only shortcut is sound for the current line.
  Each replication request carries the primary's max seqno of updates and
  deletes, which the primary advances as Java does, and the copy advances
  its own to it before planning (D61). The Engine javadoc's invariants are
  proved (`replicated_write_msu_covers_earlier_writes`,
  `replicated_write_msu_below_seq_no`), and with them that a copy appends a
  write only once it has applied every earlier write on the document and
  the document is not live (`replica_append_only_has_no_gap`), and never
  after applying a later write on it
  (`replica_no_append_only_after_later_write`); `a9_msu_witness` reaches
  the premises. Item (a) is still open: that each copy of the line covers
  the acked writes it applied (M110), and that a takeover by a copy that
  needs no rollback keeps every acked write (M111).
- Since M110 each copy of the acting primary's line shows the writes it
  processed. A ghost set, `sys_line_copies`, holds the copies that agreed
  with the new primary engine when the line started (processed nothing
  above its max seqno, resolve every document as it does, cover its kept
  writes) and those that recovered from the line's primary since (D62). On
  reachable states each of them covers every accepted, and so every acked,
  write it processed (`line_copy_covers_processed_writes`,
  `line_copy_covers_acked_writes`) and every kept write
  (`line_copy_covers_kept_writes`); a copy that takes over is a copy of the
  line it starts (`promoted_copy_in_new_line`). Copies outside the set need
  Java's rollback and resync (B9, B10); `a9_line_copies_witness` has one.
  Item (a) is still open: that a takeover by a copy of the line keeps every
  acked write (M112).
- Since M111 each write's replication reaches every started copy. Four of
  Java's orders are now step premises (D63):
  - a fail-shard or mark-stale completes only once the master has the copy
    neither in-sync nor initializing (`ShardFailedTaskExecutor.java:83-148`;
    the master's term check is not modelled, B13);
  - both activations of primary mode need the tracker's in-sync set to hold
    the master's, other than the copy itself (`IndexShard.java:634-636`
    before `:686` and `:741`);
  - the master starts the routing's primary only as a primary
    (`ShardStartedTaskExecutor.java:113-136`);
  - a peer recovery starts only from a source at the routing's term
    (`PeerRecoverySourceService.java:186-189`, `IndexShard.java:682-727`).

  On reachable states (`system_started_copies_ok`, theory `Started_Copies`)
  a retired copy is never in the master's in-sync set, started or
  initializing (`retired_copy_never_started`). In replica mode nothing is
  accepted, replicated or acked (`replica_mode_writes_nothing`). In primary
  mode the tracker tracks every started copy
  (`primary_tracks_started_copies`), so the step that creates a write's
  replication operation targets every started copy other than the acting
  primary (`new_replication_targets_started_copies`);
  `a9_started_copies_witness` reaches it. Item (a) is still open: that every
  started copy processed every acked write, so that a takeover by a copy of
  the line keeps them all (M112).
- Since M112 item (a) is fixed for takeovers by copies of the line (D64).
  On reachable states (`system_reachable_acked_copies_ok`, theory
  `Acked_Copies`) each write's replication operation targets every started
  copy and every tracked initializing copy other than the acting primary,
  unless that copy has processed the write, and each of those copies has
  processed every acked write (`acked_write_on_started_copies`,
  `acked_write_on_tracked_copies`). A takeover by a started copy of the
  line other than the acting primary keeps every acked write and every
  kept write as a kept write (`takeover_keeps_acked_writes`). A realtime
  get on the new primary shows each of them or a later write of its id
  (`takeover_acked_writes_visible`), and once the new primary has
  refreshed, a search shows each unless a later kept or accepted write
  supersedes it (`kept_write_search_visible`). A relocation handoff keeps
  the line, so acked writes stay acked and T2 holds for them on the
  target (`relocation_keeps_acked_writes`). `a4_failover_witness` (4)
  reaches the takeover's premises with an acked write, and (5) refreshes
  the new primary and finds the acked write by search. A9 is closed. Its
  limits are other gaps':
  - takeovers by copies outside the line need rollback and resync (B9,
    B10); Java also restores a rolled-back copy's history from its
    translog when it is promoted (`IndexShard.java:744-756`);
  - the deposed primary stops at the takeover (B9, B13);
  - the new primary's search shows nothing until its first refresh, and a
    replica's own searcher and listeners are not modelled (B18);
  - the new primary's auto-id clock starts initial (B2);
  - the replica permit is still the shared `sys_permits` (A10);
  - the replication group reads the master's routing, not the routing the
    tracker last applied (B12, B13).

  T1–T3 and A3 hold per line; an acked write of an earlier line survives
  as a kept write. Restarts are A6's.
- Follow-up M113 (O3, D65): a completed fail-shard or mark-stale no longer
  edits the primary's tracker. The primary drops the copy when it applies
  the master's routing (`update_from_master`, as
  `ReplicationTracker.updateFromMaster`, `ReplicationTracker.java:1172-1180`),
  and that update refuses no retired id. Until then the copy stays in the
  tracker's in-sync set and in later writes' groups, as in Java, whose
  replication group drops a copy only there (`:1210-1211`).
  `a3_replication_witnesses` (3) reaches an acked write whose removed copy
  is out of the master's in-sync set and still in the tracker's, and (5)
  the routing update that drops it. The theorems above did not change.

### A10. Primary write is unguarded by term, permits, tracker mode, routing, relocation — **OPEN**
- `sys_primary_write_locked` takes a free `pt`; no `pts_operation`, permit,
  `rt_primary_mode`, `srv_primary` or relocation check (writes remain possible
  after `relocation_complete_handoff`). Stored `lvv_primary_term` can go
  backwards. Permits/terms (M66/M67/M69/M70) are proved on islands:
  `sys_permits_*` don't constrain writes; `acquire_replica_permit_with_effects`
  unused; relocation drain uses its own `rel_inflight`, not `sys_permits`.
- Java: `TransportReplicationAction.java:526-545` (term equality + permit +
  `isPrimaryMode`), `IndexShard.java:4337`.
- Attempted since review (M76): write step requires `op_active > 0` and
  `primary_op_term_bounded pt` (`pt ≤ pts_operation`; stale `pt` still
  accepted, see A2).
- Attempted (M88): replica permit effects reachable via
  `sys_replica_permit_acquire`; replica apply gated on `op_active > 0` of the
  shared `sys_permits`.
- Attempted (M92): the write step requires `pt = pts_operation`, so the
  stored term is the operation term at acceptance; accepted terms are monotone
  in seqno on reachable states (`system_occ_history_ok`, A2), so the stored term
  no longer goes backwards between crashes.
- Not met: the write does not check the node's routing entry or the
  request's allocation id (`TransportReplicationAction.java:508-525`; the
  model's client reaches the acting primary directly), and the request term
  is not checked against the pending term separately (the write and
  `bump_terms_under_block` are atomic, B15). Primary mode is checked since
  M98 (below).
- Also (M93, A3): a write's replication operation holds no primary operation
  permit, so its steps can interleave with a term bump. Java holds the permit
  until the whole `ReplicationOperation` completes, so `blockOperations` waits
  for it.
- Also (M94, A4): the group skips the acting primary `sys_primary_aid`,
  which a store recovery, a hand-over or a relocation handoff sets (the
  first activation set it before M97). A write before the node has taken
  over from any copy samples a group that can contain the routing primary
  itself. After a promoted copy
  takes over and before its blocked section runs, a write can still be
  accepted on its engine at the old operation term (permits restart empty but
  can be acquired). Java refuses both (`ShardNotInPrimaryModeException`,
  `IndexShard.java:4345-4349`, and a request at the new term waits for the
  bump); the primary-mode refusal this gap asks for removes both. Since M98
  both are gone: before any takeover, and after a hand-over until its
  blocked step, the tracker is in replica mode, so no permit is granted at
  once and no write runs.
- Since M95 (A4): relocation blocks the shared `sys_permits`. While the block
  is queued new permits are delayed, and from the drain until the relocation
  ends no permit is active, so no write is accepted
  (`relocation_blocks_writes`). After the handoff the target is the acting
  primary and writes run on it; Java's relocated source forwards them
  (`TransportReplicationAction.java:565-585`), the model's client reaches
  the acting primary directly. The drain also waits until every accepted
  write's replication and after-write are done (`system_writes_finished`).
  This stands in for the permit a Java write holds until its
  `ReplicationOperation` and post-write actions finish (D28, O7); the general
  coupling (M93 note above) is still open.
- Since M97 (A4): a copy recovered from an empty store accepted and acked
  writes before the master started it, since nothing checked primary mode;
  if it failed while initializing, a second empty-store allocation's store
  recovery reset the write history and lost them (O14). Java refuses the
  permit (`IndexShard.java:4345-4349`).
- Since M98 (A4, D47): primary permits and writes need primary mode, ahead
  of the rest of this gap, because A4 needs it. `sys_permits_try_acquire`
  grants a permit at once only in primary mode, and the write checks
  primary mode as well, because the other copies' replica permits share
  `sys_permits` (A9). `primary_permits_need_primary_mode`: every step that
  grants a permit, other than the replica permit path, ends in primary
  mode; `system_step_leaves_primary_mode`: leaving primary mode resets the
  permits. Nothing is accepted or acked before a copy has started
  (`unstarted_shard_has_no_writes`). Still open here: a write holds no
  permit through its replication (M93 note above), and nothing links a
  write to the permit it holds, so while the shard is in primary mode a
  replica permit can stand in for a primary one.

### A11. Message_Bag / A3 is inert
- `Message_Bag.thy:11` opaque payloads; `drop_message = deliver_message`; no step
  consumes a delivered message; replication/recovery/resync don't go through it.
  A3 ("delay/reorder/duplicate/drop") adds no adversary. Java retry
  (`RetryableAction`) and idempotence-by-seqno are not exercised.

### A12. Dead / weakly-connected theories and lemmas
- `Retention_Leases`, `Rare_Paths` imported by no theory; `Safe_Commit` only by
  Recovery/Safety; `Predicates.thy` opaque constants unused (README §4 frozen
  shapes ≠ what Safety proves). Many Safety lemmas are record-update frame lemmas
  or restatements of component lemmas under `system_*` names.
- Docs overstate: README/TRACEABILITY claim M65–M73 "done" and DESIGN §3 "one
  shared-object effect per step"; the primary write is one atomic step.
- Since M96: `Recovery` no longer imports `Safe_Commit` (its starting-seqno
  helpers went with the private recovery copy), so only `Safety` imports it.

---

## B. Java behaviours missing or different (Medium/High, component-level)

### B1. OCC accepts `ifSeqNo`/`ifPrimaryTerm` against a delete tombstone (High) — **OPEN**
- `Primary_Write.thy:61-68` `primary_if_seq_ok` compares `lvm_get` values, which
  include `Delete_version`. Java `InternalEngine.java:2121-2133` (index) and
  `:2623-2633` (delete): `ifSeqNo != UNASSIGNED && currentNotFoundOrDeleted` ⇒
  version conflict regardless of match. The model can resurrect a deleted doc;
  `seqno_occ_correct` (`Safety.thy:20-60`) encodes this. Fill: require
  `¬ live_not_found_or_deleted` when `if_seq_no = Some`. *Spot-checked: model code
  matches the description.*
- Attempted since review (M74): `primary_if_seq_ok` requires
  `¬ live_not_found_or_deleted` when `if_seq_no = Some`; Safety lemmas updated.
  Lookup is still version-map-only (B5).
- Attempted (M92): the check reads the resolved current version
  (`current_not_found_or_deleted`), version map else Lucene doc values (B5).

### B2. Append-only (auto-id) decision discarded on the primary (High) — **OPEN**
- `apply_primary_accept` drops the `lucene_index_mode` from `primary_auto_id_step`
  (`Primary_Write.thy:107-135`). Java (`IE:2067-2108`) skips `enforceSafeAccess`,
  `resolveDocVersion` and OCC, uses version 1, stores nothing via
  `maybePutIndexUnderLock` when the map isn't in safe-access mode, and does **not**
  advance MSU (`IE:1388-1391`). `lvm_maybe_put_index`/`lvm_enforce_safe_access`
  never called from primary/System paths. Consequence: the unsafe-map get path is
  never exercised for primary-written docs.
- Attempted since review (M77): `Lucene_add_document` ⇒ `lvm_maybe_put_index`,
  else `lvm_put_index`; MSU not advanced for append-only (M75).
- Not met: append-only still runs full OCC (Java skips resolve/OCC on the
  optimized path); `lvm_enforce_safe_access` not called from the primary plan;
  System LVM refresh (B4) still needed to exercise the unsafe get.
- Since M94 (A4): a promoted engine starts with `auto_id_initial`. Java's
  replica engine tracks the auto-id timestamps of the ops it applies "in case
  this replica becomes primary" (`planIndexingAsNonPrimary` →
  `mayHaveBeenIndexedBefore`, `IE:2172-2177, 2290-2302`), so after promotion
  a retried auto-id request is not taken as a safe append. The replica engine
  record has no auto-id state.

### B3. Primary MSU not coupled to writes (High) — **OPEN**
- `sys_advance_msu` is a free step; `primary_engine_state` has no MSU. Java
  advances it for every non-append index/delete (`IE:1388-1391, 1808-1811, 2482`).
  The replica append-only optimisation is sound only if primary MSU ≥ seqno of
  every update/delete issued; the model neither assumes nor proves it. Replication
  requests don't carry the primary's MSU.
- Attempted since review (M75): `pes_msu` on the primary, advanced on delete /
  non-`Lucene_add_document`.
- Not met: free `sys_advance_msu` remains; replication requests don't carry
  the primary's MSU (the M88 replica permit step takes a free `msu_marker`).
- Since M109 (D61, pulled into A9 by D60): the primary advances `pes_msu`
  by Java's rule, for a delete or an index that updates a live document
  (`toAppend`, `IE:1388-1391`), not for every explicit-id index; each
  replication request carries the MSU sampled when the write is marked
  applied, and the copy advances to it before planning
  (`IndexShard.java:4575-4576`).
  The Engine javadoc's I1 and I2 are proved for the current line
  (`system_msu_ok`), with the copy-side conclusions. Still not met: the
  global `sys_msu` and its free `sys_advance_msu` (no engine reads them) and
  the permit step's free `msu_marker`, which only raises a copy's MSU.

### B4. Realtime-get unsafe-map path and refresh/version-map handoff missing (High)
- `lvm_before_refresh/after_refresh` used by no System step or refresh def;
  entries never leave `current`, so `realtime_get` always takes the first branch.
  `lvm_safe_generation_for_gets`/`lvm_note_unsafe_generation_for_gets` unused.
  Java `getVersionForRead` (`IE:1183-1243`) does `refreshInternalSearcher` +
  `enforceSafeAccess` when unsafe; `refreshIfNeeded(source, seqNo)`
  (`IE:4368-4377`); `LiveVersionMap.java:278-306`. The key hazard (entry dropped
  after refresh ⇒ doc must be in INTERNAL searcher) is never exercised; T2 for
  append-only writes is excluded by the premise.

### B5. Version-map-only OCC lookup: no Lucene fallback, no gcDeletes/tombstone pruning (Medium)
- Java `resolveDocVersion` (`IE:1158-1187`) falls back to `loadDocIdAndVersion`;
  tombstones older than `gcDeletes` count as not found (`:1181`); `pruneTombstones`
  (`:2660-2680`). Model: after crash/refresh the map is empty ⇒ all `ifSeqNo`
  rejected and versions restart at 1; Java would accept for existing docs.
- Attempted (M92): Lucene keeps per-doc doc values (`lucene_meta`: seqno,
  primary term, version); `resolve_doc_version` reads the version map, else the
  doc values; a crash restores the doc values with the commit, so CAS and
  versions continue from the restored docs.
- Not met: no `gcDeletes` expiry or `pruneTombstones` (System never prunes the
  map, B4). For a CAS an expired tombstone and a kept one both reject, so T3 is
  unaffected; external versioning against an expired tombstone differs.
- Since M109 the replica's stale check also falls back to the doc values
  (`compare_op_to_lucene_doc_on_seq_no`, `IE:1119-1154`), the same comparison
  as the restart replay (`replay_outcome_non_primary_plan`).

### B6. Failed primary op consuming a seqno is not modelled (Medium)
- Java `IE:1398-1427`: Lucene doc failure after seqno ⇒ `innerNoOp`; replicated
  as no-op (`TransportShardBulkAction.performOnReplica:951-967`); delete/noop
  Lucene failure ⇒ `failEngine`. Model: only accept/`Primary_reject_occ`;
  `inner_noop` only from promotion; `treat_document_failure_as_tragic` unwired.
  Also absent: bulk with multiple items / batch seqno reservation
  (`processSubBatch`, `IE:1760-1810`), update API with retry-on-conflict.

### B7. Primary write atomicity much coarser than Java (Medium)
- Java: gen seqno → Lucene → translog → map put → mark processed, other uids
  interleaving; `max_seq_no > processed` window. Model: one atomic step, so
  out-of-order processed marking arises only on replicas, and A5 (`Doc_Id_Lock`)
  constrains nothing (free acquire/release, one global held set, release even
  when not held; gets/refresh don't take it).

### B8. `fill_seq_no_gaps_noops` noops already-processed seqnos; promotion uses a checkpoint jump (Medium)
- `Engine_NoOp.thy:81-103` folds over `[cp+1..max]` regardless of
  `lcp_has_processed`; Java `fillSeqNoGaps` (`IE:604-633`) leap-frogs from the
  processed checkpoint, so only true gaps get no-ops. `Primary_Promotion.thy:88`
  uses `lcp_set_processed_checkpoint` (a jump discarding pending entries, no
  translog entries) instead. Promotion also omits `rollTranslogGeneration`,
  `activatePrimaryMode`, `restoreLocalHistoryFromTranslog`,
  `ensurePeerRecoveryRetentionLeasesExist` (`IndexShard.java:741-770`); the
  "promoted replica's prior promotion died mid-resync" scenario is not modelled.
- Since M94 (A4): the promotion's gap fill is `fill_seq_no_gaps_lcp` on the
  promoted engine's checkpoint tracker, inside the blocked step (D22):
  processed jumps to max, then persisted is marked at max (Java syncs the
  translog after the NoOps and asserts persisted = max). Still a jump: no
  NoOps reach Lucene or the translog. `activatePrimaryMode` now runs, with
  the engine's processed checkpoint. Still absent: `rollTranslogGeneration`,
  `restoreLocalHistoryFromTranslog`, `ensurePeerRecoveryRetentionLeasesExist`.
  A second failover during a resync is reachable (the new handover replaces
  `sys_promotion`).

### B9. Replica term fencing and engine rollback missing (High)
- `acquire_replica_permit_with_effects` leaves `pts_operation` unchanged for a
  newer op term, so a replica that accepted term-5 ops still accepts term-4 ops.
  Java `IndexShard.java:4580-4612`: `bumpPrimaryTerm`, update GCP, then
  `rollbackEngineToGlobalCheckpoint` if `GCP < maxSeqNo` (drops ops above GCP) else
  roll translog. Without rollback, `replica_apply_step` silently skips a *different*
  op at an already-processed seqno — exactly the divergence rollback prevents.
  `Origin_local_reset` is only an enum constant.
- Since M104 (A6, D56): as in Java, a replica appends an operation it skips
  as processed to its translog (`InternalEngine.java:2183-2191`,
  `:1410-1413`); Java relies on the rollback for that operation to be the
  one already processed. Without the rollback, after a promotion that
  reissues a seqno at a higher term, the replica's translog can hold two
  operations with one seqno, and a restart from that store can drop an
  acked durable write. T1 and T2 across restarts are proved only for stores
  of the copy's own line, which a promoted copy's store is not. With the
  rollback modelled, re-prove `restart_keeps_durable_acks` for a promoted
  copy's store.

### B10. Resync: free start seqno, no trim, no replica side (High)
- `start_primary_replica_sync starting_seq_no` takes a free argument (can skip
  ops); Java `PrimaryReplicaSyncer.java:~72` uses `lastKnownGCP+1`, and the first
  request carries `trimmedAboveSeqNo = maxSeqNo` (`:345`) plus
  `maxSeenAutoIdTimestamp`. Model: seqno sets only, no op content, no replica
  engine effect, so resync completion proves nothing about convergence.
- Since M94 (A4): the resync starts in the promoted copy's blocked step, from
  the tracker's GCP + 1 to the engine's max seqno (for a primary Java's
  `getLastKnownGlobalCheckpoint` is the tracker's GCP); the start is no
  longer free. Still seqno sets only, no trim, no replica side. Since M95 a
  running resync holds back the relocation handoff, as
  `primaryReplicaResyncInProgress` does in Java (B16).
- Since M104 (A6, D56): no translog generation is ever trimmed, so a
  consistent store's commit has no history write that its translog lacks
  (`store_commit_has_op`), and the writes a restart keeps are read from the
  translog alone. Once trimming (resync trim, translog retention) is
  modelled, the kept writes must also come from the commit.

### B11. Peer recovery divergences (High)
- Always does phase 1 `lucene_disk_copy` (copies *all* docs incl. unflushed);
  no ops-based (sequence-number) path that skips phase 1 and keeps the target
  commit (`RecoverySourceHandler.java:209-216`); no history-completeness
  obligation (`hasCompleteHistoryOperations`, retention-lease condition,
  `:214,931-960`); `ops` is a free list; `rec_lcp` starts at `lcp_initial` not the
  copied commit's LCP; `commits`/`gcp` free (should be target's baseline and the
  *persisted* GCP, `Translog.readGlobalCheckpoint`).
- `recovery_index_translog_op` (`Recovery.thy:165-172`) rebuilds the engine with
  `msu_initial` per op and discards MSU, so the stale-op branch is dead in
  recovery (Java passes primary's MSU and auto-id timestamp,
  `RecoveryTarget.java:386`; cf. `testRecoveryWithOutOfOrderDelete`). Replayed ops
  never reach target Lucene/translog (since M94 they reach the target's Lucene
  copy `rec_target_lucene`, not its translog). `finalizeRecovery`'s GCP sync, translog
  roll/trim (`trimOperationOfPreviousPrimaryTerms`), flush absent. No
  `initiateTracking` before `endingSeqNo` sampling (`:313`), so "writes during
  recovery reach the target" is untestable. No retention-lease create/clone.
- Carried from A3 (M93): `acked_write_on_in_sync_copies` covers the copies in
  the group sampled for the write. A copy that becomes in-sync later must have
  received the write by replication (tracked from recovery start) or by phase-2
  replay before `markAllocationIdAsInSync`; once recovery and tracking are
  modelled, re-prove the A3 invariant for every copy in-sync at any later state.
- Carried from A4 (M95): at the end of a relocation handoff the target's
  primary engine is taken to be the source's engine (D26, O6). In Java the
  target's engine is the one its recovery built (files, then operations,
  then the operations replicated to it once tracked), and the handoff waits
  for every in-flight operation, so it holds every operation the source
  processed. Recovery modelled per copy (M96) must show this, or the handoff
  must install the target's own engine.
- Since M96 (A4): the file and translog component above is gone; recovery
  is a per-target lifecycle on the shared state (A4). Phases 1 and 2 are one
  step: when the source starts tracking the target, the target's engine
  becomes a copy of the primary engine (version map, checkpoint tracker,
  MSU, Lucene) at the tracker's GCP (D31). This is `initiateTracking` before
  `endingSeqNo` is sampled with nothing in between: every operation the
  primary processed before tracking is in the copy, and every later write
  samples the target into its group. So there is no file-based or
  operations-based choice, no history-completeness check, no retention lease,
  no target commit or persisted GCP, no translog, roll or trim, and no
  operations replayed by the target. The copy is exact, which Java reaches
  only with a complete history. The mark uses the target engine's processed
  checkpoint, so its wait is real. Still open:
  (a) the A3 point above. No theorem says that a copy in-sync at a later
  state has every acked write; the parts (seeded engine, tracked target in
  the group) are there.
  (b) The A4 point above: the handoff still installs the source's engine
  (D26, O6), though the target now has its own engine in `sys_replicas`.
  (c) A failed recovery is not retried for the same id (D33, O10).
- Since M100 (A5): each copy has its own translog. At tracking start the
  target keeps the translog of its `sys_replicas` entry, which is empty for
  a fresh id, as Java's file-based recovery starts from an empty translog.
  Java then replays the operations above the starting seqno into it
  (origin PEER_RECOVERY is not from the translog, so `InternalEngine` adds
  them); the model's one-step copy adds nothing, so the target's translog
  holds only the writes replicated to it after tracking. That matters once
  a copy restarts from its own translog (A6).
- Since M104 (A6, D56): a recovery target's store is the source's commit
  with the target's own translog, and a relocation target takes the
  source's engine (D26), so neither store is of the copy's own line and a
  restart from it keeps no writes. T1 and T2 across such restarts need the
  target's translog to hold the copied operations and the handoff to
  install the target's own engine (O6).

### B12. Copies enter in-sync/serving at allocation time with arbitrary LCP (High)
- `sys_assign_shard_copy`, `reassign_shard_copy` (`Shard_Failure.thy:228-250`)
  add to `srv_in_sync` + `srv_serving` with arbitrary `cp`, no `tracked` notion
  (`ReplicationTracker.initiateTracking:1227`, `markAllocationIdAsInSync:1248`
  requires tracked and waits LCP ≥ GCP), no replication-targets group
  (`calculateReplicationGroup:1007`). Java: in-sync only at recovery finalize
  (`RecoverySourceHandler:1197`) and master adds on `shardStarted`
  (`IndexMetadataUpdater`). `begin_mark_allocation_in_sync` doesn't require a
  known/tracked id.
- Since M93 (A3): replication targets are in-sync ∩ assigned − routing
  primary; Java's targets also include tracked initializing copies and
  relocation targets (`ReplicationGroup.java:47-73`). `update_from_master`
  still takes a free in-sync set (only retired ids are refused, D19).
- Since M95 (A4): a relocation target is assigned by the master's relocation
  step but neither serving nor in-sync; the source's block step needs it
  in-sync in the tracker, which a free `begin_mark_allocation_in_sync` with
  a free local checkpoint (in-sync at once if it is at least the GCP,
  otherwise pending until a later update) provides in place of recovery's
  `markAllocationIdAsInSync` (`RecoverySourceHandler.java:1197`, D28). The
  master makes it serving and in-sync when it completes the relocation.
- Since M96 (A4): replicas and relocation targets enter at allocation as
  initializing only. They join the tracker's in-sync set only through their
  recovery's mark, with the target engine's processed checkpoint and a
  pending wait while it is below the GCP. They join the master's in-sync set
  only when the master starts them after the recovery is done
  (`sys_master_start_replica`) or completes the relocation
  (`peer_copy_in_sync_only_after_recovery`). `begin_mark_allocation_in_sync`
  refuses unknown, untracked and pending ids; the free mark step is gone.
  Replication targets are the tracked copies with a routing entry, minus the
  acting primary (`ReplicationGroup.java:47-73`). `update_from_master` takes
  the master's in-sync set and initializing copies, not free sets.
  `reassign_shard_copy` is gone. Still open before M97: primary allocation
  (`sys_assign_shard_copy`) put a fresh copy into serving and in-sync at
  once, with a free checkpoint and no term bump.
- Since M97 (A4): a primary enters the routing as an initializing copy at a
  higher term, and joins the master's in-sync set only when the master
  starts it, after the node recovered it from its empty store and ran the
  post-recovery. It joins the tracker's in-sync set at activation, with the
  engine's processed checkpoint (`NO_OPS_PERFORMED` for an empty store).
  `sys_assign_shard_copy` is gone, so no step puts a copy into serving or
  in-sync at allocation. Whether B12 closes is decided when it is reached
  in document order.
- Since M113 (D65): `update_from_master` refuses no retired id (the D19
  refusal noted under M93 is gone). A failed copy leaves the tracker when
  the primary applies the routing that dropped it, as in Java. Recovery and
  checkpoint steps still refuse retired ids (O27).

### B13. Master-side failure handling is abstract and lacks term checks (High)
- `Cluster_State` is `typedecl` with opaque `modify_step`; `fail_shard_copy` has no
  `primaryTerm` argument. Java `ShardFailedTaskExecutor.java:78-125`: stale-term
  fail requests rejected (`NoLongerPrimaryShardException`), unassigned in-sync
  copies marked stale; `IndexMetadataUpdater` keeps the last in-sync id of a
  failed active primary and bumps the term (`:90-100, 262-268`). The mechanism
  stopping a deposed primary from acking is absent. `sys_*_shard_copy` steps act on
  `sys_routing` directly rather than through `rmw_from_view`, so A13 stale-view
  refusal never gates them.
- Since M93 (A3): a write's fail-shard / mark-stale completion and its
  no-longer-primary refusal are nondeterministic choices on the operation, not
  outcomes of a master task with a term check; completion does not update
  `sys_routing`, and no-longer-primary does not fail the primary shard
  (`ReplicationOperation.java:445-490` calls `primary.failShard`).
- Since M97 (A4): failing or unassigning a copy keeps the master's in-sync
  set when it would become empty, or when the copy is the active primary
  and no other copy is active (`in_sync_after_removal`,
  `IndexMetadataUpdater.java:262-276`), so the set is never emptied
  (`system_step_master_in_sync_nonempty`, Java's assert at `:270-271`).
  Since M99 the term rises when a primary initializes or an active primary
  fails, once per change, as in Java (D48). Still open: stale-term fail
  requests, and copies on a departed node leave the in-sync set where Java
  keeps them until marked stale (O15).

### B14. Tracker details (Medium)
- `update_local_checkpoint` overwrites (can *decrease* LCP, creates entries for
  unknown ids); Java (`ReplicationTracker.java:1302, 1328`) only increases and
  ignores `cps == null`. LCP/GCP inputs are free (`sys_tracker_lcp_may_notify`
  arbitrary), not derived from replica responses; per-copy GCP and
  `GlobalCheckpointSyncAction` absent; so `tracker_gcp_ok` is self-consistency
  only. `complete_relocation_handoff` sets `rt_local_checkpoints := Map.empty`
  (Java sets entries to UNASSIGNED), breaking "in-sync ⇒ has LCP".
  `activate_primary_mode` adds the entry unconditionally (Java asserts an existing
  in-sync entry); Java asserts become model refusals that silently shrink
  reachability, with no stated rely.
- Since M95 (A4): System no longer uses `complete_relocation_handoff`. The
  source's tracker after the handoff is not modelled; the shared tracker
  becomes the target's by `activate_with_primary_context` (in-sync set,
  checkpoints and pending set kept, primary mode on, handoff and relocated
  off, GCP advanced; `ReplicationTracker.java:1457-1477`), so the
  `Map.empty` point above concerns the component only. The model takes the
  context as it is at the end of the handoff; Java copies it at the start
  (`:1398-1419`). With operations blocked only a cluster-state update can
  change it in between, and the target re-applies its latest cluster state
  after activating (`:1460`, `:1474`, best effort).
  `start_relocation_handoff` refuses while a copy is pending
  in-sync, where Java asserts that none is: Java marks in-sync under a
  primary permit (`RecoverySourceHandler.java:1190-1201`), so the drain
  excludes it. The model's mark holds no permit, so this refusal only
  delays the handoff.
- Since M96 (A4): `update_local_checkpoint_may_notify` refuses an id the
  tracker does not know. Java ignores the update (`ReplicationTracker.java:1332-1336`),
  and a refused step leaves the same state as an ignored one. The mark's
  checkpoint is the target engine's, not free; the free notify step still
  takes a free checkpoint. The recovery's mark needs an available permit
  when it starts but holds none while it waits (D36); the handoff refusal
  above stands in for the permit Java holds. `tracker_tracking_ok`
  (in-sync and pending copies are tracked, pending is not in-sync, nothing
  pending outside primary mode or during a handoff) is a reachable invariant
  of the acting primary's tracker (`ReplicationTracker.invariant`,
  `ReplicationTracker.java:822-827, 867-879`).
- Since M100 (A5): a copy marks persisted when its after-write sync runs.
  Java's replica answers with its persisted checkpoint
  (`IndexShard.getLocalCheckpoint:3452-3453`, built after the post-replica
  actions, `TransportReplicationAction.java:794-797`), and the primary feeds
  that to the tracker. The model's notify step still takes a free
  checkpoint, and the recovery's mark takes the target's processed one.
- Since M113 (D65): a failed copy stays in the primary's tracker until the
  routing update. The recovery start, tracking start, mark in-sync and
  notify steps still refuse a retired id, where Java's tracker accepts the
  id until it applies the routing that dropped it (O27).

### B15. Permits: `bump_terms_under_block` atomic and zeroes `op_active` (Medium) — **OPEN**
- Hides the `pending > operation` window with in-flight ops; discards held
  permits; no timeout/`failShard("exception during primary term transition")`
  path or out-of-order bump re-check (`IndexShard.java:4425-4482`).
- Attempted since review (M76): `bump_terms_under_block` no longer zeroes
  `op_active`; `acquire_block_when_drained` needs a real drain.
- Not met: the bump is still one System step (collapses the
  pending > operation window); no timeout/`failShard` on term transition; no
  out-of-order bump re-check.
- Since M94 (A4): the free bump step is gone; the bump runs only in
  `sys_promotion_activate`, together with activation, gap fill and the resync
  start (D22). Java runs all of these under the operation block, so no
  operation interleaves with them; what is still collapsed is the wait before
  the block is acquired (pending term raised, operations delayed, in-flight
  permits drained).

### B16. Relocation handoff (Medium)
- `relocation_abort_handoff` stays blocked and `relocation_fail` is terminal, so
  writes never resume (Java releases permits on both paths, `IndexShard.java:901-929`).
  `start_handoff` ignores tracker membership/pending in-sync and the
  resync-in-progress guard (`verifyRelocatingState:970-995`;
  `ReplicationTracker:1398-1449`). No target `activateWithPrimaryContext` (`:1457`).
  `forceRefreshes()` held across drain (`IndexShard.java:880-897`) missing; the
  model's post-drain refresh is on a detached copy.
- Since M95 (A4): abort clears the handoff flag and releases the block; a
  block that fails after draining releases it (`release_block_operations`),
  and one that fails before releases the delayed operations
  (`abandon_block_operations`, `IndexShardOperationPermits.java:93-127`).
  The handoff start checks the routing, that no resync runs, that the target
  is tracked, and `start_relocation_handoff` (primary mode, no handoff yet,
  nothing pending in-sync). The end activates the target with the primary
  context (B14). The detached post-drain refresh is gone. Still different
  from Java:
  (a) `forceRefreshes()` is missing. In Java it stops a write that waits
  for a refresh from holding its permit and stalling the drain; refresh in
  the model is a free step, so its absence only affects progress;
  (b) a block that times out (30 min) makes Java fail the source shard
  (`IndexShard.java:946-955`); the model only abandons the block;
  (c) the end of the handoff does not re-check the routing. Java re-checks
  the source's applied routing (`:911-913`), which can lag the master's, so
  skipping the check covers every lag (D29);
  (d) a routing change after the handoff makes Java fail the relocated
  source (`IndexShard.updateShardState:653-663`, `IndexShardRelocatedException`).
  The model leaves the source to a later master fail step, and until then it
  stays a replica of the target (D29, O8).
- Since M96 (A4): the block needs the target's recovery finalized, from
  this source and as a primary relocation, in place of D28's free in-sync
  mark; the master completes the relocation only once that recovery is done.
  After an abort or a failed block the recovery stays finalized, so the
  source may block again. In Java the failed `relocated` call fails the
  recovery (`finalizeRecovery`, `RecoverySourceHandler.java:1223-1240`), and
  a new attempt needs a new recovery (O11).

### B17. Recovery fail/cancel decoupled from routing (Medium)
- `fail_shard_copy`/`unassign` don't affect `sys_recovery`; a failed/unassigned
  copy can still complete recovery; no retry/reset; new primary term during
  recovery doesn't fail target (`IndexShard.java:4591-4595`).
- Since M96 (A4): recoveries are per target (`sys_recoveries`).
  `sys_recovery_fail` fails a running recovery at any time, interrupts its
  pending mark and keeps the phase it reached. The start, tracking, mark and
  finalize steps need the recovery's source to be the acting primary, so a
  recovery whose source was deposed or relocated away before it finalized
  can only fail. That covers a new primary term during recovery. Like
  Java's `markAsDone`, the done step of a replica recovery does not check the
  source. The steps check only what the source node knows (its tracker has
  an entry for the target, D32), as Java's source does. After the master
  fails or unassigns the target, the source can still track and mark it
  until it applies the routing; the master starts only a copy it still lists
  as initializing, and failing a primary fails the replicas recovering from
  it. Still different:
  (a) a failed recovery is never retried for the same id. Java retries for
  the same allocation id (`PeerRecoveryTargetService.retryRecovery:248-270`);
  the model's master can only fail the copy and allocate a fresh one (D33,
  O10).
  (b) When a primary relocation completes, Java reinitializes the replicas
  still recovering from the source with fresh ids
  (`RoutingNodes.startShard:573-603`). The model leaves them initializing
  until a master fail step. A recovery that had not finalized before the
  handoff can then only fail; one that had finalized can still finish, and
  the master can start that copy, which Java's new id prevents (O9).
  (c) An aborted relocation does not fail the target's recovery (B16, O11).

### B18. Refresh listener / visibility details (Medium)
- `rls_synced_through` is advanced by `advance_synced_through` (free) or IMMEDIATE,
  not by refresh; Java snapshots `lastWriteLocation` in `beforeRefresh` and fires
  `loc <= currentRefreshLocation` in `afterRefresh` (`RefreshListeners.java:287-300`).
  Plain `public_shard_refresh` doesn't fire WAIT_UNTIL listeners (model stricter
  than Java), and a listener can fire with no refresh (looser).
- Immediate-ack windows (`listener.accept(false)` when not post-recovery or
  `close()`, `IndexShard.java:4999-5018`, `RefreshListeners.java:~270-283`) and the
  compensating `engine.refresh("post_recovery")` (`IndexShard.java:2192-2203`) are
  missing; `refresh_with_source` ignores `source`.
- Since M107 (A8, D59): the primary's WAIT_UNTIL finishes at once while reads
  are not allowed, and otherwise once an external refresh ran after the write
  (`sys_refreshed_writes`); the post-recovery refresh is
  `sys_primary_post_recovery` (M90). `rls_synced_through` and the listener
  list still decide nothing.
- Single searcher/listener set: no per-copy refresh (replica `refreshReplicaShard`,
  refresh API fan-out to replicas/unpromotables, replica realtime get).
- Deletes invisible: `Lucene` has no delete; `realtime_get` returns "found" for a
  `Delete_version` (Java `NOT_EXISTS`, `IE:1070-1073`), so "acked delete ⇒
  not-exists" is unstatable; T2 doesn't check returned content/seqno.
- Realtime-get order inverted/invented: side-map `rgs_translog_loc`; Java stores
  location in the version value and reads translog on a map hit, else INTERNAL
  searcher.
- Force-refresh cap: fired listeners never pruned so cap counts history; new
  listener not added/fired; `refreshForcers` absent (`RefreshListeners.java:119-141`).
- Unpromotable refresh (`Rare_Paths`) unwired; returns current flush generation
  rather than the one covering `loc`; no timeout/failure outcome
  (`PostWriteRefresh.java:50-160`).
- Crash doesn't reset listeners/searcher; `Lucene` docs aren't commit-aware.

### B19. Durability/checkpoint details (Medium)
- Crash restore sets `max_seq_no := persisted LCP`; Java commits a separate
  `MAX_SEQ_NO` (computed after flush; `IE:3995-4004`), so seqnos ≤ commit max
  could be regenerated. No commit max_seq_no/processed-LCP in `durable_baseline`.
- Persisted LCP is "set to" with `persisted ≤ processed`; Java has an independent
  bitset fed by translog sync (`IE:395-401`) and can exceed processed. Primary
  writes never mark persisted.
- Replica skip/stale/normal paths: no translog append (Java appends even for
  skipped/stale ops, `IE:1425-1450`), no replica auto-id clock update (matters
  after promotion), no stale soft-deleted doc in Lucene. Since M100 (A5) the
  replica appends on every path Java does (`IE:1410-1428`, `:2513-2516`) and
  marks an operation from the translog persisted at once (`:1448-1452`);
  its sync marks persisted at the processed checkpoint, like the primary's
  (above). The auto-id clock and the stale soft-deleted doc are still absent.
- Replica delete can take the append-only branch (`Replica_Apply.thy:75-86`);
  Java `planDeletionAsNonPrimary` (`IE:2587-2605`) has none (unreachable there
  only because deletes raise MSU — assumption not stated). Attempted since
  review (M78): `plan_deletion_as_non_primary` has no MSU append-only branch.
- Translog: constant generation 1, no roll/trim/checkpoint file/tragic close;
  `syncUpTo` syncs all written ops (model syncs up to `loc` only, conservative);
  no retention rule `min_gen ≤ safe_commit.lcp+1`. Persisted vs in-memory GCP
  (`Translog.readGlobalCheckpoint`) not distinguished in `trim_unsafe_commits` /
  `SoftDeletesPolicy` — safety-relevant (unsafe commit could be treated as safe).
- `find_safe_commit_from_newest`: on translog-UUID mismatch Java returns the
  successor immediately (`CombinedDeletionPolicy.java:240-258`); model skips and
  its fallback can return a foreign-UUID commit.
- Local translog recovery (`IndexShard.doLocalRecovery:2285-2380`; closed/blocked
  shortcut) absent; model returns pre-replay LCP+1 (conservative).

---

## C. Lower-severity items

- `Auto_Id` clocks advance only on accept; Java updates `maxSeen`/`maxUnsafe`
  during planning, before conflict/too-many-docs failure (`IE:2069`).
- Request preconditions Java enforces upstream aren't assumed:
  `assertPrimaryCanOptimizeAddDocument` (`IE:1269`), `validateVersionForWrites`
  (`IndexShard.java:1026-1040`), mixed `(Some,None)` ifSeqNo handled by reject
  rather than excluded.
- `sys_crash` doesn't reset in-memory replication/permit/tracker state.
- `Replica_failure` conflates three Java paths (failShard ok / NoLongerPrimary /
  post-action failure); `ReplicasProxy` no-op variant not distinguished.
- Retention leases lack term/version/expiry (conservative); `sdp_global_checkpoint`
  free.
- `esh_last_change_gen` ghost keeps only last change generation (can't express
  stale reads); no reader context/PIT; engine reset on promotion
  (`onNewEngine` swapping location suppliers while
  `RefreshListeners.lastRefreshedLocation` persists) unmodelled — flagged, not
  confirmed as a bug.

## D. Checked and found faithful (component level)

OCC ordering and reject-consumes-no-seqno (`IE:2121-2155, 1371, 2457`);
`Version_Type` vs `VersionType.java`; `Live_Version_Map` lookup/put/delete/
before-/afterRefresh/`maybePut` shapes; `Auto_Id` clocks and retry-forces-update;
`Operation_Origin` helpers; MSU accumulate + `MSU ≤ processed ⇒ append-only` gate
for index ops; `Engine_NoOp.inner_noop`; LCP processed-bitset semantics and
`hasProcessed`; replica plan order for index ops; no `ifSeqNo` on replicas (A6);
`compute_min_seq_no_to_retain`; `find_safe_commit_point` (modulo UUID);
`peer_recovery_starting_seq_no` equality case; `Replication_Tracker` GCP
computation, mode machine, `updateFromMaster`, `markAllocationIdAsInSync`
wait/notify; `Operation_Permits` delay/drain/block semantics;
replica permit ordering (term → GCP → MSU); `RefCountingListener` pending-actions
shape; `AsyncAfterWriteAction` pending-count shape; refresh policy case split;
EXTERNAL refresh also advances INTERNAL; relocation drain then forced refresh;
`Cluster_State` RMW semantics; `Transition_System` induction (no smuggled
assumptions; no `sorry`/`axiomatization` found in System/Safety/Predicates_System).
