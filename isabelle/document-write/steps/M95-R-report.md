# M95-R report

Key statements (`System.thy` unless noted):

```isabelle
| sys_master_start_relocation:
    "srv_primary (sys_routing st) = Some source ⟹
     source ∈ srv_serving (sys_routing st) ⟹
     source ∉ srv_failed (sys_routing st) ⟹
     srv_relocation_target (sys_routing st) = None ⟹
     target ∉ srv_assigned (sys_routing st) ⟹
     target ∉ srv_failed (sys_routing st) ⟹
     target ∉ sys_retired_allocations st ⟹
     system_step st (st⦇sys_routing := start_primary_relocation target (sys_routing st)⦈)"
| sys_relocation_block_operations:
    "sys_relocation st = None ⟹
     sys_primary_aid st = Some source ⟹
     srv_primary (sys_routing st) = Some source ⟹
     srv_relocation_target (sys_routing st) = Some target ⟹
     target ∈ rt_in_sync (sys_tracker st) ⟹
     rt_primary_mode (sys_tracker st) ⟹
     begin_block_operations (sys_permits st) = Some permits' ⟹
     system_step st (st⦇sys_permits := permits', sys_relocation := Some (relocation_initial target)⦈)"
| sys_relocation_drain:
    "sys_relocation st = Some rel ⟹ rel_phase rel = Relocation_blocked ⟹
     acquire_block_when_drained (sys_permits st) = Some permits' ⟹
     system_writes_finished st ⟹
     system_step st (st⦇sys_permits := permits',
                        sys_relocation := Some (rel⦇rel_phase := Relocation_drained⦈)⦈)"
| sys_relocation_start_handoff:
    "sys_relocation st = Some rel ⟹ rel_phase rel = Relocation_drained ⟹
     sys_primary_aid st = Some source ⟹
     srv_primary (sys_routing st) = Some source ⟹
     source ∈ srv_serving (sys_routing st) ⟹
     srv_relocation_target (sys_routing st) = Some (rel_target rel) ⟹
     ¬ system_resync_in_progress st ⟹
     rt_local_checkpoints (sys_tracker st) (rel_target rel) ≠ None ⟹
     start_relocation_handoff (sys_tracker st) = Some tracker' ⟹
     system_step st (st⦇sys_tracker := tracker',
                        sys_relocation := Some (rel⦇rel_phase := Relocation_handoff_started⦈)⦈)"
| sys_relocation_complete_handoff:
    "sys_relocation st = Some rel ⟹ rel_phase rel = Relocation_handoff_started ⟹
     sys_primary_aid st = Some source ⟹
     system_step st (system_complete_relocation_handoff source (rel_target rel) st)"
| sys_relocation_abort_handoff:
    "sys_relocation st = Some rel ⟹ rel_phase rel = Relocation_handoff_started ⟹
     abort_relocation_handoff (sys_tracker st) = Some tracker' ⟹
     release_block_operations (sys_permits st) = Some permits' ⟹
     system_step st (st⦇sys_tracker := tracker', sys_permits := permits', sys_relocation := None⦈)"
| sys_relocation_fail_blocked:
    "sys_relocation st = Some rel ⟹ rel_phase rel = Relocation_blocked ⟹
     abandon_block_operations (sys_permits st) = Some permits' ⟹
     system_step st (st⦇sys_permits := permits', sys_relocation := None⦈)"
| sys_relocation_fail_drained:
    "sys_relocation st = Some rel ⟹ rel_phase rel = Relocation_drained ⟹
     release_block_operations (sys_permits st) = Some permits' ⟹
     system_step st (st⦇sys_permits := permits', sys_relocation := None⦈)"
| sys_master_complete_relocation:
    "srv_relocation_target (sys_routing st) = Some target ⟹
     srv_primary (sys_routing st) ≠ None ⟹
     sys_primary_aid st = Some target ⟹
     system_step st (st⦇sys_routing := complete_primary_relocation (sys_routing st)⦈)"

definition system_writes_finished st ⟷
  sys_after_write st = None
  ∧ (∀w ∈ sys_accepted_writes st. ∃rop. sys_replications st w = Some rop ∧ rop_finished rop)

definition system_complete_relocation_handoff source target st =
  st⦇sys_primary_aid := Some target,
     sys_tracker := activate_with_primary_context (sys_tracker st),
     sys_replicas := (sys_replicas st)(source :=
       replica_engine_of_primary (sys_primary st) (rt_global_checkpoint (sys_tracker st))),
     sys_permits := operation_permits_initial,
     sys_promotion := None, sys_relocation := None, sys_held_doc_ids := {}⦈

definition system_relocation_ok st ⟷
  (sys_relocation st = None ⟶ ¬ rt_handoff_in_progress (sys_tracker st))
  ∧ (∀rel. sys_relocation st = Some rel ⟶
       rt_primary_mode (sys_tracker st)
       ∧ 0 < op_queued_blocks (sys_permits st)
       ∧ (rel_phase rel ≠ Relocation_blocked ⟶
            op_block_held (sys_permits st) ∧ op_active (sys_permits st) = 0)
       ∧ (rt_handoff_in_progress (sys_tracker st) ⟷
            rel_phase rel = Relocation_handoff_started))

lemma system_reachable_relocation_ok:
  "system_reachable st ⟹ system_relocation_ok st"

lemma system_step_new_accepted_needs_permit:
  assumes "system_step st st'"
    and "w ∈ sys_accepted_writes st'" "w ∉ sys_accepted_writes st"
  shows "0 < op_active (sys_permits st)"

theorem relocation_blocks_writes:
  assumes "system_reachable st"
    and "sys_relocation st = Some rel"
    and "rel_phase rel ≠ Relocation_blocked"
  shows "op_active (sys_permits st) = 0"
    and "system_step st st' ⟹ sys_accepted_writes st' ⊆ sys_accepted_writes st"

definition system_primary_processed_ok st ⟷
  (∀w ∈ sys_accepted_writes st. lcp_has_processed (pes_lcp (sys_primary st)) (wr_seq_no w))

lemma system_reachable_primary_processed_ok:
  "system_reachable st ⟹ system_primary_processed_ok st"

lemma a4_relocation_witness:   (* Safety.thy *)
  assumes pq: "p ≠ q"
  shows "∃s_ack w st. system_reachable s_ack ∧ w ∈ sys_acked_writes s_ack
           ∧ wr_id w = d ∧ wr_content w = c ∧ wr_seq_no w = 0 ∧ wr_term w = t
           ∧ system_step⇧*⇧* s_ack st
           ∧ srv_primary (sys_routing st) = Some q ∧ sys_primary_aid st = Some q
           ∧ p ∉ srv_assigned (sys_routing st)
           ∧ srv_relocation_target (sys_routing st) = None ∧ sys_relocation st = None
           ∧ srv_primary_term (sys_routing st) = t ∧ pts_operation (sys_terms st) = t
           ∧ w ∈ sys_acked_writes st ∧ copy_has_processed st p w
           ∧ rt_primary_mode (sys_tracker st) ∧ q ∈ rt_in_sync (sys_tracker st)
           ∧ system_realtime_get st d = Realtime_from_internal c"
    and "∃st rel. system_reachable st ∧ sys_relocation st = Some rel
           ∧ rel_phase rel = Relocation_drained"
    and "∃st rel. system_reachable st ∧ sys_relocation st = Some rel
           ∧ rel_phase rel = Relocation_handoff_started"
    and "∃st req w2. system_reachable st
           ∧ srv_primary (sys_routing st) = Some q ∧ sys_primary_aid st = Some q
           ∧ pts_operation (sys_terms st) = t
           ∧ pwr_id req = d ∧ pwr_content req = c2
           ∧ pwr_if_seq_no req = Some 0 ∧ pwr_if_primary_term req = Some t
           ∧ w2 ∈ sys_accepted_writes st ∧ w2 = write_receipt_of req t 1 (wr_version w2)
           ∧ system_realtime_get st d = Realtime_from_internal c2"
```

Only `sys_relocation_block_operations` sets `sys_relocation` from `None`;
drain and handoff start only advance the phase; handover, handoff end, abort
and both failures set it to `None` (grep of `sys_relocation :=`). Only
`sys_master_start_relocation` sets `srv_relocation_target` to a copy; only
`sys_relocation_complete_handoff` and promotion move `sys_primary_aid` after
the first activation. No free step touches the permit block or the handoff
flag any more (D30).

Bar (for the relocation half; A4 stays OPEN):

1. No premise assumes the conclusion. `relocation_blocks_writes` assumes
   reachability, a recorded relocation and a phase past the block; both
   conclusions come from the inductive invariant and from
   `system_step_new_accepted_needs_permit`, a fact about every step (proved by
   cases over the whole step relation). The witness assumes only `p ≠ q`. The
   step guards are Java preconditions (the master's relocate and start; the
   source's routing, resync and tracker checks; drained permits), except two
   stand-ins recorded in D28: the target in-sync before the block (Java:
   recovery's finalize) and every write finished before the drain (Java: a
   write holds its permit until its replication and post-write actions are
   done).
2. Reachability does the work. `system_relocation_ok` is preserved by every
   step: a queued block delays every new permit, on the primary path
   (`try_acquire_permit_while_blocked`) and the replica path
   (`system_apply_replica_permit_while_blocked`), so after the drain no
   permit becomes active; activation needs a tracker outside primary mode
   (`activate_primary_flags`), which the invariant rules out during a
   relocation; checkpoint and cluster-state steps keep the flags (the four
   flag lemmas); promotion handover, abort and both failures end the
   relocation with no handoff flag. `system_primary_processed_ok` is
   inductive: every accept marks its seqno processed and gap fill only raises
   the checkpoint; it is what lets `system_replication_ok` survive the end of
   the handoff, since the source's engine becomes a replica that must have
   processed every write the replication records as applied there. The
   witness builds its run from `system_initial` (fifteen steps, then the CAS
   on top); the in-sync mark of q needs the tracker GCP bound from the
   inductive guarantee (`system_reachable_guarantee` → `tracker_gcp_ok`).
3. Criterion. A4's fill asks for steps that create `sys_relocation` from
   `sys_primary`/`sys_tracker`. It now holds: only the block step creates it,
   and only when the acting primary is the routing primary that the master
   is relocating, the target is in-sync and the tracker is in primary mode;
   the block is on the shard's own permits. Its outcome is coupled:
   `relocation_blocks_writes` shows no write accepted from the drain until
   the relocation ends; the handoff end moves `sys_primary_aid`,
   `sys_tracker`, `sys_permits` and `sys_replicas`; the master's completion
   moves the routing primary. The witness shows q serving p's acked write, p's
   engine holding it as a replica, the term unchanged, and q accepting a CAS
   at (0, t). Recovery is still created once via reassign on private copies,
   and primary allocation does not bump the term: A4 stays OPEN.

Java checked: `IndexShard.java:874-968` (`relocated`: `forceRefreshes` 881,
`blockOperations` 882, no active permit asserted 889-890, `verifyRelocatingState`
then `startRelocationHandoff` 897-899, re-verify and complete under the mutex
910-913, abort on failure 920-928, release of the permits 902-905/938-941,
timeout fails the shard 946-955), `:970-999` (`verifyRelocatingState`),
`:653-663` (relocated source fails on any routing change), `:2875-2878`
(`assertReplicationTarget`); `ReplicationTracker.java:1398-1419, 1424-1430,
1435-1450, 1457-1477`; `IndexShardOperationPermits.java:93-127` (failed block
wait releases delayed operations); `RecoverySourceHandler.java:1182-1240`
(mark in-sync under a primary permit 1196-1201, then `relocated` 1229);
`RoutingNodes.java:519-541, 552-572, 665-702`;
`IndexMetadataUpdater.java:71, 102-103`; `ReplicationGroup.java:47-73`;
`ReplicationOperation.java:203, 252-267`;
`TransportReplicationAction.java:565-585, 613-640`. No Java bug found.

Limits (recorded in FIDELITY_GAPS and the decisions named):

- The target's engine is the source's at the handoff (D26, O6), so the
  history spans the relocation and T1–T3 and A3 hold across it. This rests
  on recovery delivering every operation to the target (B11, M96).
- The target becomes in-sync by a free mark, not by recovery, and is not a
  replication target before that (B12, D28).
- The drain waits for finished writes, not for permits held by writes
  (D28, O7, A10).
- No `forceRefreshes`; a block timeout does not fail the source; the
  handoff end does not re-check the routing; a relocated source is not failed
  on a routing change (B16, D29, O8).
- Only the primary relocates; moving a replica is recovery to a new copy
  (M96).
- One searcher, one term pair and one permit object per shard carry over (A9,
  B18). A crash resets only the primary engine and history and keeps the
  relocation, permits and tracker (A6).

Decision: A4 stays OPEN; re-creatable recovery and primary allocation with a
term bump are M96.
