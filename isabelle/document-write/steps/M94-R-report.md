# M94-R report

Key statements (`System.thy` unless noted):

```isabelle
| sys_master_promote_replica:
    "srv_primary (sys_routing st) = None ⟹
     aid ∈ srv_serving (sys_routing st) ⟹
     aid ∉ srv_failed (sys_routing st) ⟹
     aid ∈ rt_in_sync (srv_tracker (sys_routing st)) ⟹
     aid ∉ sys_retired_allocations st ⟹
     system_step st (st⦇sys_routing := promote_replica_to_primary aid (sys_routing st)⦈)"
| sys_start_promotion:
    "srv_primary (sys_routing st) = Some aid ⟹
     pts_pending (sys_terms st) < srv_primary_term (sys_routing st) ⟹
     sys_primary_aid st ≠ Some aid ⟹
     system_step st (system_hand_over_primary aid st)"
| sys_promotion_activate:
    "sys_promotion st = Some pps ⟹ pps_phase pps = Promotion_idle ⟹
     sys_primary_aid st = Some aid ⟹ aid ∉ sys_retired_allocations st ⟹
     bump_terms_under_block (pps_primary_term pps) (sys_terms st) (sys_permits st) =
       Some (terms', permits') ⟹
     activate_primary_mode aid (lcp_processed_checkpoint (pes_lcp (sys_primary st)))
       (sys_tracker st) = Some tracker1 ⟹
     update_local_checkpoint_may_notify aid
       (lcp_processed_checkpoint (fill_seq_no_gaps_lcp (pes_lcp (sys_primary st))))
       tracker1 = Some tracker' ⟹
     system_step st (st⦇sys_terms := terms', sys_permits := permits',
       sys_tracker := tracker',
       sys_primary := (sys_primary st)⦇pes_lcp := fill_seq_no_gaps_lcp (pes_lcp (sys_primary st))⦈,
       sys_promotion := Some (start_primary_replica_sync (rt_global_checkpoint tracker' + 1)
                                (lcp_max_seq_no (pes_lcp (sys_primary st))) pps)⦈)"
| sys_tracker_activate_primary:
    "activate_primary_mode primary_aid local_checkpoint (sys_tracker st) = Some tracker' ⟹
     primary_aid ∉ sys_retired_allocations st ⟹
     local_checkpoint = lcp_processed_checkpoint (pes_lcp (sys_primary st)) ⟹
     srv_primary (sys_routing st) = Some primary_aid ⟹
     sys_primary_aid st = None ∨ sys_primary_aid st = Some primary_aid ⟹
     sys_promotion st = None ⟹
     system_step st (st⦇sys_tracker := tracker', sys_primary_aid := Some primary_aid⦈)"

definition system_hand_over_primary aid st =
  st⦇sys_primary := engine_of_replica (sys_replicas st aid), sys_primary_aid := Some aid,
     sys_tracker := tracker_as_replica (res_global_checkpoint (sys_replicas st aid)) (sys_tracker st),
     sys_permits := operation_permits_initial,
     sys_promotion := Some (primary_promotion_initial (srv_primary_term (sys_routing st))),
     sys_relocation := None, sys_held_doc_ids := {}, sys_realtime := realtime_get_initial,
     sys_after_write := None, sys_replications := Map.empty,
     sys_accepted_writes := {}, sys_acked_writes := {}, sys_refreshed_writes := {},
     sys_restored_versions := primary_current_version (engine_of_replica (sys_replicas st aid))⦈

corollary system_step_new_replication_group:
  assumes "system_step st st'" and "sys_replications st w = None"
    and "sys_replications st' w = Some rop"
  shows "rop_targets rop ∪ rop_unavailable rop =
           rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st)"
    and "rop_targets rop = rt_in_sync (sys_tracker st) ∩ srv_assigned (sys_routing st)
           - set_option (sys_primary_aid st)"
    and "replication_may_ack rop ⟷ rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st) = {}"

lemma a4_failover_witness:   (* Safety.thy *)
  assumes pr: "p ≠ r"
  shows "∃s_ack w st. system_reachable s_ack ∧ w ∈ sys_acked_writes s_ack
           ∧ wr_id w = d ∧ wr_content w = c ∧ wr_seq_no w = 0 ∧ wr_term w = t
           ∧ system_step⇧*⇧* s_ack st
           ∧ srv_primary (sys_routing st) = Some r ∧ sys_primary_aid st = Some r
           ∧ p ∈ srv_failed (sys_routing st)
           ∧ srv_primary_term (sys_routing st) = Suc t ∧ pts_operation (sys_terms st) = Suc t
           ∧ rt_primary_mode (sys_tracker st) ∧ r ∈ rt_in_sync (sys_tracker st)
           ∧ system_realtime_get st d = Realtime_from_internal c"
    and "∃st req w2. system_reachable st
           ∧ srv_primary (sys_routing st) = Some r ∧ sys_primary_aid st = Some r
           ∧ pts_operation (sys_terms st) = Suc t
           ∧ pwr_id req = d ∧ pwr_content req = c2
           ∧ pwr_if_seq_no req = Some 0 ∧ pwr_if_primary_term req = Some t
           ∧ w2 ∈ sys_accepted_writes st ∧ w2 = write_receipt_of req (Suc t) 1 (wr_version w2)
           ∧ system_realtime_get st d = Realtime_from_internal c2"
```

Only `promote_replica_to_primary` changes `srv_primary_term`; only
`sys_start_promotion` sets `sys_promotion` from `None` or replaces it; only
`sys_promotion_activate` changes `sys_terms` (grep after removing
`sys_bump_terms_under_block`).

Bar (for the promotion half; A4 stays OPEN):

1. No premise assumes the conclusion. The witness assumes only `p ≠ r`. The
   group corollary assumes the step and that the write's operation is absent
   before and present after. The step guards are Java preconditions: the
   master needs a failed primary and an active in-sync copy; the node needs a
   routing that makes it primary with a newer term; the blocked section needs
   the handover and the block.
2. Reachability does the work. The witness builds both runs step by step from
   `system_initial` (fourteen steps for the first part, the CAS write on top
   for the second). The activation in the blocked step needs the tracker GCP
   bound, which comes from the inductive invariant (`system_reachable_guarantee`
   → `tracker_gcp_ok` → `activate_primary_preserves_tracker_gcp_ok`). The CAS
   in part 2 is accepted at r only because r's engine holds p's write at
   (0, t). Every reachable invariant is re-proved over the new steps; the
   handover cases rely on `tracker_as_replica_gcp_ok` and on the history
   restart (D23).
3. Criterion. A4's fill asks for steps that create `sys_promotion` from a
   routing term bump and `sys_relocation` from `sys_primary`/`sys_tracker`.
   The first now holds: promotion starts only when the routing makes another
   copy primary with a term above the shard's pending term, which only the
   master's promotion produces; its outcome moves `sys_primary`,
   `sys_primary_aid`, `sys_tracker` and `sys_terms`, and the witness shows the
   promoted copy serving the old primary's acked write and taking writes at
   the new term. The second does not hold, and recovery is still created
   once: A4 stays OPEN.

Java checked: `RoutingNodes.java:404-427` (active promotable replica, highest
node version), `:721-765` (fail and promote in one change);
`IndexMetadataUpdater.java:53-56, 89-99` (term bump at primary initialization
and at active-primary failure); `IndexShard.java:602-795` (`updateShardState`:
`:684-687` started primary activates; `:688-795` promotion, `:690` "term is
only increased as part of primary promotion"), `:4425-4483`
(`bumpPrimaryTerm`: pending term, block, operation term, then the section:
`activatePrimaryMode` at `:741`, `restoreLocalHistoryFromTranslog`,
`rollTranslogGeneration`, `fillSeqNoGaps`, `updateLocalCheckpoint`, resync at
`:768`); `InternalEngine.java:604-633` (`fillSeqNoGaps`: leap-frog NoOps, then
`syncTranslog`, persisted = max), `:2172-2177` (replica keeps auto-id
timestamps for promotion); `PrimaryReplicaSyncer` (start =
`getLastKnownGlobalCheckpoint() + 1`, max = engine max);
`ReplicationOperation.java:252-278` (skip the target that is the primary's
own allocation). No Java bug found.

Limits (recorded in FIDELITY_GAPS and the decisions named):

- The history restarts at takeover (D23, O4): T1–T3 and A3 hold since the
  last crash or primary change. "Acked writes survive failover" is A9; it
  also needs B11/B12, because a copy assigned in-sync after a write's group
  was sampled (`sys_assign_shard_copy`, no recovery) can be promoted without
  the write.
- The free choice of copy and the fail/promote split add interleavings (D25,
  O5); a copy assigned while no primary exists becomes routing primary at the
  old term and never takes over (A4 → M96).
- Before the first activation, and between takeover and the blocked step, a
  write can still be accepted (no primary-mode check, A10).
- Gap fill is a checkpoint jump without NoOps in Lucene or the translog;
  restore-from-translog and translog roll are absent (B8). The resync is
  still a seqno stream with no replica side (B10). The wait before the block
  is collapsed (B15).
- Shared state the handover keeps or drops: one `sys_listeners` (B18), one
  `sys_terms` / `sys_permits` (A9), no translog or auto-id clock on the new
  primary (A5, B2). The deposed primary stops at takeover (B9, B13).

Decision: A4 stays OPEN; relocation coupling is M95, re-creatable recovery
and primary allocation are M96.
