# M97-R report

Key statements (`System.thy` unless noted):

```isabelle
| sys_master_initialize_primary:
    "srv_primary (sys_routing st) = None ⟹
     srv_serving (sys_routing st) = {} ⟹
     rt_in_sync (srv_tracker (sys_routing st)) = {} ⟹
     aid ∉ sys_used_allocations st ⟹
     aid ∉ srv_assigned (sys_routing st) ⟹
     aid ∉ srv_failed (sys_routing st) ⟹
     aid ∉ sys_retired_allocations st ⟹
     system_step st
       (st⦇sys_routing := initialize_primary aid (sys_routing st),
           sys_used_allocations := insert aid (sys_used_allocations st)⦈)"
| sys_recover_from_store:
    "srv_primary (sys_routing st) = Some aid ⟹
     aid ∈ system_initializing_copies st ⟹
     rt_in_sync (srv_tracker (sys_routing st)) = {} ⟹
     sys_primary_aid st ≠ Some aid ⟹
     system_step st (system_recover_from_store aid st)"
| sys_master_start_primary:
    "srv_primary (sys_routing st) = Some aid ⟹
     aid ∈ system_initializing_copies st ⟹
     sys_primary_aid st = Some aid ⟹
     rls_allowed (sys_listeners st) ⟹
     system_step st (st⦇sys_routing := start_replica aid (sys_routing st)⦈)"
| sys_tracker_activate_primary:
    "activate_primary_mode primary_aid local_checkpoint (sys_tracker st) = Some tracker' ⟹
     primary_aid ∉ sys_retired_allocations st ⟹
     local_checkpoint = lcp_processed_checkpoint (pes_lcp (sys_primary st)) ⟹
     srv_primary (sys_routing st) = Some primary_aid ⟹
     primary_aid ∈ srv_serving (sys_routing st) ⟹
     sys_primary_aid st = Some primary_aid ⟹
     pts_pending (sys_terms st) = srv_primary_term (sys_routing st) ⟹
     sys_promotion st = None ⟹
     system_step st (st⦇sys_tracker := tracker'⦈)"
| sys_start_promotion:
    "srv_primary (sys_routing st) = Some aid ⟹
     aid ∈ srv_serving (sys_routing st) ⟹                    (* new in M97 *)
     pts_pending (sys_terms st) < srv_primary_term (sys_routing st) ⟹
     sys_primary_aid st ≠ Some aid ⟹
     system_step st (system_hand_over_primary aid st)"

definition system_recover_from_store aid st =
  st⦇sys_primary := primary_engine_initial, sys_primary_aid := Some aid,
     sys_tracker := replication_tracker_initial no_ops_performed,
     sys_terms := primary_terms_initial (srv_primary_term (sys_routing st)),
     sys_permits := operation_permits_initial, sys_promotion := None,
     sys_relocation := None, sys_held_doc_ids := {},
     sys_realtime := realtime_get_initial, sys_listeners := refresh_listeners_initial,
     sys_msu := msu_initial, sys_baseline := empty_store_baseline,
     sys_after_write := None, sys_replications := Map.empty,
     sys_accepted_writes := {}, sys_acked_writes := {},
     sys_refreshed_writes := {}, sys_restored_versions := Map.empty⦈

definition initialize_primary aid st =               (* Shard_Failure.thy *)
  st⦇srv_assigned := insert aid (srv_assigned st), srv_primary := Some aid,
     srv_primary_term := Suc (srv_primary_term st)⦈

definition in_sync_after_removal aid st =            (* Shard_Failure.thy *)
  (if rt_in_sync (srv_tracker st) ⊆ {aid}
      ∨ (srv_primary st = Some aid ∧ srv_serving st = {aid})
   then srv_tracker st
   else remove_from_in_sync aid (srv_tracker st))

definition system_terms_ok st ⟷
  pts_pending (sys_terms st) ≤ srv_primary_term (sys_routing st)
  ∧ (∀pps. sys_promotion st = Some pps ⟶
         pps_primary_term pps ≤ srv_primary_term (sys_routing st))

definition system_serving_in_sync_ok st ⟷
  srv_serving (sys_routing st) ⊆ rt_in_sync (srv_tracker (sys_routing st))

lemma system_reachable_terms_ok: "system_reachable st ⟹ system_terms_ok st"
lemma system_reachable_serving_in_sync:
  "system_reachable st ⟹ system_serving_in_sync_ok st"

lemma system_reachable_operation_term_monotone:
  "system_reachable st ⟹ system_step st st' ⟹
   pts_operation (sys_terms st) ≤ pts_operation (sys_terms st')"

lemma system_step_master_in_sync_nonempty:
  assumes "system_step st st'" and "rt_in_sync (srv_tracker (sys_routing st)) ≠ {}"
  shows "rt_in_sync (srv_tracker (sys_routing st')) ≠ {}"

lemma system_step_new_routing_primary:
  assumes "system_step st st'"
    and "srv_primary (sys_routing st') = Some aid"
    and "srv_primary (sys_routing st) ≠ Some aid"
  shows "srv_primary_term (sys_routing st) < srv_primary_term (sys_routing st')
           ∧ (aid ∈ srv_serving (sys_routing st) ∧ aid ∈ rt_in_sync (srv_tracker (sys_routing st))
              ∨ aid ∉ sys_used_allocations st ∧ srv_serving (sys_routing st) = {}
                ∧ rt_in_sync (srv_tracker (sys_routing st)) = {})
         ∨ srv_relocation_target (sys_routing st) = Some aid
           ∧ srv_primary_term (sys_routing st') = srv_primary_term (sys_routing st)"

theorem in_sync_never_empty_after_start:
  assumes "system_reachable st"
    and "srv_serving (sys_routing st) ≠ {}"
    and "system_step⇧*⇧* st st'"
  shows "rt_in_sync (srv_tracker (sys_routing st')) ≠ {}"

corollary new_primary_after_start:
  assumes "system_reachable st"
    and "srv_serving (sys_routing st) ≠ {}"
    and "system_step⇧*⇧* st s1" and "system_step s1 s2"
    and "srv_primary (sys_routing s2) = Some aid"
    and "srv_primary (sys_routing s1) ≠ Some aid"
  shows "srv_primary_term (sys_routing s1) < srv_primary_term (sys_routing s2)
           ∧ aid ∈ srv_serving (sys_routing s1)
           ∧ aid ∈ rt_in_sync (srv_tracker (sys_routing s1))
         ∨ srv_relocation_target (sys_routing s1) = Some aid
           ∧ srv_primary_term (sys_routing s2) = srv_primary_term (sys_routing s1)"

lemma system_step_new_acting_primary:
  assumes "system_step st st'"
    and "sys_primary_aid st' = Some aid" and "sys_primary_aid st ≠ Some aid"
  shows "srv_primary (sys_routing st) = Some aid ∧ aid ∈ srv_serving (sys_routing st)
           ∧ st' = system_hand_over_primary aid st
         ∨ srv_primary (sys_routing st) = Some aid ∧ aid ∈ system_initializing_copies st
           ∧ rt_in_sync (srv_tracker (sys_routing st)) = {}
           ∧ st' = system_recover_from_store aid st
         ∨ (∃rel source. sys_relocation st = Some rel ∧ rel_target rel = aid
              ∧ st' = system_complete_relocation_handoff source aid st)"

lemma index_created_witness:                          (* Safety.thy *)
  "∃st. system_reachable st ∧ one_copy_state p (Suc t) st"
lemma a4_reallocation_witness:                        (* Safety.thy *)
  assumes "p ≠ p2"
  shows "∃st. system_reachable st ∧ p ∈ srv_failed (sys_routing st)
           ∧ srv_primary (sys_routing st) = Some p2 ∧ sys_primary_aid st = Some p2
           ∧ srv_primary_term (sys_routing st) = Suc (Suc t)
           ∧ pts_operation (sys_terms st) = Suc (Suc t)
           ∧ rt_in_sync (srv_tracker (sys_routing st)) = {}"
lemma a4_last_copy_failure_witness:                   (* Safety.thy *)
  "∃st. system_reachable st ∧ srv_primary (sys_routing st) = None
     ∧ srv_serving (sys_routing st) = {} ∧ p ∈ srv_failed (sys_routing st)
     ∧ rt_in_sync (srv_tracker (sys_routing st)) = {p}
     ∧ (∀st'. system_step⇧*⇧* st st' ⟶ rt_in_sync (srv_tracker (sys_routing st')) ≠ {})"
lemma a4_recovery_witness (3):                        (* Safety.thy *)
  "p ≠ r ⟹ 0 < t ⟹ ∃st. system_reachable st ∧ two_copy_state p r t st"
```

`one_copy_state p t st` (Safety.thy) fixes every field the later witnesses
read: p is the routing and acting primary at t, serving and in-sync in the
routing and the tracker, the tracker is in primary mode at GCP
`NO_OPS_PERFORMED` with nothing pending, permits, terms, engine and write
history are initial, listeners are enabled.

Grep facts: only `initialize_primary` and `promote_replica_to_primary` write
`srv_primary_term` (both + 1). Only the hand-over, the store recovery and the
relocation handoff write `sys_primary_aid`. Only the hand-over, the store
recovery and the crash clear `sys_acked_writes`. `sys_assign_shard_copy` is
gone; no other step makes a copy routing primary.

Bar (for the primary-allocation part; A4 stays OPEN):

1. No premise assumes the conclusion. `in_sync_never_empty_after_start` and
   `new_primary_after_start` assume reachability, an active copy at some
   state, and a run from it; non-emptiness comes from
   `system_serving_in_sync_ok` and the step lemma, not from a premise. The
   step lemmas assume only the step and that the primary changed. The
   witnesses assume only distinct ids and, for those built on two copies, a
   positive term. The step guards are Java preconditions: no primary, no
   active copy and an empty in-sync set for an empty-store allocation
   (`RoutingNodes.initializeShard`, `IndexMetadataUpdater.java:193-277`); the
   node acts on an initializing primary routing entry it does not hold yet
   (`IndexShard.recoverFromStore`); the master's start follows the node's
   post-recovery (D41); activation follows `updateShardState:682-688`
   (D42); promotion of a started copy only (`:704`, D43).
2. Reachability does the work. `system_terms_ok` is inductive: the store
   recovery takes the routing term, a promotion's term is the routing term
   when it starts, and the routing term never decreases
   (`system_step_routing_term_mono`). Without it the operation term could
   fall at a store recovery, so the M92 monotonicity lemma now needs it.
   `system_serving_in_sync_ok` is inductive because a start adds the copy to
   both sets and a failure keeps the in-sync ids of every remaining active
   copy (`in_sync_after_removal_keeps`). `in_sync_never_empty_after_start`
   combines it with the step lemma over an arbitrary run.
   `index_created_witness` builds its run from `system_initial` in five
   steps (allocate, store-recover, post-recovery, start, activate); the A4
   recovery, A3, failover and relocation witnesses start from it, so every
   two-copy witness now passes through a real index creation.
3. Criterion. The M96 "Not met" asked that primary allocation bump the term
   and that the node take over from the new copy. Both hold: an allocation
   raises the routing term, the node takes over only by a store recovery at
   that term, and the copy is active and in-sync only after the master's
   start. Once a copy has been active no empty-store primary is allocated
   again, and every later new primary is an active in-sync copy at a higher
   term or the relocation target. Not met:
   (a) a store-recovered copy can accept and ack writes before it is
   started, because permits do not check primary mode (A10); if it fails
   while initializing, a second empty-store allocation clears those acks
   (D40, O14). Java refuses the permit (`IndexShard.java:4345-4349`).
   (b) Existing-store allocation of an in-sync copy needs durable per-copy
   stores (A6, D39, O16).
   (c) Recovery limits stay with B11 and B17 (D26, O6, O10).
   (d) Failure and promotion are two steps and the term rises at the
   promotion or allocation, where Java promotes an active replica in the
   same routing change and raises the term at the active primary's failure
   (D25, D38, O5).
   Under D46, (a) and (d) are A4's own divergences and are resolved before
   A4 closes (M98, M99); (b) and (c) wait for their gaps. A4 stays OPEN.

Java checked at the pin: `IndexMetadataUpdater.java:53-68`
(`shardInitialized` raises the term for a primary), `:71-87` (`shardStarted`
adds the id), `:90-99` (`shardFailed` raises it only for an active primary
and records the first failed primary), `:178-279` (`updateInSyncAllocations`:
force-empty and stale primaries `:193-224`; standard path `:225-277`, adding
back the failed active primary when no active shard remains `:262-268`, the
non-empty assertion `:270-271`, written only if non-empty `:273-276`);
`ShardRouting.moveToUnassigned:493-504`; `RoutingNodes.java:410-427`
(`activePromotableReplicaWithHighestVersion`: active, promotable, on a node
still present, highest version), `:467-488` (`initializeShard`), `:552-559`
(`startShard`), `:623-719` (`failShard`: initializing replicas first
`:637-663`, relocation `:665-702`, active primary promotes `:705-707`),
`:721-756` (`unassignPrimaryAndPromoteActiveReplicaIfExists`);
`AllocationService.java:318-320` (ids removed only for failures marked
stale), `:778-814` (departed nodes' copies failed without removal);
`IndexShard.java:464-473` (constructor), `:634-636` (a primary applies the
master's in-sync set), `:682-688`, `:690`, `:704` (activation and asserts),
`:2182-2237` (`postRecovery`), `:3009-3016` (`recoverFromStore`),
`:4343-4352` (permits refused outside primary mode);
`StoreRecovery.java:390-482` (empty store `:452-463`, post-recovery
`:468-473`). No Java bug found.

Limits (recorded in FIDELITY_GAPS and the decisions named):

- Permits outside primary mode (O14; M98).
- Two-step failover and term timing (O5; M99).
- No existing-store allocation, no force-empty or stale-primary commands
  (D39, O16; A6).
- Departed nodes' copies leave the in-sync set (D44, O15; B13); Java's
  in-sync trimming beyond replicas + 1 is not modelled (no replica count).
- The shard-started message is not modelled; the master reads the node's
  listener state (D41). With crashes (A6) the master may start a copy whose
  node has since restarted.
- A crash does not reset the listeners (D40; A6).

Decision: A4 stays OPEN. M98 refuses primary permits outside primary mode
and proves that a store recovery clears no accepted or acked write (O14);
M99 merges failure and promotion with the term rising at the failure (O5).
