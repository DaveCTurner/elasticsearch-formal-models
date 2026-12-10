# M96-R report

Key statements (`System.thy` unless noted):

```isabelle
| sys_master_initialize_replica:
    "srv_primary (sys_routing st) = Some p ⟹
     p ∈ srv_serving (sys_routing st) ⟹
     p ∉ srv_failed (sys_routing st) ⟹
     aid ∉ sys_used_allocations st ⟹
     aid ∉ srv_assigned (sys_routing st) ⟹
     aid ∉ srv_failed (sys_routing st) ⟹
     aid ∉ sys_retired_allocations st ⟹
     system_step st
       (st⦇sys_routing := initialize_replica aid (sys_routing st),
           sys_used_allocations := insert aid (sys_used_allocations st),
           sys_peer_allocations := insert aid (sys_peer_allocations st)⦈)"
| sys_recovery_start:
    "sys_recoveries st aid = None ⟹
     aid ∉ sys_retired_allocations st ⟹
     srv_primary (sys_routing st) = Some source ⟹
     source ∈ srv_serving (sys_routing st) ⟹
     sys_primary_aid st = Some source ⟹
     rt_primary_mode (sys_tracker st) ⟹
     permit_available (sys_permits st) ⟹
     rt_local_checkpoints (sys_tracker st) aid ≠ None ⟹
     aid ≠ source ⟹
     system_step st
       (st⦇sys_recoveries := (sys_recoveries st)(aid ↦
             peer_recovery_initial source (srv_relocation_target (sys_routing st) = Some aid))⦈)"
| sys_recovery_initiate_tracking:
    "sys_recoveries st aid = Some rr ⟹
     prc_phase rr = Recovery_started ⟹ ¬ prc_failed rr ⟹
     sys_primary_aid st = Some (prc_source rr) ⟹
     aid ∉ sys_retired_allocations st ⟹
     permit_available (sys_permits st) ⟹
     initiate_tracking aid (sys_tracker st) = Some tracker' ⟹
     system_step st
       (st⦇sys_tracker := tracker',
           sys_replicas := (sys_replicas st)(aid :=
             replica_engine_of_primary (sys_primary st) (rt_global_checkpoint (sys_tracker st))),
           sys_recoveries := (sys_recoveries st)(aid ↦ rr⦇prc_phase := Recovery_tracked⦈)⦈)"
| sys_recovery_mark_in_sync:
    "sys_recoveries st aid = Some rr ⟹
     prc_phase rr = Recovery_tracked ⟹ ¬ prc_failed rr ⟹
     sys_primary_aid st = Some (prc_source rr) ⟹
     aid ∉ sys_retired_allocations st ⟹
     permit_available (sys_permits st) ⟹
     begin_mark_allocation_in_sync aid
       (lcp_processed_checkpoint (res_lcp (sys_replicas st aid))) (sys_tracker st) =
       Some (tracker', waiting) ⟹
     system_step st
       (st⦇sys_tracker := tracker',
           sys_recoveries := (sys_recoveries st)(aid ↦ rr⦇prc_phase := Recovery_marking⦈)⦈)"
| sys_recovery_finalize:
    "sys_recoveries st aid = Some rr ⟹
     prc_phase rr = Recovery_marking ⟹ ¬ prc_failed rr ⟹
     sys_primary_aid st = Some (prc_source rr) ⟹
     aid ∈ rt_in_sync (sys_tracker st) ⟹
     system_step st
       (st⦇sys_recoveries := (sys_recoveries st)(aid ↦ rr⦇prc_phase := Recovery_finalized⦈)⦈)"
| sys_recovery_done:
    "sys_recoveries st aid = Some rr ⟹
     prc_phase rr = Recovery_finalized ⟹ ¬ prc_failed rr ⟹
     (prc_primary_relocation rr ⟶ sys_primary_aid st = Some aid) ⟹
     system_step st
       (st⦇sys_recoveries := (sys_recoveries st)(aid ↦ rr⦇prc_phase := Recovery_done⦈)⦈)"
| sys_recovery_fail:
    "sys_recoveries st aid = Some rr ⟹ recovery_running rr ⟹
     system_step st
       (st⦇sys_recoveries := (sys_recoveries st)(aid ↦ rr⦇prc_failed := True⦈),
           sys_tracker := interrupt_pending_in_sync_wait aid (sys_tracker st)⦈)"
| sys_master_start_replica:
    "aid ∈ system_initializing_copies st ⟹
     srv_relocation_target (sys_routing st) ≠ Some aid ⟹
     sys_recoveries st aid = Some rr ⟹ prc_phase rr = Recovery_done ⟹
     system_step st (st⦇sys_routing := start_replica aid (sys_routing st)⦈)"
| sys_tracker_update_from_master:
    "update_from_master version (rt_in_sync (srv_tracker (sys_routing st)))
       (system_initializing_copies st) (sys_tracker st) = Some tracker' ⟹
     rt_in_sync (srv_tracker (sys_routing st)) ∩ sys_retired_allocations st = {} ⟹
     system_step st (st⦇sys_tracker := tracker'⦈)"

(* new guards of the relocation steps *)
| sys_relocation_block_operations:
    "… srv_relocation_target (sys_routing st) = Some target ⟹
     sys_recoveries st target = Some rr ⟹ prc_phase rr = Recovery_finalized ⟹
     ¬ prc_failed rr ⟹ prc_source rr = source ⟹ prc_primary_relocation rr ⟹
     target ∈ rt_in_sync (sys_tracker st) ⟹ …"
| sys_master_complete_relocation:
    "… sys_primary_aid st = Some target ⟹
     sys_recoveries st target = Some rr ⟹ prc_phase rr = Recovery_done ⟹ …"

definition system_replication_targets st =
  rt_tracked (sys_tracker st) ∩ srv_assigned (sys_routing st) - set_option (sys_primary_aid st)

definition system_initializing_copies st =
  srv_assigned (sys_routing st) - srv_serving (sys_routing st) - srv_failed (sys_routing st)

definition tracker_tracking_ok tracker ⟷        (* Replication_Tracker.thy *)
  rt_in_sync tracker ⊆ rt_tracked tracker
  ∧ rt_pending_in_sync tracker ⊆ rt_tracked tracker
  ∧ rt_pending_in_sync tracker ∩ rt_in_sync tracker = {}
  ∧ (rt_pending_in_sync tracker ≠ {} ⟶
       rt_primary_mode tracker ∧ ¬ rt_handoff_in_progress tracker)

lemma system_reachable_tracking_ok:
  "system_reachable st ⟹ system_tracking_ok st"   (* = tracker_tracking_ok (sys_tracker st) *)

definition system_allocation_ids st =
  known_allocation_ids (sys_tracker st) ∪ routing_ids (sys_routing st)
  ∪ set_option (sys_primary_aid st) ∪ dom (sys_recoveries st)
  ∪ rel_target ` set_option (sys_relocation st) ∪ sys_peer_allocations st

definition system_used_ok st ⟷ system_allocation_ids st ⊆ sys_used_allocations st

definition system_in_sync_ids st =
  rt_in_sync (sys_tracker st) ∪ rt_pending_in_sync (sys_tracker st)
  ∪ routing_in_sync_ids (sys_routing st)
  ∪ set_option (sys_primary_aid st) ∪ rel_target ` set_option (sys_relocation st)

definition system_peer_recovery_ok st ⟷
  (∀aid ∈ sys_peer_allocations st ∩ system_in_sync_ids st.
     ∃rr. sys_recoveries st aid = Some rr ∧ recovery_marked rr)

lemma system_reachable_peer_recovery:
  "system_reachable st ⟹ system_used_ok st ∧ system_peer_recovery_ok st"

theorem peer_copy_in_sync_only_after_recovery:
  assumes "system_reachable st"
    and "aid ∈ sys_peer_allocations st"
    and "aid ∈ rt_in_sync (sys_tracker st) ∨ aid ∈ rt_pending_in_sync (sys_tracker st)
         ∨ aid ∈ rt_in_sync (srv_tracker (sys_routing st))
         ∨ srv_primary (sys_routing st) = Some aid ∨ sys_primary_aid st = Some aid"
  shows "∃rr. sys_recoveries st aid = Some rr ∧ recovery_marked rr"

corollary system_step_new_replication_group:
  assumes "system_step st st'"
    and "sys_replications st w = None"
    and "sys_replications st' w = Some rop"
  shows "rop_targets rop =
           rt_tracked (sys_tracker st) ∩ srv_assigned (sys_routing st)
           - set_option (sys_primary_aid st)"
    and "rop_unavailable rop =
           rt_in_sync (sys_tracker st) - srv_assigned (sys_routing st)
           - set_option (sys_primary_aid st)"
    and "replication_may_ack rop ⟷ rop_targets rop ∪ rop_unavailable rop = {}"
    and "system_reachable st ⟹
           rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st)
             ⊆ rop_targets rop ∪ rop_unavailable rop"

corollary no_ack_right_after_mark_primary:
  assumes "system_reachable st"
    and "system_step st st'"
    and "sys_replications st w = None"
    and "sys_replications st' w = Some rop"
    and "rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st) ≠ {}"
  shows "¬ system_ack_ok st' w"

lemma a4_recovery_witness:   (* Safety.thy *)
  assumes pr: "p ≠ r"
  shows "∃st rr. system_reachable st ∧ r ∈ sys_peer_allocations st
           ∧ sys_recoveries st r = Some rr ∧ prc_phase rr = Recovery_tracked
           ∧ r ∈ system_replication_targets st ∧ r ∉ rt_in_sync (sys_tracker st)"
    and "∃st rr. system_reachable st ∧ r ∈ sys_peer_allocations st
           ∧ sys_recoveries st r = Some rr ∧ prc_phase rr = Recovery_marking
           ∧ r ∈ rt_in_sync (sys_tracker st) ∧ r ∈ system_initializing_copies st
           ∧ r ∉ rt_in_sync (srv_tracker (sys_routing st))"
    and "∃st. system_reachable st ∧ two_copy_state p r t st"

lemma a4_relocation_witness:   (* Safety.thy, part (5); parts (1)–(4) as in M95 *)
  assumes pq: "p ≠ q"
  shows …
    and "∃st w rr. system_reachable st ∧ w ∈ sys_acked_writes st
           ∧ wr_id w = d ∧ wr_seq_no w = 0
           ∧ q ∈ sys_peer_allocations st
           ∧ sys_recoveries st q = Some rr ∧ prc_phase rr = Recovery_tracked
           ∧ q ∈ system_replication_targets st ∧ q ∉ rt_in_sync (sys_tracker st)
           ∧ copy_has_processed st q w"
```

Only `sys_recovery_start` adds an entry to `sys_recoveries`; the other
recovery steps update an existing one, and nothing removes one (grep of
`sys_recoveries :=`). Only `sys_master_initialize_replica` and
`sys_master_start_relocation` add to `sys_peer_allocations`; those two and
`sys_assign_shard_copy` add to `sys_used_allocations`. The tracker's in-sync
set grows only by activation (of the routing primary, or of the acting
primary in the promotion's blocked step), the recovery's mark, notify of a
pending id, and the master's in-sync set through `update_from_master` (the
`*_sets` lemmas). The free mark and interrupt steps are gone.

Bar (for the recovery half; A4 stays OPEN):

1. No premise assumes the conclusion. `peer_copy_in_sync_only_after_recovery`
   assumes reachability, that the master allocated `aid` as a replica or
   relocation target (the ghost set records that master action and says
   nothing about recoveries), and that some part of the system treats
   `aid` as in-sync. The conclusion, a recovery that reached the mark, comes
   from the inductive invariant. The ghost premise leaves out exactly the
   copies `sys_assign_shard_copy` makes primary without a recovery, which
   is the M97 gap. `system_step_new_replication_group` (4) and
   `no_ack_right_after_mark_primary` assume reachability and the step, and
   the ack premise is the actual `system_ack_ok`. The witnesses assume only
   that the two ids differ. The step guards are Java preconditions (the
   source's routing check under a permit, tracking and mark under a permit,
   known and tracked ids, the master's started check), except the stand-ins
   recorded in D32–D36: the permit is tested, not held, while the mark waits;
   a fresh id is a ghost check (UUIDs); and the source's applied routing is
   its tracker's entry.
2. Reachability does the work. `system_peer_recovery_ok` does not hold of
   arbitrary states; it is inductive together with `system_used_ok`. A new
   replica or relocation target is a fresh id, so by `system_used_ok_fresh`
   it is in no in-sync set. A step that adds an id to one of the in-sync
   sets either adds one already in another of them (activation names the
   routing primary or the acting primary; the promotion handover and the
   master's promotion name a routing primary or a routing in-sync copy; the
   handoff's new acting primary is the relocation's target;
   `update_from_master` takes the master's in-sync set; notify moves a
   pending id), or sets the phase to marking in the same step (the mark), or
   needs a recovery at finalized (the block, which records the relocation's
   target) or done (the master's start and completion). A copy that
   `sys_assign_shard_copy` makes primary is fresh, so it is not a peer
   allocation. A failure keeps the phase. `system_tracking_ok` is
   inductive over every tracker operation, and it is what gives
   `system_step_new_replication_group` (4): an in-sync copy is tracked, so
   it is a target or unavailable. `a4_recovery_witness` builds its run from
   `system_initial` in ten steps (create, activate, initialize r, apply the
   routing, start, track, mark, finalize, done, master start). The
   relocation witness runs q's recovery inside the relocation, and (5) holds
   at the tracked state because the seeded engine processed the acked
   write.
3. Criterion. The M95 "Not met" bullet asked for a recovery per copy on the
   shared state and for the relocation target to join in-sync through a
   recovery, not a free mark. Both hold: each initialized copy gets its own
   recovery from the acting primary, created once per id and as often as
   the master initializes copies. Tracking puts the target in every later
   write's group and seeds its engine. Under reachability alone, a replica
   or relocation target is in-sync, pending, primary or acting primary only
   after its recovery's mark. The master starts it only after the recovery
   is done; the relocation block and completion need the target's recovery.
   Not met: the routing-removal criterion of the plan (D32, O13); a
   recovery is not retried for the same id (D33, O10); the handoff still
   installs the source's engine (D26, O6). Primary allocation still puts a
   fresh copy straight into serving and in-sync without a term bump. A4
   therefore stays OPEN.

Java checked: `RecoverySourceHandler.java:181-196` (routing check under a
primary permit, `DelayRecoveryException`, initializing asserted),
`:306-318` (`initiateTracking` under a permit, then `endingSeqNo`),
`:1182-1240` (`finalizeRecovery`: mark under a permit 1189-1201,
`updateGlobalCheckpointForShard` under a permit 1210-1219, primary
relocation hands off 1223-1240); `ReplicationTracker.java:1158-1219`
(`updateFromMaster`), `:1227-1239` (`initiateTracking`; unknown id throws,
"can happen if replica was removed from cluster but recovery process is
unaware of it yet"), `:1248-1300` (`markAllocationIdAsInSync`),
`:1328-1346` (`updateLocalCheckpoint` ignores unknown ids), `:822-827,
867-879` (invariant); `ReplicationGroup.java:47-73` (targets from tracked
ids); `RecoveryTarget.java:293-300` (`markAsDone`);
`PeerRecoveryTargetService.java:248-270` (retry for the same id);
`RoutingNodes.java:467-488` (`initializeShard`), `:552-606` (`startShard`;
on a primary relocation, initializing replicas reinitialized 573-603),
`:637-663` (failing a primary fails its initializing replicas), `:897-904`
with `ShardRouting.java:645-664` (reinitialized replicas get fresh ids);
`IndexMetadataUpdater.java:71`. No Java bug found.

Limits (recorded in FIDELITY_GAPS and the decisions named):

- Phases 1 and 2 are one exact copy at tracking: no file/operations
  choice, history check, retention lease, target translog or commit (D31,
  B11).
- Recovery steps check the source's tracker, not the master's routing; a
  recovery can run on after the master drops its target (D32, O13).
- One recovery per id, no retry; an aborted relocation does not fail the
  target's recovery (D33, O10, O11).
- The acting primary applies only the master's current routing (D35, O12);
  initializing replicas are not reinitialized when a primary relocation
  completes (O9).
- The mark tests a permit but holds none while waiting; the handoff refusal
  stands in (D36, B14).
- No acked-write theorem for copies that become in-sync later (A3's O2);
  the target's own engine is not installed at the handoff (D26, O6).
- Witnesses: no write before the recovery in `a4_recovery_witness`, no
  pending wait, no two recoveries at once.
- A crash keeps the recoveries, tracker and routing (A6).

Decision: A4 stays OPEN; primary allocation with a term bump, store
recovery and takeover is M97.
