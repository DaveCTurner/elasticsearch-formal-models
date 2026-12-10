# M99-R report

Key statements (`Shard_Failure.thy`, then `System.thy`, then `Safety.thy`):

```isabelle
definition active_primary_fails aid modify_step outcome st ⟷
  copy_failure_applies aid modify_step outcome st      (* assigned, not failed, CAS allowed, success *)
  ∧ srv_primary st = Some aid ∧ aid ∈ srv_serving st

definition promotion_candidates aid st =
  srv_serving st ∩ rt_in_sync (srv_tracker st) - insert aid (srv_failed st)

definition promoted_copy aid choice st =
  (if promotion_candidates aid st = {} then None
   else if (∃r. choice = Some r ∧ r ∈ promotion_candidates aid st) then choice
   else Some (SOME r. r ∈ promotion_candidates aid st))

definition fail_and_promote aid choice modify_step outcome st =
  (if active_primary_fails aid modify_step outcome st
   then (fail_shard_copy aid modify_step outcome st)⦇
          srv_primary := promoted_copy aid choice st,
          srv_primary_term := Suc (srv_primary_term st)⦈
   else fail_shard_copy aid modify_step outcome st)

definition fail_node_copies aids choice modify_step outcome st =
  (let st' = fold (λaid s. fail_and_promote aid (choice aid) modify_step outcome s) aids st
   in st'⦇srv_primary_term := min (srv_primary_term st') (Suc (srv_primary_term st))⦈)

lemma fail_and_promote_new_primary:
  assumes "srv_primary (fail_and_promote aid choice modify_step outcome st) = Some a"
    and "srv_primary st ≠ Some a"
  shows "a ∈ srv_serving st ∧ a ∈ rt_in_sync (srv_tracker st)
         ∧ srv_primary_term (fail_and_promote aid choice modify_step outcome st) =
             Suc (srv_primary_term st)"

lemma fail_node_copies_term:
  "srv_primary_term st ≤ srv_primary_term (fail_node_copies aids choice modify_step outcome st)"
  "srv_primary_term (fail_node_copies aids choice modify_step outcome st) ≤
     Suc (srv_primary_term st)"

definition relocation_target_ok st ⟷
  (∀t. srv_relocation_target st = Some t ⟶
     t ∉ srv_serving st ∧ t ∉ srv_failed st ∧ (∃s. srv_primary st = Some s ∧ s ≠ t))

definition started_primary_ok st ⟷
  srv_serving st ∩ srv_failed st = {}
  ∧ (srv_serving st ∪ (srv_assigned st - srv_failed st - set_option (srv_primary st)) ≠ {}
     ⟶ (∃p. srv_primary st = Some p ∧ p ∈ srv_serving st))

| sys_fail_shard_copy:                                   (* System *)
    "system_step st (st⦇sys_routing :=
       fail_and_promote aid choice modify_step outcome (sys_routing st)⦈)"
| sys_fail_node_copies:
    "system_step st (st⦇sys_routing :=
       fail_node_copies aids choice modify_step outcome (sys_routing st)⦈)"
| sys_unassign_shard_copy:
    "srv_primary (sys_routing st) ≠ Some aid ⟹                       (* new *)
     system_step st (st⦇sys_routing :=
       unassign_shard_copy aid modify_step outcome (sys_routing st)⦈)"
(* sys_master_promote_replica: removed *)

lemma system_reachable_relocation_target_ok:
  "system_reachable st ⟹ relocation_target_ok (sys_routing st)"
lemma system_reachable_started_primary_ok:
  "system_reachable st ⟹ started_primary_ok (sys_routing st)"

theorem started_copy_has_started_primary:
  assumes "system_reachable st" and "srv_serving (sys_routing st) ≠ {}"
  shows "∃p. srv_primary (sys_routing st) = Some p ∧ p ∈ srv_serving (sys_routing st)"

theorem failure_promotes_started_copy:
  assumes reach: "system_reachable st"
    and fail: "sys_routing st' = fail_and_promote aid choice modify_step outcome (sys_routing st)
               ∨ sys_routing st' = fail_node_copies aids choices modify_step outcome (sys_routing st)"
    and new: "srv_primary (sys_routing st') = Some a"
    and old: "srv_primary (sys_routing st) ≠ Some a"
  shows "a ∈ srv_serving (sys_routing st) ∧ a ∈ rt_in_sync (srv_tracker (sys_routing st))
         ∧ a ∈ srv_serving (sys_routing st') ∧ a ∉ srv_failed (sys_routing st')
         ∧ srv_primary_term (sys_routing st) < srv_primary_term (sys_routing st')"

lemma system_step_routing_term_at_most_one:              (* added in review *)
  assumes "system_step st st'"
  shows "srv_primary_term (sys_routing st') ≤ Suc (srv_primary_term (sys_routing st))"

lemma system_step_new_routing_primary:                   (* statement unchanged *)
  assumes step: "system_step st st'"
    and new: "srv_primary (sys_routing st') = Some aid"
    and old: "srv_primary (sys_routing st) ≠ Some aid"
  shows "srv_primary_term (sys_routing st) < srv_primary_term (sys_routing st')
           ∧ (aid ∈ srv_serving (sys_routing st) ∧ aid ∈ rt_in_sync (srv_tracker (sys_routing st))
              ∨ aid ∉ sys_used_allocations st ∧ srv_serving (sys_routing st) = {}
                ∧ rt_in_sync (srv_tracker (sys_routing st)) = {})
         ∨ srv_relocation_target (sys_routing st) = Some aid
           ∧ srv_primary_term (sys_routing st') = srv_primary_term (sys_routing st)"

lemma a4_failover_witness:                               (* Safety; statement unchanged *)
  assumes pr: "p ≠ r" and t: "0 < t"
  shows "∃s_ack w st. system_reachable s_ack ∧ w ∈ sys_acked_writes s_ack
           ∧ wr_id w = d ∧ wr_content w = c ∧ wr_seq_no w = 0 ∧ wr_term w = t
           ∧ system_step⇧*⇧* s_ack st
           ∧ srv_primary (sys_routing st) = Some r ∧ sys_primary_aid st = Some r
           ∧ p ∈ srv_failed (sys_routing st)
           ∧ srv_primary_term (sys_routing st) = Suc t ∧ pts_operation (sys_terms st) = Suc t
           ∧ rt_primary_mode (sys_tracker st) ∧ r ∈ rt_in_sync (sys_tracker st)
           ∧ system_realtime_get st d = Realtime_from_internal c"
    and "∃st req w2. system_reachable st ∧ ... ∧ pwr_if_seq_no req = Some 0
           ∧ pwr_if_primary_term req = Some t ∧ w2 ∈ sys_accepted_writes st
           ∧ w2 = write_receipt_of req (Suc t) 1 (wr_version w2) ∧ ..."
lemma a4_reallocation_witness:                           (* unchanged statement; p's failure keeps t + 1 *)
  ... srv_primary_term (sys_routing st) = Suc (Suc t) ∧ pts_operation (sys_terms st) = Suc (Suc t) ...
lemma a4_last_copy_failure_witness:
  shows "∃st. system_reachable st ∧ srv_primary (sys_routing st) = None
           ∧ srv_serving (sys_routing st) = {} ∧ p ∈ srv_failed (sys_routing st)
           ∧ rt_in_sync (srv_tracker (sys_routing st)) = {p}
           ∧ srv_primary_term (sys_routing st) = Suc (Suc t)          (* new *)
           ∧ (∀st'. system_step⇧*⇧* st st' ⟶ rt_in_sync (srv_tracker (sys_routing st')) ≠ {})"
```

In the failover witness the step from s10 to s12 is now one
`sys_fail_shard_copy` with `fail_and_promote p (Some r)`: r is a candidate
(started, in-sync, not failed) and p is the started routing primary, so
`promoted_copy_named` gives `srv_primary = Some r` and the term becomes
t + 1 in that step. The rest of the run is unchanged.

Grep facts: no rule mentions `promote_replica_to_primary` or
`sys_master_promote_replica`. The routing view is written only by the
master's steps (`System.thy:1281`, `:1349`, `:1397`, `:1465`, `:1494`,
`:1507`, `:1510`, `:1514`, `:1519`) and by the cluster-state observer, which
changes only `srv_cluster` (`:150`). The replication's fail-shard and
mark-stale completions (`:1683-1700`) change only the operation, the acting
primary's tracker and the retired set, not the routing.

Bar for M99:

1. No premise assumes the conclusion. `started_copy_has_started_primary`
   assumes reachability and a started copy. `failure_promotes_started_copy`
   assumes reachability, that the next routing is a fail step's result and
   that the primary changed; that the new primary was a started in-sync copy,
   stays started and not failed, and that the term rose are concluded.
   `system_step_routing_term_at_most_one` assumes a step. The only new guard,
   `srv_primary (sys_routing st) ≠ Some aid` on the unassign step, is Java's:
   `IndexRoutingTable.removeReplica` takes only copies with
   `primary() == false` (`:712`).
2. Reachability does the work. `relocation_target_ok` is an induction over
   every routing case, using `system_used_ok` (reachable, M96) for the
   freshness of a new relocation target. `started_primary_ok` is an
   induction over every routing case, using `relocation_target_ok` (the
   relocation target, which fails with the primary, is never a candidate)
   and `system_serving_in_sync_ok` (reachable, M97: every started copy is
   in-sync, so a candidate exists whenever another copy is started). The
   initialize-replica step's guard needs a started primary.
3. Criterion (`M99.md`): failure and promotion happen in one routing change.
   The term rises at an active primary's failure, whether or not a copy is
   promoted (`fail_and_promote_primary(2)`, last-copy witness), and not at an
   initializing primary's failure (reallocation witness). It rises at most
   once per change (`fail_node_copies_term`,
   `system_step_routing_term_at_most_one`). A copy is promoted exactly when
   Java promotes one: when the active primary fails and some other copy is
   started (`started_primary_ok`). No reachable state has a started copy
   without a started primary (`started_copy_has_started_primary`), so the
   two-step window of D25 is gone.

Bar for A4 as a whole (closure, D49):

```isabelle
theorem relocation_blocks_writes:
  assumes reach: "system_reachable st"
    and rel: "sys_relocation st = Some rel" and phase: "rel_phase rel ≠ Relocation_blocked"
  shows "op_active (sys_permits st) = 0"
    and "system_step st st' ⟹ sys_accepted_writes st' ⊆ sys_accepted_writes st"

theorem peer_copy_in_sync_only_after_recovery:
  assumes "system_reachable st" and "aid ∈ sys_peer_allocations st"
    and "aid ∈ rt_in_sync (sys_tracker st) ∨ aid ∈ rt_pending_in_sync (sys_tracker st)
         ∨ aid ∈ rt_in_sync (srv_tracker (sys_routing st))
         ∨ srv_primary (sys_routing st) = Some aid ∨ sys_primary_aid st = Some aid"
  shows "∃rr. sys_recoveries st aid = Some rr ∧ recovery_marked rr"

lemma system_step_new_acting_primary:
  assumes step: "system_step st st'"
    and new: "sys_primary_aid st' = Some aid" and old: "sys_primary_aid st ≠ Some aid"
  shows "srv_primary (sys_routing st) = Some aid ∧ aid ∈ srv_serving (sys_routing st)
           ∧ st' = system_hand_over_primary aid st
         ∨ srv_primary (sys_routing st) = Some aid ∧ aid ∈ system_initializing_copies st
           ∧ rt_in_sync (srv_tracker (sys_routing st)) = {}
           ∧ st' = system_recover_from_store aid st
         ∨ (∃rel source. sys_relocation st = Some rel ∧ rel_target rel = aid
              ∧ st' = system_complete_relocation_handoff source aid st)"

lemma a4_relocation_witness:
  assumes pq: "p ≠ q" and t: "0 < t"
  shows "∃s_ack w st. system_reachable s_ack ∧ w ∈ sys_acked_writes s_ack ∧ ...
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
    and "∃st req w2. system_reachable st ∧ ... (q accepts a CAS on (0, t) at seqno 1)"
    and ... (q's own engine has processed w while tracked, before in-sync)

lemma a4_recovery_witness:
  assumes pr: "p ≠ r" and t: "0 < t"
  shows "∃st rr. system_reachable st ∧ r ∈ sys_peer_allocations st
           ∧ sys_recoveries st r = Some rr ∧ prc_phase rr = Recovery_tracked
           ∧ r ∈ system_replication_targets st ∧ r ∉ rt_in_sync (sys_tracker st)"
    and "∃st rr. system_reachable st ∧ r ∈ sys_peer_allocations st
           ∧ sys_recoveries st r = Some rr ∧ prc_phase rr = Recovery_marking
           ∧ r ∈ rt_in_sync (sys_tracker st) ∧ r ∈ system_initializing_copies st
           ∧ r ∉ rt_in_sync (srv_tracker (sys_routing st))"
    and "∃st. system_reachable st ∧ two_copy_state p r t st"
```

1. No premise assumes the conclusion. The witnesses assume distinct ids and
   a positive term only. The theorems assume reachability and a step, a fail
   step's routing, a started copy, a relocation past its block, or a peer
   copy that some part of the system treats as in-sync. None assumes the
   promotion, relocation or recovery fact it concludes.
2. Each rests on an inductive invariant proved over every step:
   `system_terms_ok`, `system_serving_in_sync_ok`, `system_unstarted_ok`,
   `system_used_ok` with `system_peer_recovery_ok`, `system_relocation_ok`,
   `relocation_target_ok`, `started_primary_ok`.
3. A4's criterion is that promotion and relocation are reachable in System,
   created from the routing and the acting primary's state. They are, and
   only through Java's triggers: `system_step_new_routing_primary`,
   `system_step_new_acting_primary` and
   `peer_copy_in_sync_only_after_recovery` say how a copy becomes routing
   primary, acting primary or in-sync, and each witness reaches its event
   from index creation with an acked write, which the new primary serves
   and then updates under CAS. A4's "why it matters" (T1–T3 across failover
   and relocation) holds across relocation, which keeps the write history.
   Across a failover T1–T3 cover writes since the takeover, and the
   failover witness shows the earlier acked write served and CAS-updated.
   The general theorem needs a history that spans engines (A9, A6; D23,
   O4).

Java checked at the pin: `RoutingNodes.java:410-427`
(`activePromotableReplicaWithHighestVersion`: active, promotable, node still
in the routing, newest version first), `:623-719` (`failShard`; initializing
replicas `:637-663`, relocation `:665-679`, initializing primary
`:682-686`, active primary `:705-707`, `shardFailed` `:716`), `:721-756`
(`unassignPrimaryAndPromoteActiveReplicaIfExists`; with no candidate the
remaining copies, asserted unpromotable, fail too, `:731-751`);
`IndexMetadataUpdater.java:53-68` (`shardInitialized`), `:90-99`
(`shardFailed`: term only for an active primary; first failed primary kept),
`:141-149` (`increaseTerm` applied once), `:262-268` (failed primary's id
written back when no active copy remains);
`AllocationService.java:778-814` (`disassociateDeadNodes`);
`IndexRoutingTable.java:692-720` (`removeReplica`, `:712`);
`ReplicaAfterPrimaryActiveAllocationDecider.java:29-38`. No Java bug found.

Limits (recorded in FIDELITY_GAPS A4 and the decisions named):

- The step names the promoted copy; Java picks by node version and skips
  copies on nodes already gone. Any of Java's choices is one of the model's.
- A node's copies fail in list order, so a copy promoted early in the list
  can fail later in the same change, as in Java's batches. When no active
  copy remains, Java writes back the first failed primary's id and the model
  keeps the last (O15, B13).
- The master's completion of a replication's fail-shard is a free step
  with no term check and does not change the routing (B13, M93 limits).
- Allocation from an existing store (A6, O16); recovery's limits (B11, B17;
  O6, O9, O10); acks across failover (A9, A6; D23, O4).

Decision: M99's criterion holds. A4 is CLOSED (D49, unattended; O17 for a
second look): O5 and O14, which D46 assigned to A4, are resolved, and the
limits above stay open in the gaps that add the parts they need.
