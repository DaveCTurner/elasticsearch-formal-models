# M111-R report — A9 part 4 against Java; A9 stays open

## Key statements

```isabelle
(* System: the four new step premises (D63) *)
sys_replication_complete_mark_stale, sys_replication_complete_fail_shard:
  + aid ∉ rt_in_sync (srv_tracker (sys_routing st))
  + aid ∉ system_initializing_copies st
sys_promotion_activate (aid), sys_tracker_activate_primary (primary_aid):
  + rt_in_sync (srv_tracker (sys_routing st)) - {aid} ⊆ rt_in_sync (sys_tracker st)
sys_master_start_replica:
  + srv_primary (sys_routing st) ≠ Some aid
sys_recovery_start:
  + pts_pending (sys_terms st) = srv_primary_term (sys_routing st)

(* Started_Copies: routing views; System has
   routing_initializing R ≡ srv_assigned R - srv_serving R - srv_failed R *)
definition routing_recovering R = routing_initializing R - set_option (srv_primary R)
definition routing_known R = rt_in_sync (srv_tracker R) ∪ routing_initializing R
definition routing_assigned_ok R ⟷
  srv_serving R ⊆ srv_assigned R
  ∧ (∀t. srv_relocation_target R = Some t ⟶ t ∈ srv_assigned R)

(* Started_Copies: the invariant *)
definition recovery_ready rr ⟷ prc_phase rr = Recovery_finalized ∨ prc_phase rr = Recovery_done

definition started_retired_ok st ⟷
  sys_retired_allocations st ∩ routing_known (sys_routing st) = {}

definition started_term_ok st ⟷
  (∀s ∈ routing_recovering (sys_routing st). sys_recoveries st s ≠ None ⟶
     srv_primary_term (sys_routing st) ≤ pts_pending (sys_terms st))

definition started_replica_mode_ok st ⟷
  (¬ rt_primary_mode (sys_tracker st) ⟶
     (sys_primary_aid st ≠ None ⟶
        (∀s ∈ routing_recovering (sys_routing st). sys_recoveries st s = None))
     ∧ sys_replications st = Map.empty
     ∧ sys_accepted_writes st = {} ∧ sys_acked_writes st = {})

definition started_primary_mode_ok st ⟷
  (rt_primary_mode (sys_tracker st) ⟶
     srv_serving (sys_routing st) ⊆ rt_tracked (sys_tracker st)
     ∧ (∀a. sys_primary_aid st = Some a ⟶ a ∈ routing_known (sys_routing st) ⟶
           a ∈ rt_tracked (sys_tracker st))
     ∧ (∀s ∈ routing_recovering (sys_routing st). ∀rr. sys_recoveries st s = Some rr ⟶
           recovery_ready rr ⟶ s ∈ rt_tracked (sys_tracker st))
     ∧ (∀t ∈ rel_target ` set_option (sys_relocation st).
           t ∈ routing_known (sys_routing st) ⟶ t ∈ rt_tracked (sys_tracker st)))

definition system_started_copies_ok st ⟷
  started_retired_ok st ∧ routing_assigned_ok (sys_routing st) ∧ started_term_ok st
  ∧ started_replica_mode_ok st ∧ started_primary_mode_ok st

lemma system_reachable_started_copies_ok: "system_reachable st ⟹ system_started_copies_ok st"

(* Started_Copies: theorems *)
theorem retired_copy_never_started:
  assumes "system_reachable st"
  shows "sys_retired_allocations st ∩
           (rt_in_sync (srv_tracker (sys_routing st)) ∪ srv_serving (sys_routing st)
            ∪ system_initializing_copies st) = {}"

theorem replica_mode_writes_nothing:
  assumes "system_reachable st" and "¬ rt_primary_mode (sys_tracker st)"
  shows "sys_accepted_writes st = {}" and "sys_replications st = Map.empty"
    and "sys_acked_writes st = {}"
    and "sys_primary_aid st ≠ None ⟹ s ∈ system_initializing_copies st ⟹
           srv_primary (sys_routing st) ≠ Some s ⟹ sys_recoveries st s = None"

theorem primary_tracks_started_copies:
  assumes "system_reachable st" and "rt_primary_mode (sys_tracker st)"
  shows "srv_serving (sys_routing st) ⊆ rt_tracked (sys_tracker st)"
    and "sys_primary_aid st = Some a ⟹
           a ∈ rt_in_sync (srv_tracker (sys_routing st)) ∪ system_initializing_copies st ⟹
           a ∈ rt_tracked (sys_tracker st)"
    and "s ∈ system_initializing_copies st ⟹ srv_primary (sys_routing st) ≠ Some s ⟹
           sys_recoveries st s = Some rr ⟹ prc_phase rr ∈ {Recovery_finalized, Recovery_done} ⟹
           s ∈ rt_tracked (sys_tracker st)"

lemma system_reachable_serving_assigned:
  "system_reachable st ⟹ srv_serving (sys_routing st) ⊆ srv_assigned (sys_routing st)"

theorem new_replication_targets_started_copies:
  assumes "system_reachable st" and "system_step st st'"
    and "sys_replications st w = None" and "sys_replications st' w = Some rop"
  shows "srv_serving (sys_routing st) - set_option (sys_primary_aid st) ⊆ rop_targets rop"

(* Safety: witnesses *)
lemma a3_replication_witnesses:  assumes "p ≠ r"  shows ... and
  "∃st st' w rop. system_reachable st ∧ system_step st st'
     ∧ sys_replications st w = None ∧ sys_replications st' w = Some rop
     ∧ srv_serving (sys_routing st) = {p, r} ∧ sys_primary_aid st = Some p
     ∧ rt_primary_mode (sys_tracker st) ∧ rop_targets rop = {r}"                     (4)

lemma a9_started_copies_witness:
  assumes "p ≠ r"
  shows "∃st st' w rop. system_reachable st ∧ system_step st st'
           ∧ sys_replications st w = None ∧ sys_replications st' w = Some rop
           ∧ rt_primary_mode (sys_tracker st)
           ∧ srv_serving (sys_routing st) - set_option (sys_primary_aid st) = {r}
           ∧ r ∈ rop_targets rop"                                                    (1)
    and "∃st. system_reachable st ∧ r ∈ sys_retired_allocations st"                 (2)
    and "∃st. system_reachable st ∧ ¬ rt_primary_mode (sys_tracker st)"             (3)
```

## D13 bar

1. No premise assumes a conclusion. The theorems take reachability, the
   tracker's mode and, for the last, a step that creates a write's
   replication operation. The conclusions are about the retired set against
   the master's routing, the accepted, replicated and acked sets, and the
   tracker's tracked set against the routing's started copies. The new step
   premises are guards on single steps:
   - The completion premise puts the copy outside the master's in-sync
     and initializing sets only at the moment it is retired. That it stays
     outside needs the routing steps: the master adds to its in-sync set
     and its initializing copies only copies it already knows or fresh ids.
   - The activation premise gives tracking only at activation. The started
     copies change afterwards: the master starts replicas and completes
     relocations, the primary applies routing updates, and copies fail.
2. Reachability does the work. `system_started_copies_ok` is proved by
   induction over all 75 step rules (`system_step_preserves_started_copies_ok`).
   - Named cases cover the recovery start, the promotion's start and
     activation, the two store recoveries, the primary's crash and the
     tracker's activation.
   - The master's steps go through `started_copies_ok_routing_step`. Each
     step's routing lemma bounds the new known and recovering sets by the
     old ones plus fresh ids (not used, so no recovery, not the acting
     primary, not a relocation target), and a term rise empties the
     recovering set.
   - Every other step goes through `started_copies_ok_frame`. These are the
     recovery steps, the handoff, the writes, the acks, the replica permit,
     the responses and completions, and the routing update with
     `update_from_master_tracked`.
   - The master's start of a replica uses the recovery part: the copy's
     recovery is done, so the tracker tracks it. The relocation's
     completion uses the relocation part. The promotion's start uses the
     term part: its pending term is below the routing's, so no recovering
     copy has a record.
   - The proof also reads the existing reachable invariants:
     `system_serving_in_sync_ok` (started copies are in the master's
     in-sync set), `tracker_tracking_ok`, the used-allocation invariant,
     `started_primary_ok`, `relocation_target_ok` and
     `system_relocation_ok`.
3. Wording. FIDELITY_GAPS A9 item (a), "acked writes survive failover",
   needs every acked write on the copy that takes over. M111 proves the
   replication half: each write's replication operation targets every
   started copy other than the acting primary. That such a copy then
   processed every acked write, and that a takeover by a copy of the line
   keeps them, is M112. M111's criterion (`M111.md`) holds:
   - the four premises are in place;
   - (a), (c) and (d) hold as planned, and (b) with "at most" for "is";
   - the theorems are proved;
   - the witnesses reach every changed rule but the mark-stale completion
     (see Limits).

Witnesses (premises jointly satisfiable).
- `a9_started_copies_witness`:
  - (1), from `a3_replication_witnesses` (4): `p` and `r` are started, `p`
    is the acting primary in primary mode, and the step that creates the
    write's operation targets `r`. These are the premises of
    `new_replication_targets_started_copies` and
    `primary_tracks_started_copies` (1) and (2), with a non-empty set of
    started copies other than `p`.
  - (2): `r` is retired after the master failed it, the non-trivial case
    of `retired_copy_never_started`.
  - (3): the initial state is reachable in replica mode, the premise of
    `replica_mode_writes_nothing` (1)–(3).
- The existing runs reach the changed rules with their new premises:
  - the tracker's activation: `index_created_witness`, `a6_restart_witness`,
    `a6_history_witness`;
  - the promotion's activation: `a4_failover_witness`;
  - the recovery start: `a4_recovery_witness`, `a9_line_copies_witness`,
    `a4_relocation_witness`;
  - the replica start: `a4_recovery_witness`;
  - the fail-shard completion: `a3_replication_witnesses` (3), where the
    master fails `r` first.

## Java checked (pin `63c8c5e8a0cc`)

- `ShardFailedTaskExecutor.java:83-148`. A request from an older term fails
  with `NoLongerPrimaryShardException`. Otherwise the master fails a copy
  with a routing entry (and may mark it stale), or marks stale an in-sync
  id with none, and calls `taskContext.success` only after
  `applyFailedShards`.
- `ReplicationOperation.java:242-246`, `:332-337`. The primary continues
  only on the answer to `markShardCopyAsStaleIfNeeded` or
  `failShardIfNeeded`.
- `IndexShard.java:634-636`. For a primary routing, `updateShardState`
  calls `replicationTracker.updateFromMaster` before `activatePrimaryMode`
  for a started recovering primary (`:686`) and in the promotion (`:741`).
- `ShardStartedTaskExecutor.java:113-136`. A started-shard entry for a
  primary from an older term is ignored.
- `PeerRecoverySourceService.java:186-189`. The source must be an active
  primary; `IndexShard.java:682-727` is where its term follows the routing.
- `RoutingNodes.failShard` (`:637-663`) fails the initializing replicas
  with the primary; the model's `copies_failed_with` does too, and the
  routing lemmas follow it.

## Limits

- The master's term check on a fail-shard or mark-stale request is not
  modelled (B13). The completion reads the master's current routing, a
  superset of Java's runs.
- No witness reaches the mark-stale completion, as before M111. Its new
  premise is the fail-shard completion's.
- No witness reaches the premises of `replica_mode_writes_nothing` (4), an
  acting primary in replica mode with an initializing copy other than the
  routing's primary. Nor does one reach those of
  `primary_tracks_started_copies` (3), an initializing copy with a
  finalized recovery in primary mode, as a stated conclusion. The recovery
  run passes through the latter state.
- The targets are claimed for started copies. Tracked initializing copies
  are targets too, but M111 does not claim them; M112's coverage set adds
  them.
- A target need not have processed the write: it may fail and be removed,
  or still be pending. That every started copy processed every acked write
  is M112.

## Decision

M111 is accepted as A9 part 4. On every reachable state:
- a retired copy is never in the master's in-sync set, started or
  initializing;
- in replica mode nothing is accepted, replicated or acked;
- in primary mode the tracker tracks every started copy, so each write's
  replication operation targets every started copy other than the acting
  primary.

Four of Java's orders are premises (D63), and the witnesses reach the
theorems' premises. A9 stays OPEN. Next: M112, every started copy
processed every acked write, a takeover by a copy of the line keeps them,
and A9 closes.
