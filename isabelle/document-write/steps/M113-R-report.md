# M113-R report — O3 against Java: the primary's tracker keeps a removed copy until the routing update

## Key statements

```isabelle
(* System: the completions retire the copy and leave the tracker *)
| sys_replication_complete_mark_stale:
    "sys_replications st w = Some rop ⟹
     complete_mark_stale aid rop = Some rop' ⟹
     aid ∉ rt_in_sync (srv_tracker (sys_routing st)) ⟹
     aid ∉ system_initializing_copies st ⟹
     system_step st
       (st⦇sys_replications := (sys_replications st)(w ↦ rop'),
           sys_retired_allocations := insert aid (sys_retired_allocations st)⦈)"
(* sys_replication_complete_fail_shard: the same with complete_fail_shard *)

(* System: the routing update, with no retired-id premise *)
| sys_tracker_update_from_master:
    "update_from_master version (rt_in_sync (srv_tracker (sys_routing st)))
       (system_initializing_copies st) (sys_tracker st) = Some tracker' ⟹
     system_step st (st⦇sys_tracker := tracker'⦈)"

(* System: the invariant, without "no retired id in the tracker's in-sync set" *)
definition system_replication_ok st ⟷
  (∀w rop. sys_replications st w = Some rop ⟶ replication_copies_ok st w rop)
  ∧ (∀w ∈ sys_acked_writes st. ∃rop. sys_replications st w = Some rop ∧ replication_may_ack rop)

theorem acked_write_replicated_or_removed:
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
  shows "∃rop. sys_replications st w = Some rop ∧ replication_may_ack rop
           ∧ (∀aid ∈ rop_targets rop.
                copy_has_processed st aid w ∨ aid ∈ sys_retired_allocations st)
           ∧ (∀aid ∈ rop_unavailable rop. aid ∈ sys_retired_allocations st)"

theorem acked_write_durable_on_replicas:
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
  shows "∃rop. sys_replications st w = Some rop ∧ replication_may_ack rop
           ∧ (∀aid ∈ rop_targets rop.
                (∃awa. sys_replica_after_writes st aid w = Some awa
                   ∧ after_write_may_respond awa
                   ∧ (awa_durability awa = Durability_request ⟶
                        replica_holds_durably (sys_replicas st aid) (replica_op_of_receipt w)))
                ∨ aid ∈ sys_retired_allocations st)"

(* Safety: in-sync is the master's set *)
theorem acked_write_on_in_sync_copies:
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
  shows "∃rop. sys_replications st w = Some rop ∧ replication_may_ack rop
           ∧ (∀aid ∈ rt_in_sync (srv_tracker (sys_routing st)).
                aid ∈ rop_targets rop ∪ rop_unavailable rop ⟶ copy_has_processed st aid w)"

theorem acked_request_write_durable_in_replica_stores:
  assumes r: "system_reachable st" and acked: "w ∈ sys_acked_writes st"
    and rop: "sys_replications st w = Some rop" and tgt: "aid ∈ rop_targets rop"
    and insync: "aid ∈ rt_in_sync (srv_tracker (sys_routing st))"
    and replica: "sys_primary_aid st ≠ Some aid" and live: "aid ∉ sys_crashed_copies st"
  shows "∃awa. sys_replica_after_writes st aid w = Some awa ∧ after_write_may_respond awa
           ∧ (awa_durability awa = Durability_request ⟶
                store_has_op (system_durable_store st aid) (receipt_translog_op w))"
(* acked_request_write_survives_replica_crash: the same insync premise *)

(* Safety: the window and its end *)
lemma a3_replication_witnesses:
  fixes d c orig p r  assumes pr: "p ≠ r"
  shows ... and
    "∃st w rop. system_reachable st ∧ w ∈ sys_acked_writes st
       ∧ sys_replications st w = Some rop ∧ rop_targets rop = {r}
       ∧ rop_copies rop r = Some Copy_removed
       ∧ ¬ copy_has_processed st r w
       ∧ r ∉ rt_in_sync (srv_tracker (sys_routing st))
       ∧ r ∈ rt_in_sync (sys_tracker st)
       ∧ r ∈ sys_retired_allocations st"                                         (3)
    and ... and
    "∃st st'. system_reachable st ∧ system_step st st'
       ∧ r ∈ sys_retired_allocations st ∧ r ∈ rt_in_sync (sys_tracker st)
       ∧ st' = st⦇sys_tracker := sys_tracker st'⦈
       ∧ (∃v. update_from_master v (rt_in_sync (srv_tracker (sys_routing st)))
                (system_initializing_copies st) (sys_tracker st) = Some (sys_tracker st'))
       ∧ r ∉ rt_in_sync (sys_tracker st') ∧ r ∉ rt_tracked (sys_tracker st')"   (5)
```

## D13 bar

1. No premise assumes a conclusion. M113 removes premises: the completions
   no longer change the tracker, and the routing update lost its
   retired-id premise. The restated theorems take reachability, the ack,
   the copy's place in the write's group and in the master's in-sync set,
   and (for the store theorems) that the copy is live and not the acting
   primary. None of them mentions what a copy processed or stored.
2. Reachability does the work.
   - `system_replication_ok` is proved over all 75 step rules
     (`system_step_preserves_replication_ok`). A removed copy is retired
     because the completion step that sets `Copy_removed` also retires it,
     and nothing un-retires it.
   - "The master never lists a retired copy in-sync again" is
     `retired_copy_never_started` (M111, `system_started_copies_ok` over all
     75 rules). It was re-checked with the new rules unchanged: its proof
     never used the tracker change at the completion.
   - M112's `acked_copies_ok` was re-checked unchanged: the copies it
     follows are started or tracked initializing, never retired.
3. Wording. O3 asks for Java's order: "Java's tracker keeps the id until
   the removing cluster state arrives (`ReplicationTracker.updateFromMaster`,
   `ReplicationTracker.java:1172-1180`)". The plan's criteria:
   - the completions leave `sys_tracker` unchanged and the routing update
     has no retired-id premise (the rules above);
   - the restated theorems hold on reachable states and the session is
     green (Build in `M113-report.md`);
   - a reachable state with an acked write whose removed copy is still in
     the tracker's in-sync set and out of the master's, and a later
     reachable state where the routing update has dropped it
     (`a3_replication_witnesses` (3) and (5)).

Witnesses (premises jointly satisfiable).
- `a3_replication_witnesses` (3): the run of `a4_recovery_witness` (3) with
  copies `p` and `r`. `p` indexes a write whose only target is `r`, `r`
  answers with a failure, the master fails `r` (its in-sync set becomes
  `{p}`), the completion retires `r` and the write is acked. The tracker's
  in-sync set is still `{p, r}`.
- `a3_replication_witnesses` (5): from that state, `p` applies the master's
  routing at the next version (in-sync `{p}`, nothing initializing); `r`
  leaves the tracker's in-sync and tracked sets.
- `a5_replica_durability_witness` (2): under REQUEST, an acked write, `r`
  replicated with the write synced in its translog, `r` live, in the
  master's in-sync set and not the acting primary: the premises of
  `acked_request_write_durable_in_replica_stores`.
- `a6_async_replica_loss_witness`: the same premises under ASYNC, where
  `r`'s crash loses the write; REQUEST is what the store theorem needs.
- `a3_replication_witnesses` (1), (2) and (4) are unchanged: before the
  ack, the replicated ack, and the step that creates the operation.

## Java checked (pin `63c8c5e8a0cc`)

- `ReplicationOperation.java:239-249`, `:331-338`. The primary asks for
  `markShardCopyAsStaleIfNeeded` or `failShardIfNeeded` and goes on when
  the listener answers; neither path touches the tracker.
- `ReplicationTracker.java:1158-1219`. `updateFromMaster` drops every
  checkpoint entry whose id the master lists neither in-sync nor
  initializing (`:1172-1180`), with no check for failed ids. In primary
  mode it asserts that the master's in-sync ids are in-sync locally
  (`:1165-1171`), which the model refuses. It recomputes the replication
  group (`:1210-1211`), the only place a removed copy leaves it.
- `ReplicationTracker.java:1227-1236`, `:1248-1256`, `:1328-1336`.
  `initiateTracking`, `markAllocationIdAsInSync` and `updateLocalCheckpoint`
  accept an id while its entry exists ("can happen if replica was removed
  from cluster but recovery process is unaware of it yet"). The model's
  recovery and notify steps refuse a retired id instead (O27).

## Limits

- The recovery start, tracking start, mark in-sync and notify steps still
  refuse a retired id (O27, B14 and B17). The runs this drops end in a
  failed recovery and only hold the global checkpoint back; they change no
  acked write.
- The routing update is the master's current routing (O12, B13). The
  replication group reads the master's assigned set, so a removed copy
  that is still tracked stays a target until the primary applies the
  routing, as in Java. Once the master unassigns it, the model's group
  drops it at once, where Java's waits for the routing update (B12, B13).
- The completion has no term check (B13).

## Decision

M113 is accepted. A completed fail-shard or mark-stale retires the copy and
leaves the primary's tracker; the primary drops the copy when it applies
the master's routing, which refuses no retired id, as Java's
`updateFromMaster` does. The theorems that read "in-sync" read the
master's set, which never lists a retired copy again. The witnesses reach
the window between the ack and the routing update, and its end. O3 is
resolved (D65); the other D19 refusals are O27. Next: A10.
