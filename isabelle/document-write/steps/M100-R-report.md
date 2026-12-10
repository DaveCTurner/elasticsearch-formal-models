# M100-R report

Key statements (`Replica_Apply.thy`, then `System.thy`, then `Safety.thy`):

```isabelle
definition replica_add_to_translog op st =
  (if origin_is_from_translog (ro_origin op) then st
   else st⦇res_translog := snd (translog_append (translog_op_of_replica_op op) 1 (res_translog st))⦈)

definition apply_replica_op op st =          (* Lucene → translog → map → processed → persisted *)
  (let …; st1 = replica_add_to_translog op (st⦇res_lucene := lucene'⦈); m' = …
   in replica_mark_persisted_from_translog op
        (mark_replica_seq_processed (ro_seq_no op) (st1⦇res_version_map := m'⦈)))

definition replica_apply_step op st =
  (case plan_as_non_primary (res_msu st) (res_lcp st) (res_version_map st) op of
     Replica_skip_processed ⇒ (Replica_skip_processed,
        replica_mark_persisted_from_translog op (replica_add_to_translog op st))
   | Replica_stale ⇒ (Replica_stale, replica_mark_persisted_from_translog op
        (mark_replica_seq_processed (ro_seq_no op) (replica_add_to_translog op st)))
   | Replica_apply ⇒ (Replica_apply, apply_replica_op op st))

definition replica_sync_translog loc st =
  st⦇res_translog := translog_sync_up_to loc (res_translog st),
     res_lcp := lcp_mark_persisted (lcp_processed_checkpoint (res_lcp st)) (res_lcp st)⦈

definition replica_write_after_write w needs_refresh durability e =       (* System *)
  after_write_finish_core
    (after_write_initial durability (replica_translog_location (replica_op_of_receipt w) e)
       needs_refresh (res_translog (snd (replica_apply_step (replica_op_of_receipt w) e))))

| sys_replica_write:
    "op_active (sys_permits st) > 0 ⟹ sys_replications st w = Some rop ⟹
     aid ∈ rop_targets rop ⟹ sys_replica_after_writes st aid w = None ⟹
     system_step st (st⦇sys_replicas := (sys_replicas st)(aid :=
           snd (replica_apply_step (replica_op_of_receipt w) (sys_replicas st aid))),
         sys_replica_after_writes := (sys_replica_after_writes st)(aid :=
           (sys_replica_after_writes st aid)(w ↦
             replica_write_after_write w needs_refresh (sys_durability st) (sys_replicas st aid)))⦈)"
| sys_replica_after_write_sync:
    "op_active (sys_permits st) > 0 ⟹ sys_replica_after_writes st aid w = Some awa ⟹
     awa_sync_pending awa ⟹ awa_location awa = Some loc ⟹
     system_step st (st⦇sys_replicas := (sys_replicas st)(aid :=
           replica_sync_translog loc (sys_replicas st aid)),
         sys_replica_after_writes := (…)(aid := (…)(w ↦ sync_after_write awa))⦈)"
| sys_replica_after_write_sync_fail / _refresh / _refresh_fail:   (* awa ↦ sync_after_write_fail awa,
                                                                      after_write_finish_refresh awa,
                                                                      after_write_fail_refresh awa *)
| sys_replica_respond_success:
    "op_active (sys_permits st) > 0 ⟹ sys_replications st w = Some rop ⟹
     sys_replica_after_writes st aid w = Some awa ⟹ after_write_may_respond awa ⟹
     record_replica_response aid Replica_success rop = Some rop' ⟹
     system_step st (st⦇sys_replications := (sys_replications st)(w ↦ rop')⦈)"
(* sys_replica_apply, sys_replica_apply_success: removed *)

definition replica_write_logged e w awa ⟷
  (∃loc. awa_location awa = Some loc
     ∧ tl_ops (res_translog e) loc = Some (translog_op_of_replica_op (replica_op_of_receipt w))
     ∧ tl_offset loc < tl_next_offset (res_translog e)
     ∧ (awa_durability awa = Durability_request ∧ ¬ awa_sync_pending awa ∧ ¬ awa_sync_failed awa
        ⟶ translog_synced_covers (res_translog e) loc))

definition system_replica_after_writes_ok st ⟷
  (∀aid w awa. sys_replica_after_writes st aid w = Some awa ⟶
     w ∈ dom (sys_replications st) ∧ copy_has_processed st aid w
     ∧ replica_write_logged (sys_replicas st aid) w awa)
  ∧ (∀w rop aid. sys_replications st w = Some rop ⟶ rop_copies rop aid = Some Copy_replicated ⟶
       (∃awa. sys_replica_after_writes st aid w = Some awa ∧ after_write_may_respond awa))

lemma system_step_preserves_replica_after_writes:
  assumes "system_replica_after_writes_ok st" and "system_write_receipts_ok st"
    and "system_primary_processed_ok st" and "system_step st st'"
  shows "system_replica_after_writes_ok st'"

lemma system_reachable_replica_after_writes_ok:
  "system_reachable st ⟹ system_replica_after_writes_ok st"

definition replica_holds_durably e op ⟷
  (∃loc. tl_ops (res_translog e) loc = Some (translog_op_of_replica_op op)
     ∧ translog_synced_covers (res_translog e) loc)

theorem acked_write_durable_on_replicas:
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
  shows "∃rop. sys_replications st w = Some rop ∧ replication_may_ack rop
           ∧ (∀aid ∈ rop_targets rop.
                (∃awa. sys_replica_after_writes st aid w = Some awa
                   ∧ after_write_may_respond awa
                   ∧ (awa_durability awa = Durability_request ⟶
                        replica_holds_durably (sys_replicas st aid) (replica_op_of_receipt w)))
                ∨ (aid ∈ sys_retired_allocations st ∧ aid ∉ rt_in_sync (sys_tracker st)))"

lemma a5_replica_durability_witness:                                       (* Safety *)
  assumes pr: "p ≠ r"
  shows "∃st w awa. system_reachable st ∧ sys_durability st = Durability_request
           ∧ sys_replica_after_writes st r w = Some awa ∧ awa_sync_pending awa
           ∧ ¬ after_write_may_respond awa ∧ ¬ system_ack_ok st w"
    and "∃st w rop. system_reachable st ∧ sys_durability st = Durability_request
           ∧ w ∈ sys_acked_writes st
           ∧ sys_replications st w = Some rop ∧ rop_targets rop = {r}
           ∧ rop_copies rop r = Some Copy_replicated
           ∧ replica_holds_durably (sys_replicas st r) (replica_op_of_receipt w)"
```

The witness starts from `a4_recovery_witness` (3) (p primary at term 1, r
recovered and started), sets REQUEST, takes the doc lock and a permit, runs
the primary write and marks it applied (group {r}), then r's write: its
action has location `loc9`, sync pending, so it may not respond and the
write cannot be acked (part 1). r syncs (`replica_sync_translog loc9`),
answers, the primary's after-write starts, finishes its core and syncs, and
the write is acked; r's translog holds the write's operation at `loc9`,
synced (`translog_sync_up_to_covers`) (part 2).

Grep facts: `Replica_success` is recorded only by `sys_replica_respond_success`
(`System.thy:1756`). In the step rules `replica_apply_step` runs only in
`sys_replica_write` (`:1723`). `sys_replicas` is written by the replica permit
effects (`:993`, GCP and MSU only; `system_apply_replica_permit_keeps_replica_translog`),
the relocation handoff (`:1281`), recovery's tracking start (`:1362`), the
replica write (`:1722`) and the replica sync (`:1734`).
`sys_replica_after_writes` is set by the five replica after-write steps
(`:1724-1754`) and cleared, with `sys_replications`, at hand-over (`:1159`),
store recovery (`:1205`) and crash (`:1618`).

Bar for M100 (D13):

1. No premise assumes the conclusion. `acked_write_durable_on_replicas`
   assumes reachability and that w is acked; the after-write action, its
   finish and the translog content are concluded. The step lemma assumes
   the invariant, two earlier reachable invariants and a step. The witness
   assumes only distinct ids. The new step guards are Java's: the permit for
   the replica write, sync and response (`TransportReplicationAction.java:788-799`,
   `IndexShard.syncAfterWrite:4657`), one action per write on a copy, and a
   finished action without failure before success (`maybeFinish:442-457`).
2. Reachability does the work. `system_replica_after_writes_ok` is an
   induction over every system step (`system_step_preserves_replica_after_writes`
   has explicit cases for the replica write and its four after-write steps,
   the response, the replica permit path, recovery's tracking start, the
   handoff, hand-over, store recovery and crash, and the primary write),
   using `system_write_receipts_ok` and `system_primary_processed_ok`
   (both reachable). `system_replication_ok` is now proved with it: a
   success response keeps "replicated ⇒ processed" because the copy's
   finished action says the copy processed the write.
3. Criterion (A5 and `M100.md`): each replica engine has a translog that the
   copy's apply writes on every Java path, in Java's order; a copy's success
   follows its own after-write for that write, which under REQUEST syncs
   the operation's location; no other step records success; no step applies
   an operation no primary sent. On reachable states alone every copy the
   acked write targeted finished its action, with the write's own operation
   at a synced location of its translog when the action was REQUEST, or it
   was removed from in-sync and stays out of it. A REQUEST action whose sync
   is pending blocks the copy and the ack (witness part 1). The durability
   is the one the copy read at its write, as Java's action reads it at
   construction (`TransportWriteAction.java:433`), so a write the copy took
   under ASYNC is not claimed durable there even if the setting changed
   later.

Java checked at the pin: `InternalEngine.java:1326-1452` (index: Lucene
`:1398-1399`, translog add for SUCCESS not from the translog `:1410-1428`,
version map `:1429-1446`, processed `:1447`, persisted without a location
`:1448-1452`), `:2453-2522` (delete: map `:2500-2511`, translog `:2513-2516`,
processed `:2517`, persisted `:2518-2522`); `TransportWriteAction.java:349-365`
(`runPostReplicaActions`), `:416-439` (constructor: `needsRefreshAction`,
`sync = REQUEST && location != null`), `:442-457` (`maybeFinish`),
`:459-508` (`run`: core, refresh, sync); `IndexShard.java:4656-4660`
(`syncAfterWrite` asserts a permit), `:3452-3453` (`getLocalCheckpoint` is
the persisted checkpoint); `PostWriteRefresh.java:78-90`
(`refreshReplicaShard`); `TransportReplicationAction.java:788-799` (the
replica response is built after the post-replica actions, with the
persisted checkpoint, and the permit is released just before it is sent).
No Java bug found.

Limits (recorded in FIDELITY_GAPS A5 and the gaps named):

- The primary's after-write action is still the global `sys_after_write`
  with a free location (A7).
- Durable means synced in the copy's translog; no step restarts a copy
  from it (A6).
- A replica's refresh only clears its flag; there is no replica searcher,
  and `needs_refresh` is free (A8, B18).
- The recovery target's translog lacks the operations copied from the
  primary, which Java replays into it (B11).
- The sync marks persisted at the processed checkpoint (B19); the tracker
  takes processed checkpoints where a Java replica reports its persisted one
  (B14).
- At a relocation handoff the source's replica entry keeps the translog of
  its time as a replica, not its primary engine's (D26, O6).
- The model's initial durability is ASYNC where Java's default is REQUEST;
  `sys_set_durability` reaches either at any time.

Decision: M100's criterion holds, and so does A5's fill. A5 is CLOSED (D51,
unattended; O18 for a second look); its limits stay open in A6, A7, A8, B11,
B14, B18, B19 and O6.
