# M106-R report — A7 against Java, and the A7 closure

## Key statements

System (the ack and the primary's action steps):

```isabelle
definition system_ack_ok st w ⟷
  (case sys_replications st w of None ⇒ False | Some rop ⇒ replication_may_ack rop) ∧
  (case sys_primary_after_writes st w of
     None ⇒ sys_durability st ≠ Durability_request
   | Some awa ⇒ after_write_may_respond awa)

| sys_after_write_start:
    "op_active (sys_permits st) > 0 ⟹ w ∈ sys_accepted_writes st ⟹
     w ∈ dom (sys_replications st) ⟹ w ∉ sys_acked_writes st ⟹
     sys_primary_after_writes st w = None ⟹
     tl_ops (pes_translog (sys_primary st)) loc = Some (receipt_translog_op w) ⟹
     system_step st (st⦇sys_primary_after_writes := (sys_primary_after_writes st)(w ↦
           after_write_initial (sys_durability st) (Some loc) needs_refresh
             (pes_translog (sys_primary st)))⦈)"
| sys_after_write_sync:
    "op_active (sys_permits st) > 0 ⟹ sys_primary_after_writes st w = Some awa ⟹
     awa_sync_pending awa ⟹ awa_location awa = Some loc ⟹
     system_step st (st⦇sys_primary_after_writes := (…)(w ↦ sync_after_write awa),
        sys_primary := (sys_primary st)⦇
          pes_translog := translog_sync_up_to loc (pes_translog (sys_primary st)),
          pes_lcp := lcp_mark_persisted (lcp_processed_checkpoint …) …⦈⦈)"
| sys_after_write_sync_fail:
    "sys_primary_after_writes st w = Some awa ⟹ awa_sync_pending awa ⟹
     system_step st (st⦇sys_primary_after_writes := (…)(w ↦ sync_after_write_fail awa)⦈)"
| sys_after_write_refresh_fail:
    "sys_primary_after_writes st w = Some awa ⟹ awa_refresh_pending awa ⟹
     system_step st (st⦇sys_primary_after_writes := (…)(w ↦ after_write_fail_refresh awa)⦈)"
(* also _finish_core and _finish_refresh; the hand-over, store recovery,
   restart and crash set sys_primary_after_writes := Map.empty *)
```

Restart_Durability (invariants):

```isabelle
definition translog_bounded tr ⟷
  finite (dom (tl_ops tr)) ∧ (∀l ∈ dom (tl_ops tr). translog_before_next tr l)
  ∧ (∀s. tl_synced tr = Some s ⟶ translog_before_next tr s)

definition system_translogs_bounded st ⟷
  translog_bounded (pes_translog (sys_primary st))
  ∧ (∀aid. translog_bounded (res_translog (sys_replicas st aid)))
  ∧ (∀aid. translog_bounded (db_translog (sys_stores st aid)))
lemma system_reachable_translogs_bounded: "system_reachable st ⟹ system_translogs_bounded st"

definition primary_write_logged pes w awa ⟷
  (∃loc. awa_location awa = Some loc
     ∧ tl_ops (pes_translog pes) loc = Some (receipt_translog_op w)
     ∧ (awa_durability awa = Durability_request ∧ ¬ awa_sync_pending awa
          ∧ ¬ awa_sync_failed awa
        ⟶ translog_synced_covers (pes_translog pes) loc))

definition system_primary_after_writes_ok st ⟷
  (∀w awa. sys_primary_after_writes st w = Some awa ⟶
     w ∈ sys_accepted_writes st
     ∧ primary_write_logged (sys_primary st) w awa
     ∧ (w ∈ sys_acked_writes st ⟶ after_write_may_respond awa))
lemma system_reachable_primary_after_writes_ok:
  "system_reachable st ⟹ system_primary_after_writes_ok st"

lemma reachable_acked_request_primary_synced:
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
    and "sys_primary_after_writes st w = Some awa"
    and "awa_durability awa = Durability_request"
  shows "∃loc. awa_location awa = Some loc
           ∧ tl_ops (pes_translog (sys_primary st)) loc = Some (receipt_translog_op w)
           ∧ translog_synced_covers (pes_translog (sys_primary st)) loc"
```

Safety:

```isabelle
theorem acked_request_write_durable_on_primary:
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
    and "sys_primary_after_writes st w = Some awa"
    and "awa_durability awa = Durability_request"
    and "sys_primary_aid st = Some p"
  shows "store_has_op (system_durable_store st p) (receipt_translog_op w)"

corollary acked_request_write_survives_primary_crash:
  assumes (the five above) and "system_step st st'" and "p ∈ sys_crashed_copies st'"
  shows "store_has_op (sys_stores st' p) (receipt_translog_op w)"

corollary acked_request_write_kept_by_primary_restart:
  assumes (the five above) and "p ∈ sys_own_stores st"
    and "system_step st st'" and "p ∈ sys_crashed_copies st'"
    and "(λa b. system_step a b ∧ p ∈ sys_crashed_copies b)⇧*⇧* st' st''"
    and "system_step st'' st'''" and "p ∉ sys_crashed_copies st'''"
  shows "w ∈ sys_kept_writes st'''"
    and "∃w' ∈ sys_kept_writes st'''. wr_id w' = wr_id w
           ∧ (w' = w ∨ wr_seq_no w < wr_seq_no w')
           ∧ system_realtime_get st''' (wr_id w) = write_get_result w'"

theorem failed_primary_after_write_not_acked:
  assumes "system_reachable st" and "sys_primary_after_writes st w = Some awa"
    and "awa_sync_failed awa ∨ awa_refresh_failed awa"
  shows "w ∉ sys_acked_writes st"

lemma failed_primary_after_write_stays_failed:
  assumes "system_step st st'" and "sys_primary_after_writes st w = Some awa"
    and "awa_sync_failed awa ∨ awa_refresh_failed awa"
  shows "(∃awa'. sys_primary_after_writes st' w = Some awa'
            ∧ (awa_sync_failed awa' ∨ awa_refresh_failed awa'))
         ∨ sys_primary_after_writes st' = Map.empty"

lemma a5_replica_durability_witness:   (* p ≠ r *)
  (2) "∃st w rop awa awa'. system_reachable st ∧ sys_durability st = Durability_request
         ∧ w ∈ sys_acked_writes st ∧ sys_replications st w = Some rop ∧ … (r replicated,
         holds w durably, in-sync, live, its action REQUEST)
         ∧ sys_primary_aid st = Some p
         ∧ sys_primary_after_writes st w = Some awa' ∧ awa_durability awa' = Durability_request"
  (3) "∃st w rop awa. system_reachable st ∧ sys_durability st = Durability_request
         ∧ sys_replications st w = Some rop ∧ replication_may_ack rop
         ∧ sys_primary_after_writes st w = Some awa
         ∧ awa_durability awa = Durability_request ∧ awa_sync_pending awa
         ∧ ¬ system_ack_ok st w"
```

## D13 bar

1. No premise assumes a conclusion. The durability theorems assume
   reachability, an ack, the write's primary action with durability
   REQUEST and the acting primary; the corollaries add a crash step, a run
   that keeps the primary down, and a reviving step. None mentions a synced
   location or a store's contents. The failure theorems assume a failed
   action; the conclusion (not acked, stays failed) is not among them.
2. Reachability does the work. `system_primary_after_writes_ok` is proved by
   induction over every step, with explicit cases for the six after-write
   steps, the ack, the primary write (which needs
   `system_translogs_bounded` for a fresh location), the flush, the
   primary's translog sync, the promotion's activation and the replica
   permit; `system_translogs_bounded` is itself proved by induction. The
   restart corollary walks the down-run with `crashed_copy_inert` and
   `crashed_keeps_own_store`. Witness (2) puts every premise of
   `acked_request_write_durable_on_primary` on one reachable state; (3)
   shows the primary's REQUEST sync blocking an ack the replica allows.
3. Wording, item by item (FIDELITY_GAPS A7):
   - "`loc` chosen freely": the start needs the write's operation at `loc`.
   - "`sync_after_write` clears `sync_pending` even if `translog_sync_up_to`
     was a no-op": the location holds the operation, and the invariant
     records the covered location after the sync.
   - "No step resets `sys_after_write`": per-write actions, dropped with the
     engine's writes; the clear step is gone.
   - "Failure branches have no System step": two new steps; the write of a
     failed action is not acked, and the action stays failed.
   - "`sys_set_durability` can flip mid-write": durability fixed at start.
   - Fill "tie to the accepted write's seqno/location; reset per request;
     require `synced_covers loc` for ack under REQUEST":
     `receipt_translog_op w` carries the write's seqno and term;
     per-write map; `reachable_acked_request_primary_synced`.
   - A6 residual (D57): the three durability theorems.

## Java checked (pin `63c8c5e8a0cc`)

- `TransportWriteAction.java:304-322`: `runPostReplicationActions` builds
  one `AsyncAfterWriteAction` with the primary result's `location`.
- `:416-439`: the constructor; `needsRefreshAction = policy != NONE` at
  `:426`; `sync = durability == REQUEST && location != null` at `:433`.
- `:442-457`: `maybeFinish` fails with the sync failure, then the refresh
  failure, else succeeds. `:459-507`: `run` finishes the core part at
  once, starts the refresh, and calls `indexShard.syncAfterWrite(location)`
  (`:500-506`).
- `IndexShard.java:4656-4660`: `syncAfterWrite` asserts an active permit and
  calls `asyncEnsureTranslogSynced(location)`.
- `ReplicationOperation.java:194-203`: `performOnReplicas`, then
  `runPostReplicationActions`; `:205-214` success counts the primary;
  `:216-230` failure fails the operation, and the comment at `:220-222`
  notes the engine fails at the next append after an fsync failure.

## Limits

- `needs_refresh` and the refresh step's policy are free; the no-action ack
  under ASYNC presumes the policy NONE (A8, O23).
- A write holds no permit of its own: the start and the sync need some
  permit, and a write whose action has not started can pass the relocation
  drain (A10, O7).
- After an fsync failure the model fails only the response; the crash and
  shard-failure steps stand for Java's engine failure (B19 has the
  translog's tragic close).
- The location is any one holding the write's operation; uniqueness is not
  proved and not needed.
- No one witness run has a REQUEST ack, the primary's crash and its
  restart; the parts are witnessed separately (`a5_replica_durability_witness`
  (2), `a6_restart_witness`).

## Decision

A7 is CLOSED (D58, unattended mode). The fill is in place and the criterion
holds on reachable states; what is left belongs to A8, A10 and B19, as
recorded in O23, O7 and O24. Next: A8.
