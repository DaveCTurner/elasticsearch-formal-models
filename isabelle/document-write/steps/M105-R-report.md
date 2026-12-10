# M105-R report

## M105's statements

`Restart_Durability.thy`, then `Safety.thy`:

```isabelle
definition translog_finite tr ⟷ finite (dom (tl_ops tr))

definition system_translogs_finite st ⟷
  translog_finite (pes_translog (sys_primary st))
  ∧ (∀aid. translog_finite (res_translog (sys_replicas st aid)))
  ∧ (∀aid. translog_finite (db_translog (sys_stores st aid)))

lemma system_step_preserves_translogs_finite:
  assumes "system_translogs_finite st" and "system_step st st'"
  shows "system_translogs_finite st'"
lemma system_reachable_translogs_finite:
  "system_reachable st ⟹ system_translogs_finite st"

lemma reachable_store_replay_finite:
  assumes "system_reachable st"
  shows "finite (store_replay_locations (sys_stores st aid))"

theorem reachable_restart_enabled:                                         (* Safety *)
  assumes "system_reachable st"
    and "srv_primary (sys_routing st) = Some aid" and "aid ∈ system_initializing_copies st"
    and "rt_in_sync (srv_tracker (sys_routing st)) ≠ {}" and "sys_primary_aid st = None"
    and "aid ∈ sys_crashed_copies st"
  shows "∃st'. system_step st st' ∧ sys_primary_aid st' = Some aid
           ∧ aid ∉ sys_crashed_copies st'"

lemma allocate_and_restart_crashed_copy:
  assumes "system_reachable st"
    and "srv_primary (sys_routing st) = None" and "srv_serving (sys_routing st) = {}"
    and "aid ∈ rt_in_sync (srv_tracker (sys_routing st))"
    and "sys_primary_aid st = None" and "aid ∈ sys_crashed_copies st"
  obtains st' st'' where "system_step st st'" and "system_reachable st'"
    and "system_step st' st''" and "sys_primary_aid st'' = Some aid"
    and "aid ∈ sys_crashed_copies st'" and "aid ∉ sys_crashed_copies st''"
    and "sys_stores st' = sys_stores st" and "sys_own_stores st' = sys_own_stores st"
    and "sys_ack_history st' = sys_ack_history st"

theorem crashed_in_sync_copy_restarts:
  assumes (the six premises of allocate_and_restart_crashed_copy)
  shows "∃st' st''. system_step st st' ∧ system_step st' st''
           ∧ sys_primary_aid st'' = Some aid ∧ aid ∉ sys_crashed_copies st''"

theorem crashed_copy_restart_keeps_acks:
  assumes (the six premises of allocate_and_restart_crashed_copy)
    and "aid ∈ sys_own_stores st"
  shows "∃st' st''. system_step st st' ∧ system_step st' st''
           ∧ sys_primary_aid st'' = Some aid ∧ aid ∉ sys_crashed_copies st''
           ∧ (∀w ∈ sys_ack_history st.
                 store_has_op (sys_stores st aid) (receipt_translog_op w) ⟶
                 w ∈ sys_kept_writes st''
                 ∧ (∃w' ∈ sys_kept_writes st''. wr_id w' = wr_id w
                      ∧ (w' = w ∨ wr_seq_no w < wr_seq_no w')
                      ∧ system_realtime_get st'' (wr_id w) = write_get_result w'))"
```

The first step of `allocate_and_restart_crashed_copy` is the master's
existing-store allocation (`sys_master_initialize_existing_primary`), which
changes only the routing: the copy becomes the initializing routing primary
at the next term and the in-sync set is kept. The second is the restart,
enabled by `reachable_restart_enabled` on the reachable intermediate state.

## A6's other statements (M101–M104, `Safety.thy`)

```isabelle
lemma crash_enabled:
  "sys_primary_aid st = Some p ⟹ ∃st'. system_step st st' ∧ p ∈ sys_crashed_copies st'"
  "r ∈ sys_used_allocations st ⟹ r ∉ sys_crashed_copies st ⟹ sys_primary_aid st ≠ Some r ⟹
     ∃st'. system_step st st' ∧ r ∈ sys_crashed_copies st'"

theorem crash_keeps_durable_stores:
  assumes "system_step st st'"
    and "aid ∉ sys_crashed_copies st" and "aid ∈ sys_crashed_copies st'"
  shows "sys_crashed_copies st' = insert aid (sys_crashed_copies st)
         ∧ system_durable_store st' = system_durable_store st"

theorem crashed_copy_inert:
  assumes "system_reachable st" and "system_step st st'" and "aid ∈ sys_crashed_copies st"
  shows "aid ∈ sys_crashed_copies st' ∧ sys_primary_aid st' ≠ Some aid
         ∧ sys_replicas st' aid = sys_replicas st aid
         ∧ system_durable_store st' aid = system_durable_store st aid
       ∨ srv_primary (sys_routing st) = Some aid ∧ aid ∈ system_initializing_copies st
         ∧ sys_primary_aid st = None
         ∧ (∃locs. distinct locs ∧ set locs = store_replay_locations (sys_stores st aid)
              ∧ st' = system_restart_from_store aid locs st)"

theorem history_keeps_writes:
  assumes "system_step⇧*⇧* st st'"
  shows "sys_history st ⊆ sys_history st' ∧ sys_ack_history st ⊆ sys_ack_history st'"

theorem history_seqno_term_unique:
  assumes "system_reachable st" and "w ∈ sys_history st" and "w' ∈ sys_history st"
    and "wr_seq_no w = wr_seq_no w'" and "wr_term w = wr_term w'"
  shows "w = w'"

corollary writes_after_crash_use_higher_term:
  assumes "system_reachable st" and "system_step st st1"
    and "sys_primary_aid st = Some p" "p ∉ sys_crashed_copies st" "p ∈ sys_crashed_copies st1"
    and "system_step⇧*⇧* st1 st2"
    and "w ∈ sys_history st" and "w2 ∈ sys_history st2" "w2 ∉ sys_history st1"
  shows "wr_term w < wr_term w2"

theorem seqno_occ_on_history:
  assumes "system_reachable st"
    and "pwr_if_seq_no req = Some if_seq_no" "pwr_if_primary_term req = Some if_primary_term"
      "pwr_version_type req = Version_internal" "pwr_version req = versions_match_any"
  shows "fst (primary_write_step req pt (sys_primary st)) = Primary_accept
         ⟷ (∃w ∈ sys_history st. wr_id w = pwr_id req ∧ wr_kind w = Primary_index
                ∧ wr_seq_no w = if_seq_no ∧ wr_term w = if_primary_term
                ∧ system_current_version st (pwr_id req) = Some (receipt_version w))"
```

`restart_keeps_durable_acks`, `restart_keeps_committed_acks`,
`kept_write_realtime_visible`, `kept_write_search_visible`,
`acked_request_write_durable_in_replica_stores`,
`acked_request_write_survives_replica_crash` and the witnesses
`a6_restart_witness` (part 2), `a5_replica_durability_witness` (part 2) and
`a6_async_replica_loss_witness` are as pasted in `M104-R-report.md`;
`a6_crash_durability_witness` and `a6_history_witness` as in the M101 and
M103 reports. `restart_replays_store` is as in `M102-R-report.md`.

## Bar for M105 and for A6's closure (D13)

1. No premise assumes the conclusion.
   - `system_translogs_finite`'s step lemma assumes the invariant and a
     step. `reachable_restart_enabled` assumes reachability and the
     restart's own guards; the finite replay set is concluded from
     reachability. `crashed_in_sync_copy_restarts` assumes the master's
     guards (no routing primary, no started copy), an in-sync crashed copy
     and no acting primary; both steps are concluded.
     `crashed_copy_restart_keeps_acks` adds that the copy is of its own
     line; the kept writes and the realtime get are concluded for every
     acked write whose operation the store holds.
   - Across A6, the crash theorems assume a crash step, the restart
     theorems a restart, the history theorems a run of steps or
     reachability, and the ack theorems an ack and where its operation is.
2. Reachability does the work. `system_translogs_finite` is an induction
   over every step; the step lemma has explicit cases for the fifteen
   steps that update the primary engine, a replica engine or a store, and
   closes the rest by simp, as `system_step_preserves_provenance_ok` does. A6's other
   invariants (`system_crashed_ok`, `system_idle_ok`,
   `system_history_sets_ok`, `system_history_terms_ok`,
   `system_provenance_ok`, `system_own_stores_ok`, `system_kept_writes_ok`,
   `system_kept_search_ok`) are each an induction over every step, and each
   part has a non-vacuity witness from index creation.
3. A6's criterion, item by item:
   - "Unsynced docs survive crash": `crash_keeps_durable_stores` and the
     store's definition (the last commit and the synced part of the
     translog); `a6_crash_durability_witness` (1) shows an ASYNC ack in
     neither after the crash.
   - "A crashed primary can regenerate seqnos from 0 over replicated
     history": `writes_after_crash_use_higher_term` and
     `history_seqno_term_unique`; T3 over the history is
     `seqno_occ_on_history`; `a6_history_witness` reissues seqno 0 at a
     higher term and rejects a CAS on the lost write.
   - "REQUEST vs ASYNC difference never shows": replicas,
     `acked_request_write_survives_replica_crash` against
     `a6_async_replica_loss_witness`; primary,
     `a6_crash_durability_witness` (1) against (2). The primary's own
     REQUEST guarantee needs the location (A7, which now carries the
     obligation).
   - "No 'acked survives crash' theorem": `restart_keeps_durable_acks`,
     `crashed_copy_restart_keeps_acks`,
     `acked_request_write_survives_replica_crash`.
   - Fill, "crash restores from commit + synced translog and marks the copy
     failed": `restart_replays_store` and `crashed_in_sync_copy_restarts`;
     `crashed_copy_inert` (a crashed copy takes no step but its restart).
   - Required semantics (David): `crash_enabled` (any time),
     `crash_resets_primary_node` (one node's memory),
     `crash_keeps_durable_stores` (durable state stays),
     `history_keeps_writes` (the ack record survives), M104's theorems (T1
     and T2 across restarts for the acks a store of the copy's own line
     keeps), `writes_after_crash_use_higher_term` (A2's crash case).

   Met for stores of the copy's own line. For a promoted copy's, a
   relocation target's or a recovery target's store the model keeps no
   write across the restart; there the model, not Java, is wrong (B9, B10,
   B11), and those gaps carry the re-proof.

## Java checked at the pin

- `TranslogWriter.add` (`TranslogWriter.java:241`): one record per
  operation; `addBatch` (`:248`) writes one record for a batch of
  operations (`ShardBatchIndexer`), which the model lacks along with batched
  bulk writes (B6). Either way a translog holds finitely many operations.
- `InternalEngine.recoverFromTranslogInternal` (`InternalEngine.java:673-686`)
  replays a snapshot of the operations from the processed checkpoint + 1
  (`newTranslogSnapshot`, `:714-716`).
- The existing-store allocation and the restart are M102's
  (`PrimaryShardAllocator.java:60-66, 103-123, 162`;
  `IndexShard.openEngineAndRecoverFromTranslog`, `IndexShard.java:2532-2550`).

No Java bug found.

## Limits

(Recorded in FIDELITY_GAPS A6 and the gaps named.)

- The primary's own REQUEST durability needs the after-write location
  tied to the write (A7).
- T1 and T2 across restarts of stores outside the copy's own line (B9, B10,
  B11; O19).
- Acks across a failover need A9, B9 and B13 (O4).
- The restart's global checkpoint is `NO_OPS_PERFORMED` (B19, O20); the gap
  no-ops write no translog entries (B8); the kept writes are read from the
  translog alone, which holds while nothing trims it (B10).
- `crashed_in_sync_copy_restarts` covers the case Java handles by
  allocating from a store: no routing primary and no started copy. With a
  started copy left, the master promotes it instead (A4's failover, A9).

## Decision

M105's criterion holds, and A6's fill and required semantics hold on
reachable states for stores of the copy's own line. A6 is CLOSED (D57,
unattended; O22 for a second look). Its limits stay open in A7, A9, B8, B9,
B10, B11 and B19. Next gap in document order: A7.
