# M102-R report

Key statements (`Shard_Failure.thy`, then `System.thy`, then `Safety.thy`):

```isabelle
definition initialize_existing_primary aid st =
  st⦇srv_assigned := insert aid (srv_assigned st), srv_failed := srv_failed st - {aid},
     srv_primary := Some aid, srv_primary_term := Suc (srv_primary_term st)⦈

| sys_master_initialize_existing_primary:
    "srv_primary (sys_routing st) = None ⟹ srv_serving (sys_routing st) = {} ⟹
     aid ∈ rt_in_sync (srv_tracker (sys_routing st)) ⟹
     system_step st (st⦇sys_routing := initialize_existing_primary aid (sys_routing st)⦈)"
| sys_restart_from_store:
    "srv_primary (sys_routing st) = Some aid ⟹ aid ∈ system_initializing_copies st ⟹
     rt_in_sync (srv_tracker (sys_routing st)) ≠ {} ⟹ sys_primary_aid st = None ⟹
     aid ∈ sys_crashed_copies st ⟹ distinct locs ⟹
     set locs = store_replay_locations (sys_stores st aid) ⟹
     system_step st (system_restart_from_store aid locs st)"
| sys_master_start_primary:                                  (* M102: pending-term guard *)
    "srv_primary (sys_routing st) = Some aid ⟹ aid ∈ system_initializing_copies st ⟹
     sys_primary_aid st = Some aid ⟹ pts_pending (sys_terms st) = srv_primary_term (sys_routing st) ⟹
     rls_allowed (sys_listeners st) ⟹ system_step st (st⦇sys_routing := start_replica aid (sys_routing st)⦈)"

definition store_replay_locations db =
  {loc. ∃tlop. tl_ops (db_translog db) loc = Some tlop ∧ db_local_checkpoint db < translog_op_seq_no tlop}

definition store_engine db locs =
  ⦇res_version_map = lvm_initial, res_lcp = store_lcp db,     (* max seqno, local checkpoint of the commit *)
   res_msu = replay_max_seq_no db locs, res_global_checkpoint = no_ops_performed,
   res_lucene = db_lucene db, res_translog = translog_reopen (db_translog db)⦈

definition replay_outcome e op =
  (if has_been_processed_before (res_lcp e) (ro_seq_no op) then Replica_skip_processed
   else if ro_kind op = Replica_index ∧ msu_allows_append_only (res_msu e) (res_lcp e) then Replica_apply
   else if replay_compare (res_version_map e) (res_lucene e) op = Op_stale_or_equal then Replica_stale
   else Replica_apply)
(* replay_translog_op: index and delete go through replay_replica_op with origin
   Origin_local_translog_recovery; a no-op is marked processed and persisted. *)

definition restart_engine db locs =
  fold (λloc e. case tl_ops (db_translog db) loc of None ⇒ e | Some tlop ⇒ replay_translog_op tlop e)
    locs (store_engine db locs)

definition system_restart_from_store aid locs st =
  st⦇sys_primary := (restarted_primary (sys_stores st aid) locs)⦇pes_lcp := fill_seq_no_gaps_lcp …⦈,
     sys_primary_aid := Some aid, sys_tracker := replication_tracker_initial no_ops_performed,
     sys_terms := primary_terms_initial (srv_primary_term (sys_routing st)),
     sys_permits := operation_permits_initial, sys_promotion := None, sys_relocation := None,
     sys_held_doc_ids := {}, sys_realtime := realtime_get_initial,
     sys_listeners := refresh_listeners_initial, sys_msu := msu_initial,
     sys_stores := (sys_stores st)(aid := primary_commit (restarted_primary (sys_stores st aid) locs)),
     sys_after_write := None, sys_replica_after_writes := (λ_. Map.empty),
     sys_replications := Map.empty, sys_accepted_writes := {}, sys_acked_writes := {},
     sys_refreshed_writes := {},
     sys_restored_versions := primary_current_version (restarted_primary (sys_stores st aid) locs),
     sys_crashed_copies := sys_crashed_copies st - {aid}⦈

definition closed_primary_stores st =
  (case sys_primary_aid st of None ⇒ sys_stores st
   | Some q ⇒ (sys_stores st)(q := store_after_crash (sys_stores st q) (pes_translog (sys_primary st))))
definition closed_primary_copies st = sys_crashed_copies st ∪ set_option (sys_primary_aid st)
(* system_hand_over_primary also sets sys_stores := closed_primary_stores st and
   sys_crashed_copies := closed_primary_copies st *)

definition system_idle_ok st ⟷
  (sys_primary_aid st = None ⟶
     ¬ rt_primary_mode (sys_tracker st) ∧ sys_promotion st = None ∧ sys_relocation st = None
     ∧ sys_replications st = Map.empty ∧ sys_accepted_writes st = {} ∧ sys_acked_writes st = {})
lemma system_reachable_idle_ok: "system_reachable st ⟹ system_idle_ok st"

lemma existing_store_primary_enabled:                                          (* Safety *)
  assumes "srv_primary (sys_routing st) = None" and "srv_serving (sys_routing st) = {}"
    and "aid ∈ rt_in_sync (srv_tracker (sys_routing st))"
  shows "∃st'. system_step st st' ∧ srv_primary (sys_routing st') = Some aid
           ∧ aid ∈ system_initializing_copies st'
           ∧ srv_primary_term (sys_routing st') = Suc (srv_primary_term (sys_routing st))
           ∧ rt_in_sync (srv_tracker (sys_routing st')) = rt_in_sync (srv_tracker (sys_routing st))"

lemma restart_from_store_enabled:
  assumes "srv_primary (sys_routing st) = Some aid" and "aid ∈ system_initializing_copies st"
    and "rt_in_sync (srv_tracker (sys_routing st)) ≠ {}" and "sys_primary_aid st = None"
    and "aid ∈ sys_crashed_copies st" and "finite (store_replay_locations (sys_stores st aid))"
  shows "∃st'. system_step st st' ∧ sys_primary_aid st' = Some aid ∧ aid ∉ sys_crashed_copies st'"

theorem restart_replays_store:
  assumes "system_reachable st" and "system_step st st'"
    and "aid ∈ sys_crashed_copies st" and "aid ∉ sys_crashed_copies st'"
  shows "srv_primary (sys_routing st) = Some aid ∧ aid ∈ system_initializing_copies st
         ∧ sys_primary_aid st = None
         ∧ sys_primary_aid st' = Some aid ∧ sys_routing st' = sys_routing st
         ∧ sys_terms st' = primary_terms_initial (srv_primary_term (sys_routing st))
         ∧ tl_ops (pes_translog (sys_primary st')) = tl_ops (db_translog (sys_stores st aid))
         ∧ tl_generation (pes_translog (sys_primary st'))
             = Suc (tl_generation (db_translog (sys_stores st aid)))
         ∧ (∀loc tlop. tl_ops (db_translog (sys_stores st aid)) loc = Some tlop ⟶
              lcp_has_processed (pes_lcp (sys_primary st')) (translog_op_seq_no tlop))
         ∧ (∀d. (∀loc tlop. tl_ops (db_translog (sys_stores st aid)) loc = Some tlop
                   ∧ db_local_checkpoint (sys_stores st aid) < translog_op_seq_no tlop
                   ⟶ translog_op_doc tlop ≠ Some d)
              ⟶ lucene_docs (pes_lucene (sys_primary st')) d = lucene_docs (db_lucene (sys_stores st aid)) d
                ∧ lucene_meta (pes_lucene (sys_primary st')) d = lucene_meta (db_lucene (sys_stores st aid)) d)
         ∧ lucene_docs (db_lucene (sys_stores st' aid)) = lucene_docs (pes_lucene (sys_primary st'))"

theorem crashed_copy_inert:
  assumes "system_reachable st" and "system_step st st'" and "aid ∈ sys_crashed_copies st"
  shows "aid ∈ sys_crashed_copies st' ∧ sys_primary_aid st' ≠ Some aid
         ∧ sys_replicas st' aid = sys_replicas st aid
         ∧ system_durable_store st' aid = system_durable_store st aid
       ∨ srv_primary (sys_routing st) = Some aid ∧ aid ∈ system_initializing_copies st
         ∧ sys_primary_aid st = None
         ∧ (∃locs. distinct locs ∧ set locs = store_replay_locations (sys_stores st aid)
              ∧ st' = system_restart_from_store aid locs st)"

theorem crash_keeps_durable_stores:            (* statement unchanged; new case: the close *)
  assumes "system_step st st'"
    and "aid ∉ sys_crashed_copies st" and "aid ∈ sys_crashed_copies st'"
  shows "sys_crashed_copies st' = insert aid (sys_crashed_copies st)
         ∧ system_durable_store st' = system_durable_store st"

theorem crash_resets_primary_node:             (* M102 adds the second disjunct *)
  assumes "system_step st st'" and "sys_primary_aid st = Some aid"
    and "aid ∉ sys_crashed_copies st" and "aid ∈ sys_crashed_copies st'"
  shows "sys_primary_aid st' = None ∧ sys_primary st' = primary_engine_initial ∧ … (as M101)
       ∨ (∃a. a ≠ aid ∧ srv_primary (sys_routing st) = Some a ∧ a ∈ srv_serving (sys_routing st)
              ∧ a ∉ sys_crashed_copies st ∧ st' = system_hand_over_primary a st)"

lemma a6_restart_witness:
  shows "∃st0 st1 st2 st3 w w2.
           system_reachable st0 ∧ w ∈ sys_acked_writes st0 ∧ sys_primary_aid st0 = Some p
           ∧ system_step st0 st1 ∧ p ∈ sys_crashed_copies st1 ∧ sys_primary_aid st1 = None
           ∧ system_step⇧*⇧* st1 st2 ∧ sys_primary_aid st2 = Some p ∧ p ∉ sys_crashed_copies st2
           ∧ system_realtime_get st2 (wr_id w) = write_get_result w
           ∧ system_step⇧*⇧* st2 st3 ∧ w2 ∈ sys_accepted_writes st3 ∧ wr_term w < wr_term w2"
```

The witness starts from `a6_synced_ack_state`: from `index_created_witness`,
p takes the uid lock and a permit, indexes d at term t + 1, marks the write
applied (empty group), acks it and syncs its translog. Then:

1. p's node crashes (`sys_crash_primary`); p's store is `empty_store` with
   the synced operation at `Translog_location 1 0 1`.
2. The master fails p; as the last active copy it stays in-sync, and the
   term rises to t + 2.
3. The master allocates p from its store at t + 3
   (`sys_master_initialize_existing_primary`).
4. p restarts (`sys_restart_from_store p [loc1]`). The replay's outcome is
   `Replica_apply` (nothing processed, max-seqno-of-updates 0 above the
   checkpoint, so the non-primary plan compares and finds no document), so
   the version map and Lucene hold d. The realtime get of d returns the
   acked write.
5. Post-recovery, the master starts p (pending term t + 3 = routing term),
   p activates, takes the uid lock and a permit, and accepts a new write of
   d at term t + 3 > t + 1.

Grep facts (`System.thy`):

- `sys_crashed_copies` grows in `sys_crash_primary`, `sys_crash_replica` and
  `system_hand_over_primary` (`closed_primary_copies`), and shrinks only in
  `system_restart_from_store`.
- `sys_stores` is written by store recovery (the empty store), recovery's
  tracking start, the flush, the two crash steps, the hand-over
  (`closed_primary_stores`) and the restart (the post-replay commit).
- `sys_primary_aid` becomes `Some aid` only in the hand-over, store
  recovery, the restart and the relocation handoff
  (`system_step_new_acting_primary`).

Bar for M102 (D13):

1. No premise assumes the conclusion.
   - `existing_store_primary_enabled` assumes the master step's guards (no
     routing primary, no active copy, `aid` in-sync). The step and its
     effect are concluded.
   - `restart_from_store_enabled` assumes the restart's guards and that the
     store's replay set is finite (O21). Finiteness is a property of the
     store, not of the step; the step and its effect are concluded.
   - `restart_replays_store` assumes reachability, a step, and only that
     the copy was crashed before and is live after. That the step is a
     restart, its guards (routing's initializing primary, no acting
     primary), and every effect listed are concluded.
   - `crashed_copy_inert` assumes reachability, a step and a crashed copy.
   - The witness assumes nothing.
2. Reachability does the work.
   - `restart_replays_store` goes through `crashed_copy_inert`, which uses
     `system_crashed_ok` (an induction over every step, M101, re-proved with
     cases for the hand-over and the restart). It rules out that the crashed
     copy is the flushing or crashing primary, the relocation source at the
     handoff, or the primary that a hand-over closes.
   - `system_idle_ok` is a new induction over every step. Its cases: the
     primary crash, the tracker steps (initiate tracking, mark in-sync,
     notify, update from master, which keep primary mode), the replica
     permit path, and the takeover steps. `takeover_keeps_writes` uses it
     for the restart.
   - All earlier invariants are re-proved over the two new steps and the
     changed hand-over and start, among them `system_used_ok` /
     `system_peer_recovery_ok` (`initialize_existing_primary_ids`),
     `system_terms_ok` (the restart's terms are the routing's), the routing
     invariants (`started_primary_ok`, `relocation_target_ok`) and
     `system_serving_in_sync_ok`.
3. Criterion (`M102.md`): every part holds.
   - The master allocates an in-sync copy from its store under the same id
     at a higher term (`existing_store_primary_enabled`, the step).
   - A crashed copy so allocated restarts from its store while no copy acts
     as primary (`restart_from_store_enabled`; `crashed_copy_inert` shows
     no other way back): the engine opens on the commit (`store_engine`),
     the translog reopens on the synced operations (the translog conjuncts),
     each operation above the local checkpoint is replayed with origin
     LOCAL_TRANSLOG_RECOVERY (`store_replay_locations`, `replay_translog_op`),
     the engine flushes (the commit conjunct) and the gaps are filled.
   - After the restart the copy is live and acts as primary at the routing
     term; every operation in its store is processed; a document no
     replayed operation names is the commit's (`restart_replays_store`).
   - A promotion closes the copy it replaces: its store keeps its commit
     and synced translog (`crash_keeps_durable_stores`, close case), and it
     comes back only by a restart (`crashed_copy_inert`).
   - The witness shows the full run: crash, existing-store allocation,
     restart with the acked write back, start, and a new write at a higher
     term.

   A6 as a whole is not met. The primary's crash still clears the write
   history and acks (O19), so T1–T3 still hold only since the last crash,
   and "acked survives crash" is not stated. That is M103.

Java checked at the pin:

- `PrimaryShardAllocator`: responsible for an unassigned primary with an
  EXISTING_STORE (or SNAPSHOT) source (`:60-66`); asserts a non-empty
  in-sync set and builds candidates from nodes reporting in-sync ids
  (`:103-123`); allocates with the chosen node's id (`:162`, `:396`).
- `RoutingNodes.initializeShard(…, existingAllocationId, …)`
  (`RoutingNodes.java:467-478`) → `ShardRouting.initialize`
  (`ShardRouting.java:526-533`): `AllocationId.newInitializing(existingAllocationId)`.
- `IndexMetadataUpdater.shardInitialized` (`:53-56`): `increasePrimaryTerm`
  for every initialized primary.
- `StoreRecovery.internalRecoverFromStore` (`:436-472`): with an existing
  index it keeps the files, then `openEngineAndRecoverFromTranslog`,
  `fillSeqNoGaps(getPendingPrimaryTerm())`, `finalizeRecovery`,
  `postRecovery`.
- `IndexShard.openEngineAndRecoverFromTranslog` (`:2532-2553`):
  `loadGlobalCheckpointToReplicationTracker` reads the global checkpoint
  from the translog checkpoint (`:2515-2527`, O20); `runTranslogRecovery`
  with LOCAL_TRANSLOG_RECOVERY (`:2481-2512`).
- `InternalEngine`: the tracker from the commit's MAX_SEQ_NO and
  LOCAL_CHECKPOINT (`:381-391`); max-seqno-of-updates = max of the
  tracker's and the translog's max seqno (`:347`);
  `recoverFromTranslogInternal` (`:673-712`) replays from the processed
  checkpoint + 1 and flushes; `fillSeqNoGaps` (`:607-633`) no-ops at the
  given term up to the max seqno, then syncs.
- `Translog` (`:215-223`): recovers the readers from the checkpoint and
  creates a writer at generation + 1.
- `ShardStartedTaskExecutor` (`:113-133`): a primary's started entry whose
  term differs from the index's current term is ignored.
- Close of a removed shard: `IndicesClusterStateService.java:928-943`
  removes it without deleting data; `IndexService.closeShard` flushes only
  when the whole service closes (`:706`); `InternalEngine.closeNoLock`
  closes the translog (`:3598`), whose `close` syncs (`Translog.java:411-427`),
  and rolls back the writer.

No Java bug found.

Limits (recorded in FIDELITY_GAPS A6, D53 and the open decisions named):

- The primary's crash still clears the write history and acks (O19, M103).
- The restart's global checkpoint is `NO_OPS_PERFORMED` (O20).
- The restart is shown enabled only for a finite replay set (O21).
- The master does not fetch shard state: it may allocate an in-sync id
  whose copy is live. That copy must crash (or be closed) before it can
  restart, as Java's node closes the old shard before it creates the new
  one.
- One acting primary at a time (A9): the restart needs no acting primary.
- The replay order is free, which includes Java's newest-generation-first
  order; the gap no-ops have no translog entries (B8).
- The flush after the replay does not trim the translog.

Decision: M102's criterion holds. A6 stays OPEN (D52, D53); part 3 is M103.
