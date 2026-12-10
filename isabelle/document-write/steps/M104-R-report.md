# M104-R report

Key statements (`System.thy`, then `Restart_Durability.thy`, then
`Safety.thy`):

```isabelle
(* system_state *)  sys_own_stores :: "allocation_id set"     (* stores of the copy's own line *)
                    sys_kept_writes :: "write_receipt set"    (* history writes the restart kept *)
(* empty-store recovery: own := insert aid (own - set_option acting); hand-over: own - {promoted};
   relocation handoff: own - {source, target}; recovery tracking: own - {target};
   restart: kept := restart_kept_writes aid st; primary crash, hand-over, store recovery: kept := {} *)

definition store_has_op db op ⟷ (∃loc. tl_ops (db_translog db) loc = Some op)

definition restart_kept_writes aid st =
  (if aid ∈ sys_own_stores st
   then {w ∈ sys_history st. store_has_op (sys_stores st aid) (receipt_translog_op w)}
   else {})

(* the restart: sys_listeners := refresh_listeners_initial⦇rls_searcher :=
     restart_searcher (pes_lucene (restarted_primary (sys_stores st aid) locs))⦈ *)

definition store_consistent db ⟷
  translog_seqnos_unique (db_translog db) ∧ translog_bounded (db_translog db)
  ∧ translog_closed (db_translog db) ∧ db_local_checkpoint db ≤ db_max_seq_no db
  ∧ lucene_logged (db_lucene db) (db_translog db)
  ∧ lucene_settled (db_lucene db) (db_translog db) (db_local_checkpoint db)

lemma restart_kept_shown:
  assumes "store_consistent db" and "distinct locs" and "set locs = store_replay_locations db"
    and "translog_in_history H (db_translog db)" and "history_unique H"
    and "w ∈ H" and "store_has_op db (receipt_translog_op w)"
  shows "∃w' ∈ H. store_has_op db (receipt_translog_op w') ∧ wr_id w' = wr_id w
           ∧ (w' = w ∨ wr_seq_no w < wr_seq_no w')
           ∧ primary_realtime_get (restarted_primary db locs) (wr_id w) = write_get_result w'
           ∧ lucene_docs (pes_lucene (restarted_primary db locs)) (wr_id w) = write_search_result w'"

definition system_own_stores_ok st ⟷
  (∀aid ∈ sys_own_stores st.
     (aid ∈ sys_crashed_copies st ⟶ store_consistent (sys_stores st aid))
     ∧ (aid ∉ sys_crashed_copies st ⟶
          sys_primary_aid st = Some aid ∧ engine_store_ok (sys_primary st) (sys_stores st aid)))
lemma system_reachable_own_stores_ok: "system_reachable st ⟹ system_own_stores_ok st"

definition system_kept_writes_ok st ⟷
  (∀w ∈ sys_kept_writes st.
     wr_seq_no w ≤ lcp_max_seq_no (pes_lcp (sys_primary st))
     ∧ (∃w' ∈ sys_kept_writes st ∪ sys_accepted_writes st.
          wr_id w' = wr_id w ∧ (w' = w ∨ wr_seq_no w < wr_seq_no w')
          ∧ system_realtime_get st (wr_id w) = write_get_result w'))
lemma system_reachable_kept_writes_ok: "system_reachable st ⟹ system_kept_writes_ok st"

definition system_kept_search_ok st ⟷
  search_receipts_ok (rls_searcher (sys_listeners st))
    (sys_kept_writes st ∪ sys_accepted_writes st)
    ({w ∈ sys_kept_writes st. rls_allowed (sys_listeners st)} ∪ sys_refreshed_writes st)
lemma system_reachable_kept_search_ok: "system_reachable st ⟹ system_kept_search_ok st"

theorem restart_keeps_durable_acks:                                          (* Safety *)
  assumes "system_reachable st" and "system_step st st'"
    and "aid ∈ sys_crashed_copies st" and "aid ∉ sys_crashed_copies st'"
    and "aid ∈ sys_own_stores st"
    and "w ∈ sys_ack_history st"
    and "store_has_op (sys_stores st aid) (receipt_translog_op w)"
  shows "w ∈ sys_kept_writes st'"
    and "∃w' ∈ sys_kept_writes st'. wr_id w' = wr_id w
           ∧ (w' = w ∨ wr_seq_no w < wr_seq_no w')
           ∧ system_realtime_get st' (wr_id w) = write_get_result w'"

lemma store_commit_has_op:
  assumes "store_consistent db" and "translog_in_history H (db_translog db)"
    and "history_unique H" and "w ∈ H"
    and "lucene_meta (db_lucene db) (wr_id w) = Some m"
    and "ldm_seq_no m = wr_seq_no w" and "ldm_primary_term m = wr_term w"
  shows "store_has_op db (receipt_translog_op w)"

corollary restart_keeps_committed_acks:
  assumes "system_reachable st" and "aid ∈ sys_own_stores st"
    and "aid ∈ sys_crashed_copies st" and "w ∈ sys_ack_history st"
    and "lucene_meta (db_lucene (sys_stores st aid)) (wr_id w) = Some m"
    and "ldm_seq_no m = wr_seq_no w" and "ldm_primary_term m = wr_term w"
  shows "store_has_op (sys_stores st aid) (receipt_translog_op w)"

theorem kept_write_realtime_visible:
  assumes "system_reachable st" and "w ∈ sys_kept_writes st"
  shows "∃w' ∈ sys_kept_writes st ∪ sys_accepted_writes st. wr_id w' = wr_id w
           ∧ (w' = w ∨ wr_seq_no w < wr_seq_no w')
           ∧ system_realtime_get st (wr_id w) = write_get_result w'"

theorem kept_write_search_visible:
  assumes "system_reachable st" and "w ∈ sys_kept_writes st"
    and "rls_allowed (sys_listeners st)"
  shows "system_search_get st (wr_id w) = write_search_result w
         ∨ receipt_superseded (sys_kept_writes st ∪ sys_accepted_writes st) w"

theorem acked_request_write_durable_in_replica_stores:
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
    and "sys_replications st w = Some rop" and "aid ∈ rop_targets rop"
    and "aid ∈ rt_in_sync (sys_tracker st)"
    and "sys_primary_aid st ≠ Some aid" and "aid ∉ sys_crashed_copies st"
  shows "∃awa. sys_replica_after_writes st aid w = Some awa ∧ after_write_may_respond awa
           ∧ (awa_durability awa = Durability_request ⟶
                store_has_op (system_durable_store st aid) (receipt_translog_op w))"

corollary acked_request_write_survives_replica_crash:
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
    and "sys_replications st w = Some rop" and "aid ∈ rop_targets rop"
    and "aid ∈ rt_in_sync (sys_tracker st)"
    and "sys_primary_aid st ≠ Some aid" and "aid ∉ sys_crashed_copies st"
    and "sys_replica_after_writes st aid w = Some awa"
    and "awa_durability awa = Durability_request"
    and "system_step st st'" and "aid ∈ sys_crashed_copies st'"
  shows "store_has_op (sys_stores st' aid) (receipt_translog_op w)"

lemma a6_restart_witness:                                (* part 2, new in M104 *)
  shows "... (part 1 as in M102) ..."
    and "∃st st' st'' w.
           system_reachable st ∧ system_step st st' ∧ p ∈ sys_crashed_copies st
           ∧ p ∉ sys_crashed_copies st' ∧ sys_primary_aid st' = Some p
           ∧ p ∈ sys_own_stores st ∧ w ∈ sys_ack_history st
           ∧ store_has_op (sys_stores st p) (receipt_translog_op w)
           ∧ sys_acked_writes st' = {} ∧ w ∈ sys_kept_writes st'
           ∧ system_realtime_get st' (wr_id w) = write_get_result w
           ∧ system_step st' st'' ∧ rls_allowed (sys_listeners st'')
           ∧ w ∈ sys_kept_writes st''
           ∧ system_search_get st'' (wr_id w) = write_search_result w"

lemma a5_replica_durability_witness:                     (* part 2, extended in M104 *)
  assumes "p ≠ r"
  shows "..."
    and "∃st w rop awa. system_reachable st ∧ sys_durability st = Durability_request
           ∧ w ∈ sys_acked_writes st
           ∧ sys_replications st w = Some rop ∧ rop_targets rop = {r}
           ∧ rop_copies rop r = Some Copy_replicated
           ∧ replica_holds_durably (sys_replicas st r) (replica_op_of_receipt w)
           ∧ r ∈ rt_in_sync (sys_tracker st) ∧ sys_primary_aid st ≠ Some r
           ∧ r ∉ sys_crashed_copies st
           ∧ sys_replica_after_writes st r w = Some awa
           ∧ awa_durability awa = Durability_request"

lemma a6_async_replica_loss_witness:
  assumes "p ≠ r"
  shows "∃st st' w rop awa. system_reachable st ∧ sys_durability st = Durability_async
           ∧ w ∈ sys_acked_writes st
           ∧ sys_replications st w = Some rop ∧ rop_targets rop = {r}
           ∧ rop_copies rop r = Some Copy_replicated
           ∧ r ∈ rt_in_sync (sys_tracker st) ∧ sys_primary_aid st ≠ Some r
           ∧ r ∉ sys_crashed_copies st
           ∧ sys_replica_after_writes st r w = Some awa
           ∧ awa_durability awa = Durability_async
           ∧ system_step st st' ∧ r ∈ sys_crashed_copies st'
           ∧ ¬ store_has_op (sys_stores st' r) (receipt_translog_op w)"
```

The restart witness (part 2) runs as M102's: one copy p acks a write w of d
at seqno 0 and syncs its translog; p's node crashes; the master fails p and
allocates it from its store; p restarts from a store whose translog holds
w's operation at its only location. p was the only own-line copy since its
empty-store recovery. The restart's kept writes are exactly the history
writes with an operation in that store, all at seqno 0, so no later write
supersedes w, and the post-recovery refresh makes the search return w.

The ASYNC witness starts from two copies p and r (M96's recovery witness)
under the initial ASYNC durability. p indexes d, r applies the write and
its after-write action has nothing pending, so r answers at once; the write
is acked with no after-write action on the primary, as `system_ack_ok`
allows when the durability is not REQUEST. r's node then crashes. r's
translog was never synced, so r's store has no operation.

Bar for M104 (D13):

1. No premise assumes the conclusion.
   - `restart_keeps_durable_acks` assumes a step that brings a crashed
     copy of its own line back, an ack in the ack record and the ack's
     operation in the copy's store. That the step is a restart, that the
     write is kept and what a realtime get returns are concluded.
   - `restart_keeps_committed_acks` assumes the commit shows the write's
     seqno and term for its document; the operation in the translog is
     concluded. `store_commit_has_op` assumes the store's consistency and
     provenance as explicit hypotheses; the corollary derives them from
     reachability.
   - `kept_write_realtime_visible` and `kept_write_search_visible` assume
     reachability and a kept write (and, for search, that reads are
     allowed).
   - `acked_request_write_durable_in_replica_stores` assumes an acked write,
     a targeted copy that is in-sync, live and not the acting primary. The
     finished after-write action and, under REQUEST, the operation in the
     durable store are concluded. The crash corollary adds the crash step
     and concludes the operation is in the crashed copy's store.
   - The witnesses assume only `p ≠ r` where two copies are needed.
2. Reachability does the work.
   - `system_own_stores_ok` is an induction over every step. The primary
     write, syncs, flushes and gap fills keep `engine_store_ok`; the crash
     turns it into the store's consistency (`engine_store_ok_crash`); the
     restart's replay gives a consistent engine and commit
     (`restart_engine_store_ok`); the hand-over, relocation handoff and
     recovery tracking leave the own line.
   - `system_kept_writes_ok` is an induction over every step that uses
     `system_own_stores_ok`, `system_provenance_ok` (every store operation
     is a history write's) and `system_history_terms_ok` (no seqno and term
     name two history writes). The restart case is `restart_kept_shown`; a
     primary write of a fresh seqno either leaves an id's realtime get
     alone or makes the new accepted write the later one.
   - `system_kept_search_ok` is an induction over every step that also uses
     `system_write_receipts_ok` and `system_kept_writes_ok`: the restart's
     searcher opens on the restarted Lucene, which shows the kept writes;
     the post-recovery and later refreshes expose them.
   - `restart_keeps_durable_acks` also uses `crashed_copy_inert` (M102) and
     `system_history_sets_ok` (M103); the replica theorem uses M100's
     `acked_write_durable_on_replicas` and M101's
     `crash_keeps_durable_stores`.
3. Criterion (FIDELITY_GAPS A6 and the M104 plan): met for stores of the
   copy's own line.
   - "T1/T2 must be re-proved across crashes for the acks Java keeps." Java
     keeps an acked write over a restart when its operation is durable in
     the store the restart reads: in the synced translog, or in the commit,
     which here never holds a write its translog lacks
     (`restart_keeps_committed_acks`). For such a store of the copy's own
     line, `restart_keeps_durable_acks` keeps every such ack and gives T2 on
     the restarted primary at once; `kept_write_realtime_visible` and
     `kept_write_search_visible` give T2, and T1 once reads are allowed, on
     every later reachable state until the engine ends. The witness shows
     all premises together and the search after the post-recovery refresh.
     An acked write whose operation never reached the store is not kept,
     as in Java (M101's and M103's loss witnesses).
   - "REQUEST vs ASYNC difference never shows": on replicas, REQUEST puts
     the acked write's operation on disk at every in-sync live replica it
     targeted and a crash keeps it; under ASYNC a replica's crash loses it
     (`a6_async_replica_loss_witness`). On the primary, M101's
     `a6_crash_durability_witness` shows ASYNC loss and the kept operation
     after a sync.
   - "No 'acked survives crash' theorem": `restart_keeps_durable_acks` and
     `acked_request_write_survives_replica_crash`.

   Not met for every store: a restart from a promoted copy's, a relocation
   target's or a recovery target's store keeps nothing, so T1 and T2 claim
   nothing across it. There the model, not Java, is wrong (B9, B10, B11):
   with no rollback a replica's translog can hold two operations with one
   seqno, and a recovery target's commit does not match its translog.

Java checked at the pin:

- `IndexShard.openEngineAndRecoverFromTranslog` (`IndexShard.java:2532-2550`):
  the engine opens and replays the translog with origin
  LOCAL_TRANSLOG_RECOVERY; `InternalEngine.recoverFromTranslogInternal`
  (`InternalEngine.java:673-686`) replays from the processed checkpoint + 1
  and flushes (`:706`).
- `InternalEngine` constructor (`:329`) and `createReaderManager`
  (`:856-864`): the reader managers open on the engine's index writer, so
  the searcher starts on the replayed Lucene.
- `IndexShard.postRecovery` (`:2182-2199`): the post-recovery refresh.
- `TransportWriteAction.WriteReplicaResult.runPostReplicaActions`
  (`TransportWriteAction.java:349-353`) and `AsyncAfterWriteAction`
  (`:433`, `:502`): a replica syncs up to its location before it answers
  only under REQUEST; `IndexShard.syncAfterWrite` (`IndexShard.java:4656`).
- `InternalEngine.planIndexingAsNonPrimary` (`:2183-2191`) with
  `InternalEngine.index` (`:1410-1413`): a replica appends an operation it
  skips as processed to its translog, relying on the rollback at a term
  change (`IndexShard.java:4580-4612`, B9) for it to be the processed one.

No Java bug found.

Limits (recorded in FIDELITY_GAPS A6, B9, B10, B11, D56 and the open
decisions named):

- T1 and T2 across restarts of stores outside the copy's own line (O19;
  B9, B10, B11).
- The kept writes are read from the translog alone, which is complete only
  while no translog generation is trimmed (B10).
- `restart_keeps_committed_acks` has no witness of its own: its premise
  needs a flush before the crash, and no witness runs one; the translog
  case it reduces to has one.
- The primary's own REQUEST durability needs A7's location; acks across a
  failover need A9, B9 and B13. O20 (B19), O21 (A6 closure) and B8 are as
  after M102.

Decision: M104's criterion holds for stores of the copy's own line. A6 now
needs its closure review (D13): every part of its criterion is proved there,
and the rest waits on B9, B10 and B11.
