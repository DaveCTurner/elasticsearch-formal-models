# M101-R report

Key statements (`Translog.thy`, `Crash_Durability.thy`, then `System.thy`, then `Safety.thy`):

```isabelle
definition translog_durable tr =
  tr⦇tl_ops := (λloc. if translog_synced_covers tr loc then tl_ops tr loc else None)⦈

definition translog_last_location tr loc ⟷
  (tl_ops tr = Map.empty ∨ tl_ops tr loc ≠ None) ∧ (∀l ∈ dom (tl_ops tr). l ≤⇩t⇩l loc)

lemma translog_durable_sync_last:
  "translog_last_location tr loc ⟹ tl_ops (translog_durable (translog_sync_up_to loc tr)) = tl_ops tr"

definition capture_baseline ve =                                   (* the commit *)
  ⦇db_lucene = (let flushed = lucene_flush (ve_lucene ve)
                in flushed⦇lucene_reader_generation := lucene_flushed_generation flushed⦈),
   db_translog = translog_durable (ve_translog ve),
   db_local_checkpoint = lcp_processed_checkpoint (ve_lcp ve),
   db_max_seq_no = lcp_max_seq_no (ve_lcp ve),
   db_max_unsafe_auto_id = auto_id_commit_userdata (ve_auto_id ve)⦈

definition store_after_crash db tr = db⦇db_translog := translog_durable tr⦈

| sys_primary_flush:
    "sys_primary_aid st = Some p ⟹ translog_last_location (pes_translog (sys_primary st)) loc ⟹
     system_step st (st⦇sys_primary := (sys_primary st)⦇
           pes_translog := translog_sync_up_to loc (pes_translog (sys_primary st)),
           pes_lcp := lcp_mark_persisted (lcp_processed_checkpoint …) …⦈,
         sys_stores := (sys_stores st)(p := primary_commit ((sys_primary st)⦇
           pes_translog := translog_sync_up_to loc (pes_translog (sys_primary st))⦈))⦈)"
| sys_primary_translog_sync:  (* sys_primary_aid st ≠ None, last location; same sys_primary update *)
| sys_replica_translog_sync:
    "aid ∉ sys_crashed_copies st ⟹ sys_primary_aid st ≠ Some aid ⟹
     translog_last_location (res_translog (sys_replicas st aid)) loc ⟹
     system_step st (st⦇sys_replicas := (sys_replicas st)(aid :=
           replica_sync_translog loc (sys_replicas st aid))⦈)"
| sys_crash_primary:
    "sys_primary_aid st = Some p ⟹
     system_step st (st⦇
       sys_stores := (sys_stores st)(p := store_after_crash (sys_stores st p) (pes_translog (sys_primary st))),
       sys_crashed_copies := insert p (sys_crashed_copies st),
       sys_primary := primary_engine_initial, sys_primary_aid := None,
       sys_tracker := replication_tracker_initial no_ops_performed,
       sys_permits := operation_permits_initial, sys_promotion := None, sys_relocation := None,
       sys_held_doc_ids := {}, sys_realtime := realtime_get_initial,
       sys_listeners := refresh_listeners_initial, sys_msu := msu_initial,
       sys_after_write := None, sys_replica_after_writes := (λ_. Map.empty),
       sys_replications := Map.empty, sys_accepted_writes := {}, sys_acked_writes := {},
       sys_refreshed_writes := {}, sys_restored_versions := Map.empty⦈)"
| sys_crash_replica:
    "r ∈ sys_used_allocations st ⟹ r ∉ sys_crashed_copies st ⟹ sys_primary_aid st ≠ Some r ⟹
     system_step st (st⦇
       sys_stores := (sys_stores st)(r := store_after_crash (sys_stores st r) (res_translog (sys_replicas st r))),
       sys_crashed_copies := insert r (sys_crashed_copies st)⦈)"

definition system_durable_store st aid =
  (if aid ∈ sys_crashed_copies st then sys_stores st aid
   else store_after_crash (sys_stores st aid) (copy_translog st aid))

definition system_crashed_ok st ⟷
  (∀p. sys_primary_aid st = Some p ⟶ p ∉ sys_crashed_copies st)
  ∧ sys_crashed_copies st ⊆ sys_used_allocations st

lemma system_reachable_crashed_ok: "system_reachable st ⟹ system_crashed_ok st"

lemma crash_enabled:                                                         (* Safety *)
  "sys_primary_aid st = Some p ⟹ ∃st'. system_step st st' ∧ p ∈ sys_crashed_copies st'"
  "r ∈ sys_used_allocations st ⟹ r ∉ sys_crashed_copies st ⟹ sys_primary_aid st ≠ Some r ⟹
     ∃st'. system_step st st' ∧ r ∈ sys_crashed_copies st'"

theorem crash_keeps_durable_stores:
  assumes "system_step st st'"
    and "aid ∉ sys_crashed_copies st" and "aid ∈ sys_crashed_copies st'"
  shows "sys_crashed_copies st' = insert aid (sys_crashed_copies st)
         ∧ system_durable_store st' = system_durable_store st"

theorem crash_resets_primary_node:
  assumes "system_step st st'" and "sys_primary_aid st = Some aid"
    and "aid ∉ sys_crashed_copies st" and "aid ∈ sys_crashed_copies st'"
  shows "sys_primary_aid st' = None ∧ sys_primary st' = primary_engine_initial
         ∧ sys_tracker st' = replication_tracker_initial no_ops_performed
         ∧ sys_permits st' = operation_permits_initial ∧ sys_held_doc_ids st' = {}
         ∧ sys_promotion st' = None ∧ sys_relocation st' = None
         ∧ sys_realtime st' = realtime_get_initial
         ∧ sys_listeners st' = refresh_listeners_initial ∧ sys_msu st' = msu_initial
         ∧ sys_after_write st' = None ∧ sys_replications st' = Map.empty
         ∧ sys_replica_after_writes st' = (λ_. Map.empty)"

theorem crashed_copy_inert:
  assumes "system_reachable st" and "system_step st st'" and "aid ∈ sys_crashed_copies st"
  shows "aid ∈ sys_crashed_copies st' ∧ sys_primary_aid st' ≠ Some aid
         ∧ sys_replicas st' aid = sys_replicas st aid
         ∧ system_durable_store st' aid = system_durable_store st aid"

lemma a6_crash_durability_witness:
  shows "∃st st' w. system_reachable st ∧ system_step st st'
           ∧ sys_durability st = Durability_async ∧ w ∈ sys_acked_writes st
           ∧ sys_primary_aid st = Some p ∧ p ∈ sys_crashed_copies st'
           ∧ ¬ store_has_op (system_durable_store st' p)
                 (translog_op_of_replica_op (replica_op_of_receipt w))
           ∧ lucene_docs (db_lucene (system_durable_store st' p)) (wr_id w) = None"
    and "∃st st' w. system_reachable st ∧ system_step st st'
           ∧ sys_durability st = Durability_async ∧ w ∈ sys_acked_writes st
           ∧ sys_primary_aid st = Some p ∧ p ∈ sys_crashed_copies st'
           ∧ store_has_op (system_durable_store st' p)
               (translog_op_of_replica_op (replica_op_of_receipt w))"
```

The witness starts from `index_created_witness` (p is the only copy, primary
mode, empty store, ASYNC). It takes the doc lock and a permit, indexes d,
marks the write applied (empty group) and acks it. The primary's translog
then holds the write's operation at `Translog_location 1 0 1`, unsynced.

- Part 1: a crash step from there (from `crash_enabled`) leaves p's store
  as `store_after_crash empty_store tr3`, by `crash_keeps_durable_stores`.
  Its translog is empty (`translog_durable_unsynced`) and its commit is
  `lucene_initial`.
- Part 2: a periodic sync (`sys_primary_translog_sync` at the last
  location) comes first. The crash after it keeps the operation
  (`translog_durable_sync_last`).

Grep facts (`System.thy`):

- `sys_crashed_copies` grows only in `sys_crash_primary` (`:1684`) and
  `sys_crash_replica` (`:1711`), and nothing removes from it.
- `sys_stores` is written by:
  - store recovery (`:1200`, the empty store);
  - recovery's tracking start (`:1410`, the target's store);
  - the flush (`:1656`, the primary's commit);
  - the two crash steps (`:1682`, `:1709`).
- A crashed copy is excluded (`∉ sys_crashed_copies`) from:
  - recovery start, tracking, mark, finalize and done (`:1385`, `:1402`,
    `:1420`, `:1434`, `:1442`);
  - promotion (`:1470`) and the relocation target at the handoff
    (`:1548`);
  - store recovery (`:1610`) and the replica sync (`:1672`);
  - the replica permit, write, after-write sync and refresh, and success
    response (`:1805`, `:1813`, `:1826`, `:1841`, `:1856`).
- The acting primary's own steps need no guard: `system_crashed_ok` says
  it is live.

Bar for M101 (D13):

1. No premise assumes the conclusion.
   - `crash_keeps_durable_stores` and `crash_resets_primary_node` assume
     a step that newly crashes the copy. The stores, the crashed set and
     the resets are concluded.
   - `crashed_copy_inert` assumes reachability, a step and that the copy
     had crashed. That it stays crashed, never becomes the acting primary,
     and keeps its engine entry and store is concluded.
   - `crash_enabled` assumes only that the copy is live: the acting
     primary, or an assigned copy other than it. These are the crash
     steps' own guards.
   - The witness assumes nothing.
   - The crash steps' guards are Java's: a node can crash only while it
     runs a copy. The liveness guards stand for Java's "a dead process
     takes no step". The failure steps stay free, since Java's primary
     sees a dead replica's requests fail.
2. Reachability does the work.
   - `system_crashed_ok` is an induction over every system step
     (`system_step_preserves_crashed_ok`). It has explicit cases for both
     crashes, promotion, store recovery, the relocation handoff, the
     replica permit path and the primary write. The primary crash uses
     `system_used_ok` (reachable, `system_reachable_peer_recovery`) to know
     that the crashed primary was an assigned id.
   - `crashed_copy_inert` uses it twice. Before the step it shows that the
     flushing or crashing primary, and the relocation source, are not the
     crashed copy. After the step it shows that the new acting primary is
     not crashed.
   - All earlier invariants are re-proved over the new steps.
3. Criterion (`M101.md`): every part holds.
   - A crash can hit the acting primary or any other live assigned copy
     in any state (`crash_enabled`).
   - It keeps every copy's durable store and changes no other copy's
     (`crash_keeps_durable_stores`).
   - It resets the crashed primary's in-memory state and ends it as
     acting primary (`crash_resets_primary_node`).
   - The crashed copy never acts again (`crashed_copy_inert`).
   - The store holds the last commit and only synced translog operations
     (`translog_durable_ops`). The witness shows both the loss and the
     keep.

   A6 as a whole is not met. The write history and acks are still
   cleared at the primary's crash (O19), no crashed copy restarts, and
   "acked survives crash" is not stated. These are M102 and M103.

Java checked at the pin:

- Flush: `InternalEngine.flushHoldingLock` (`:3114`) rolls the generation
  (`:3158`), which syncs first (`Translog.rollGeneration:2065-2066`). It
  then runs `commitIndexWriter` (`:3167`). The commit's user data is the
  processed checkpoint read before Lucene flushes (`:3988`, `:4003`), the
  max seqno (`:4004`) and the max unsafe auto-id timestamp (`:4005`).
- Translog sync and recovery:
  - `TranslogWriter.sync()` is `syncUpTo(Long.MAX_VALUE, …)`
    (`:397-398`). It forces the channel and only then writes the
    checkpoint (`:556-559`).
  - Recovery opens each generation against its checkpoint
    (`Translog.recoverFromFiles:250-270`), so only synced operations come
    back.
- Periodic sync: `IndexShard.sync()` (`:4673-4675`); under ASYNC
  `IndexService.maybeFSyncTranslogs` (`:1154-1159`) from
  `AsyncTranslogFSync` (`:1269`).
- A dead node's copies: `AllocationService.disassociateDeadNodes`
  (`:354`) fails them with NODE_LEFT (`:787`).

No Java bug found.

Limits (recorded in FIDELITY_GAPS A6, D52 and the gaps named):

- The primary's crash clears the write history and acks (O19, M103).
- No crashed copy restarts, and an in-sync copy cannot become primary
  again from its store (O16, M102).
- A crashed replica's engine entry and after-write records stay frozen.
  No step reads or changes them, but they are not a model of its disk;
  `system_durable_store` is.
- The primary's after-write sync location is still free (A7), so its own
  REQUEST durability is not shown.
- Recovery's tracking start writes the target's store as the primary
  engine's current commit. Java copies the safe commit and replays later
  operations into the target's translog (B11).
- Replica permits share `sys_permits` with the primary's (A9, A10), so a
  replica crash does not reset a replica-side permit state.

Decision: M101's criterion holds. A6 stays OPEN (D52); parts 2 and 3 are
M102 and M103.
