# M108-R report — A9 part 1 against Java; A9 stays open

## Key statements

```isabelle
definition engine_covers_write ::
  "write_receipt set ⇒ replica_engine_state ⇒ write_receipt ⇒ bool"
  where
  "engine_covers_write ws res w ⟷
     (∃w' ∈ ws. wr_id w' = wr_id w ∧ (w' = w ∨ wr_seq_no w < wr_seq_no w')
        ∧ wr_seq_no w' ≤ lcp_max_seq_no (res_lcp res)
        ∧ primary_realtime_get (engine_of_replica res) (wr_id w) = write_get_result w'
        ∧ lucene_docs (res_lucene res) (wr_id w) = write_search_result w')"

definition takeover_kept_writes :: "allocation_id ⇒ system_state ⇒ write_receipt set" where
  "takeover_kept_writes aid st =
     {w ∈ sys_history st. engine_covers_write (sys_history st) (sys_replicas st aid) w}"

definition takeover_listeners :: "lucene_store ⇒ refresh_listeners_state" where
  "takeover_listeners lu =
     refresh_listeners_initial⦇rls_allowed := True, rls_searcher := restart_searcher lu⦈"

(* system_hand_over_primary aid st now sets *)
       sys_listeners := takeover_listeners (res_lucene (sys_replicas st aid)),
       sys_kept_writes := takeover_kept_writes aid st

definition system_kept_search_ok :: "system_state ⇒ bool" where
  "system_kept_search_ok st ⟷
     search_receipts_ok (rls_searcher (sys_listeners st))
       (sys_kept_writes st ∪ sys_accepted_writes st)
       ({w ∈ sys_kept_writes st. searcher_refreshed (rls_searcher (sys_listeners st))}
        ∪ sys_refreshed_writes st)"

theorem takeover_reads_promoted_engine:
  assumes "st' = system_hand_over_primary aid st"
  shows "rls_searcher (sys_listeners st') = restart_searcher (res_lucene (sys_replicas st aid))"
    and "rls_allowed (sys_listeners st')" and "rls_listeners (sys_listeners st') = []"
    and "system_search_get st' d = None"

theorem takeover_keeps_covered_writes:
  assumes r: "system_reachable st" and step: "system_step st st'"
    and st': "st' = system_hand_over_primary aid st"
    and h: "w ∈ sys_history st"
    and cov: "engine_covers_write (sys_history st) (sys_replicas st aid) w"
  shows "w ∈ sys_kept_writes st'"
    and "∃w' ∈ sys_kept_writes st'. wr_id w' = wr_id w
           ∧ (w' = w ∨ wr_seq_no w < wr_seq_no w')
           ∧ system_realtime_get st' (wr_id w) = write_get_result w'"

theorem kept_write_search_visible:
  assumes "system_reachable st" and "w ∈ sys_kept_writes st"
    and "searcher_refreshed (rls_searcher (sys_listeners st))"
  shows "system_search_get st (wr_id w) = write_search_result w
         ∨ receipt_superseded (sys_kept_writes st ∪ sys_accepted_writes st) w"

(* a4_failover_witness, part 1, gains the final conjunct *)
           ∧ system_realtime_get st d = Realtime_from_internal c
           ∧ w ∈ sys_kept_writes st
```

## D13 bar

1. No premise assumes a conclusion, with one caveat stated plainly.
   `takeover_keeps_covered_writes`'s first conclusion is close to a
   definition: the takeover's kept writes are the covered history writes,
   so `h` and `cov` give it by unfolding. Its second conclusion goes
   through the reachable invariant `system_kept_writes_ok` at `st'`. The
   theorem says nothing about acked writes. Proving `cov` for acked writes
   is A9's open item (a), for M109 and M110.
   `takeover_reads_promoted_engine` is a fact about the step itself, which
   is the fix for item (b).
2. Reachability does the work for the kept-write claims.
   `kept_write_realtime_visible` and `kept_write_search_visible` rest on
   `system_kept_writes_ok` and `system_kept_search_ok`, proved by induction
   over every step. The takeover cases are new, and the primary write,
   refresh, post-recovery and restart cases are re-proved under the
   refreshed-searcher condition. With the old condition (reads allowed) the
   takeover case would be false: reads are allowed after a takeover but the
   new searcher shows nothing.
3. Wording (FIDELITY_GAPS A9):
   - Item (b), "`sys_listeners` (searcher, `rls_allowed`) stays at
     handover, so the new primary inherits the old primary's searcher": the
     handover now replaces the listeners with the promoted copy's own
     (`takeover_reads_promoted_engine`). Fixed.
   - Item (a), "acked writes survive failover needs that history to span
     engines": kept writes now span a takeover, but which acked writes the
     promoted engine covers is not proved. Open.
   - Items (c) and (d) are B2's and B9's/B13's, unchanged.

Witnesses. `a4_failover_witness` part 1 is a reachable run in which p acks
w, r has applied w, the master fails p and promotes r, and after r's takeover
and activation w is a kept write of the new primary and a realtime get
returns its content. Its proof constructs
`engine_covers_write (sys_history s12) eng w` at the takeover, so
`takeover_keeps_covered_writes`'s premises hold together.
`a6_restart_witness` part 2 still shows a kept write search-visible after
the post-recovery refresh, now through `searcher_refreshed`.

## Java checked (pin `63c8c5e8a0cc`)

- `IndexShard.java:704-705`: when a primary's term rises, the new routing
  is not initializing ("a started primary shard should never update its
  term"), so only a started copy is promoted.
- `IndexShard.java:727-770`: `bumpPrimaryTerm`'s callback activates
  primary mode (`:741`), takes the copy's own engine (`:751`
  `getEngine()`), replays local history from the translog (`:752-759`,
  which only matters after a rollback; B9), rolls the translog generation
  and fills gaps (`:766`), then resyncs.
- `InternalEngine.java:329`, `:856-864`: the engine creates its reader
  managers when it opens, so the promoted shard searches its own Lucene.
- `IndexShard.java:4998-5020`: `addRefreshListener` registers normally on a
  started shard, which matches reads allowed with an empty listener list.

## Limits

- The promoted searcher shows nothing until the new primary's next external
  refresh, where Java's shows the copy's last refresh as a replica. Replica
  refreshes are not modelled (B18), so the model claims less visibility,
  never more.
- Replica-side WAIT_UNTIL listeners that are pending at the promotion are
  not modelled (B18).
- Kept writes are defined by what the engine shows, so the set also holds
  older history writes that the engine shows a later write for. Every claim
  is "the write or a later write of its id", so this is harmless.
- Item (a) is open. M109 carries the primary's max sequence number of
  updates and deletes in replication requests (B3's replica half) and proves
  that copies needing no rollback cover the acked writes. M110 adds the
  divergence ghost and proves that a takeover by such a copy keeps every
  ack, with T1 and T2 across the failover and a witness.

## Decision

M108 is accepted as A9 part 1: item (b) fixed, kept writes carried across a
takeover. A9 stays OPEN. Next: M109.
