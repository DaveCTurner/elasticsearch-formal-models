# M112-R report — A9 part 5 against Java; A9 closes

## Key statements

```isabelle
(* Acked_Copies: the copies followed and the invariant *)
definition covered_copies st =
  (srv_serving (sys_routing st)
   ∪ (routing_recovering (sys_routing st) ∩ rt_tracked (sys_tracker st)))
  - set_option (sys_primary_aid st)

definition acked_copies_ok st ⟷
  (∀w rop. sys_replications st w = Some rop ⟶
     (∀s ∈ covered_copies st. s ∈ rop_targets rop ∨ copy_has_processed st s w))
  ∧ (∀w ∈ sys_acked_writes st. ∀s ∈ covered_copies st. copy_has_processed st s w)

theorem system_reachable_acked_copies_ok:
  "system_reachable st ⟹ acked_copies_ok st"

(* Acked_Copies: theorems *)
theorem acked_write_on_started_copies:
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
    and "s ∈ srv_serving (sys_routing st)" and "sys_primary_aid st ≠ Some s"
  shows "copy_has_processed st s w"

theorem acked_write_on_tracked_copies:
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
    and "s ∈ system_initializing_copies st" and "srv_primary (sys_routing st) ≠ Some s"
    and "s ∈ rt_tracked (sys_tracker st)" and "sys_primary_aid st ≠ Some s"
  shows "copy_has_processed st s w"

theorem takeover_keeps_acked_writes:
  assumes reach: "system_reachable st" and serving: "r ∈ srv_serving (sys_routing st)"
    and other: "sys_primary_aid st ≠ Some r" and line: "r ∈ sys_line_copies st"
  shows "sys_acked_writes st ∪ sys_kept_writes st
           ⊆ sys_kept_writes (system_hand_over_primary r st)"

(* Safety: corollaries *)
theorem takeover_acked_writes_visible:
  assumes r: "system_reachable st" and step: "system_step st st'"
    and st': "st' = system_hand_over_primary aid st"
    and serving: "aid ∈ srv_serving (sys_routing st)" and other: "sys_primary_aid st ≠ Some aid"
    and line: "aid ∈ sys_line_copies st"
    and w: "w ∈ sys_acked_writes st ∪ sys_kept_writes st"
  shows "w ∈ sys_kept_writes st'"
    and "∃w' ∈ sys_kept_writes st'. wr_id w' = wr_id w
           ∧ (w' = w ∨ wr_seq_no w < wr_seq_no w')
           ∧ system_realtime_get st' (wr_id w) = write_get_result w'"

theorem relocation_keeps_acked_writes:
  assumes r: "system_reachable st" and step: "system_step st st'"
    and st': "st' = system_complete_relocation_handoff source target st"
    and w: "w ∈ sys_acked_writes st"
  shows "w ∈ sys_acked_writes st'"
    and "∃w' ∈ sys_accepted_writes st'. wr_id w' = wr_id w
           ∧ (w' = w ∨ wr_seq_no w < wr_seq_no w')
           ∧ system_realtime_get st' (wr_id w) = write_get_result w'"

(* Safety: T1 for kept writes (M104, M108), used after the takeover *)
theorem kept_write_search_visible:
  assumes "system_reachable st" and "w ∈ sys_kept_writes st"
    and "searcher_refreshed (rls_searcher (sys_listeners st))"
  shows "system_search_get st (wr_id w) = write_search_result w
         ∨ receipt_superseded (sys_kept_writes st ∪ sys_accepted_writes st) w"

(* Safety: witness, new parts *)
lemma a4_failover_witness:
  fixes t d c c2 orig p r  assumes pr: "p ≠ r" and t: "0 < t"
  shows ... and
    "∃st w. system_reachable st ∧ w ∈ sys_acked_writes st
       ∧ r ∈ srv_serving (sys_routing st) ∧ sys_primary_aid st ≠ Some r
       ∧ r ∈ sys_line_copies st ∧ system_step st (system_hand_over_primary r st)"   (4)
    and
    "∃s_ack w st. system_reachable s_ack ∧ w ∈ sys_acked_writes s_ack
       ∧ wr_id w = d ∧ wr_content w = c
       ∧ system_step⇧*⇧* s_ack st ∧ system_reachable st
       ∧ sys_primary_aid st = Some r ∧ p ∈ srv_failed (sys_routing st)
       ∧ w ∈ sys_kept_writes st ∧ searcher_refreshed (rls_searcher (sys_listeners st))
       ∧ system_search_get st d = Some c"                                           (5)
```

## D13 bar

1. No premise assumes a conclusion. The theorems take reachability, the
   copy's place in the master's routing and the tracker, and (for the
   takeover) membership of the line's ghost set. None of them mentions what
   a copy has processed or which writes are kept.
   - `sys_line_copies` is set at each line start to the copies that agree
     with the new engine (nothing processed above its max seqno, the same
     version for every document, the kept writes covered), and is joined
     only by a tracked recovery target and a handoff's source (D62). It
     says nothing about acked writes. The takeover theorem gets coverage
     from M110's invariant (`line_copy_covers_acked_writes` needs the copy
     to have processed the write) and the processing from M112's.
   - The corollaries' step premise is satisfiable: part (4) of the witness
     has it.
2. Reachability does the work. `acked_copies_ok` is proved by induction over
   all 75 step rules (`system_step_preserves_acked_copies_ok`).
   - The step that creates a write's operation targets the tracked assigned
     copies other than the acting primary. Every started copy is among them
     (`primary_tracks_started_copies`, `system_reachable_serving_assigned`,
     in primary mode since `replica_mode_writes_nothing` rules out the
     other), and so is every covered initializing copy (assigned by
     definition).
   - The ack step: the operation acks only when each target was replicated,
     and so processed the write, or was removed
     (`replication_may_ack_resolved`). A removed copy is retired, and a
     retired copy is never started or initializing
     (`retired_copy_never_started`), so no covered copy was removed.
   - Tracking start and the relocation handoff give the copy the primary's
     engine, which processed every accepted write
     (`system_primary_processed_ok`), and every replicated or acked write is
     accepted (`system_write_receipts_ok`).
   - The master's start of a replica starts a copy the tracker already
     tracks (M111, its recovery is finalized). The master's start of the
     primary and the relocation's completion start the acting primary,
     which is not covered. A fresh id is not tracked (`system_used_ok`).
   - Failures, unassignments and the primary's routing updates only shrink
     the set (`update_from_master_tracked_mono`). In replica mode nothing is
     replicated or acked. A line start resets the replications and acks.
   - The other steps keep the set and only add processed writes
     (`acked_copies_ok_shrink`), or change a copy's response but not the
     targets (`acked_copies_ok_rop_update`).
3. Wording. FIDELITY_GAPS A9's headline is "no lost acked writes across
   failover/recovery/relocation":
   - failover: `takeover_keeps_acked_writes` and
     `takeover_acked_writes_visible` (T2 on the new primary), with
     `kept_write_search_visible` (T1 once it has refreshed), for a takeover
     by a started copy of the line other than the acting primary, the scope
     D60 set;
   - relocation: `relocation_keeps_acked_writes` (acked writes stay acked
     across the handoff, T2 on the target);
   - recovery: `acked_write_on_tracked_copies` and
     `acked_write_on_started_copies` (a recovering copy, once tracked, and a
     started copy have processed every acked write).

   The fill ("per-allocation-id engine map; one tracker; roles/data move
   between them") is M93–M96. Items (a)–(d) stand as follows: (a) is fixed
   for copies of the line (M112); (b) was fixed in M108; (c) the translog
   in M100, the auto-id clock is B2; (d) is B9 and B13.

Witnesses (premises jointly satisfiable).
- `a4_failover_witness` (4), at the state before the takeover (`s12`): an
  acked write, `r` started, `p` the acting primary, `r` a copy of the line,
  and the takeover by `r` is a step. These are the premises of
  `takeover_keeps_acked_writes`, `takeover_acked_writes_visible` and
  `acked_write_on_started_copies`, with an acked write.
- `a4_failover_witness` (5): from the acked write's state, the takeover and
  `r`'s blocked section (`s14`), then a refresh (`s14r`). The write is kept,
  the searcher has refreshed, and a search of `d` returns `c`. This is T1
  after a failover, on a run.
- `a4_relocation_witness` (5) (M96) has an acked write and a tracked
  relocation target that is a replication target and not the routing's
  primary; its run passes through the handoff with the acked write, the
  premises of `relocation_keeps_acked_writes`.

## Java checked (pin `63c8c5e8a0cc`)

- `ReplicationOperation.java:252-278`. `performOnReplicas` sends the request
  to every replication target other than the primary's own allocation.
- `ReplicationGroup.java:47-73`. The targets are the assigned promotable
  copies whose id is tracked, and a tracked relocation target; an in-sync
  copy that is not tracked is asserted impossible.
- `RoutingNodes.java:721-756`. `unassignPrimaryAndPromoteActiveReplicaIfExists`
  promotes the active promotable replica with the highest version;
  `promoteReplicaToPrimary` (`:758-763`) asserts it is started.
- `IndexShard.java:744-756`. The promoted copy keeps its engine (`:751`).
  If an earlier promotion had reset it to the global checkpoint, it
  restores the reverted operations from its translog "to avoid losing
  acknowledged writes"; that is Java's rollback (B9), which the model does
  not have.
- `ReplicationTracker.java:1158-1219`. `updateFromMaster` is where the
  tracker drops an id the master no longer lists (`:1172-1180`); the model
  drops it at the fail-shard or mark-stale completion (O3, M113).

## Limits

- Takeovers by copies outside the line need Java's rollback and resync
  (B9, B10); `a9_line_copies_witness` shows such a takeover leaving out a
  write.
- The deposed primary stops at the takeover; Java's keeps running at the
  old term until it learns the new routing (B9, B13).
- The new primary's search shows nothing until its first external refresh,
  and replica searchers are not modelled (B18). Its auto-id clock starts
  initial (B2).
- The replica permit is still the shared `sys_permits` (A10). The
  replication group reads the master's routing (B12, B13, O12).
- T1–T3 and A3 hold per line; an acked write of an earlier line is a kept
  write of the new one. Restarts are A6's.
- The premises of `acked_write_on_tracked_copies` and
  `relocation_keeps_acked_writes` are reached by the relocation run, not as
  stated conclusions of a witness.

## Decision

M112 is accepted as A9 part 5. On every reachable state every started copy,
and every tracked initializing copy other than the routing's primary,
processed every acked write; a takeover by a started copy of the line keeps
every acked and kept write, with T2 on the new primary and T1 once it has
refreshed; and a relocation handoff keeps every acked write. No premise
assumes a conclusion and the witnesses reach the premises. A9 is CLOSED with
its limits in other gaps (D64). Next: M113 resolves O3 toward Java, then
A10.
