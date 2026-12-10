# M107-R report — A8 against Java, and the A8 closure

## Key statements

System (the ack, the start, and the two refresh steps):

```isabelle
definition system_ack_ok st w ⟷
  (case sys_replications st w of None ⇒ False | Some rop ⇒ replication_may_ack rop) ∧
  (case sys_primary_after_writes st w of
     None ⇒ sys_durability st ≠ Durability_request ∧ wr_refresh_policy w = Refresh_none
   | Some awa ⇒ after_write_may_respond awa)

| sys_after_write_start:
    "… (M106 guards) ⟹
     tl_ops (pes_translog (sys_primary st)) loc = Some (receipt_translog_op w) ⟹
     needs_refresh = (wr_refresh_policy w ≠ Refresh_none) ⟹
     system_step st (st⦇sys_primary_after_writes := (sys_primary_after_writes st)(w ↦
           after_write_initial (sys_durability st) (Some loc) needs_refresh
             (pes_translog (sys_primary st)))⦈)"
| sys_after_write_refresh_immediate:
    "sys_primary_after_writes st w = Some awa ⟹ awa_refresh_pending awa ⟹
     awa_location awa = Some loc ⟹ wr_refresh_policy w = Refresh_immediate ⟹
     system_step st (st⦇
       sys_primary_after_writes := (sys_primary_after_writes st)(w ↦ after_write_finish_refresh awa),
       sys_listeners := post_write_refresh Refresh_immediate loc (sys_listeners st),
       sys_refreshed_writes := (if rls_allowed (sys_listeners st)
                                then sys_accepted_writes st else sys_refreshed_writes st)⦈)"
| sys_after_write_refresh_wait_until:
    "sys_primary_after_writes st w = Some awa ⟹ awa_refresh_pending awa ⟹
     wr_refresh_policy w = Refresh_wait_until ⟹
     (rls_allowed (sys_listeners st) ⟶ w ∈ sys_refreshed_writes st) ⟹
     system_step st (st⦇sys_primary_after_writes :=
       (sys_primary_after_writes st)(w ↦ after_write_finish_refresh awa)⦈)"
(* sys_replica_write gets the same needs_refresh premise *)
```

Restart_Durability (invariant):

```isabelle
definition system_refresh_policies_ok st ⟷
  (∀w awa. sys_primary_after_writes st w = Some awa ⟶
     wr_refresh_policy w ≠ Refresh_none ⟶
     ¬ awa_refresh_pending awa ⟶ ¬ awa_refresh_failed awa ⟶
     rls_allowed (sys_listeners st) ⟶ w ∈ sys_refreshed_writes st)
  ∧ (∀w ∈ sys_acked_writes st. wr_refresh_policy w ≠ Refresh_none ⟶
       rls_allowed (sys_listeners st) ⟶ w ∈ sys_refreshed_writes st)

lemma system_reachable_refresh_policies_ok:
  "system_reachable st ⟹ system_refresh_policies_ok st"
```

Safety:

```isabelle
theorem finished_refresh_covers_write_on_reachable:
  assumes "system_reachable st"
    and "sys_primary_after_writes st w = Some awa"
    and "wr_refresh_policy w ≠ Refresh_none"
    and "¬ awa_refresh_pending awa" and "¬ awa_refresh_failed awa"
    and "rls_allowed (sys_listeners st)"
  shows "w ∈ sys_refreshed_writes st"

theorem acked_refresh_policy_refreshed_on_reachable:
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
    and "wr_refresh_policy w ≠ Refresh_none" and "rls_allowed (sys_listeners st)"
  shows "w ∈ sys_refreshed_writes st"

theorem acked_refresh_policy_search_visible_on_reachable:
  assumes (the same four)
  shows "system_search_get st (wr_id w) = write_search_result w
         ∨ receipt_superseded (sys_accepted_writes st) w"

lemma system_refresh_without_after_write_blocks_ack:
  assumes "sys_primary_after_writes st w = None" and "wr_refresh_policy w ≠ Refresh_none"
  shows "¬ system_ack_ok st w"

lemma a8_refresh_policy_witness:   (* for any pol ≠ Refresh_none *)
  (1) "∃st w awa. system_reachable st ∧ sys_primary_after_writes st w = Some awa
         ∧ awa_refresh_pending awa ∧ wr_refresh_policy w = pol
         ∧ rls_allowed (sys_listeners st) ∧ w ∉ sys_refreshed_writes st
         ∧ ¬ system_ack_ok st w"
  (2) "∃st w. system_reachable st ∧ w ∈ sys_acked_writes st
         ∧ wr_refresh_policy w = pol ∧ rls_allowed (sys_listeners st)
         ∧ wr_id w = d ∧ wr_kind w = Primary_index ∧ wr_content w = c
         ∧ system_search_get st d = Some c"
  (3) "∃st w awa. system_reachable st ∧ sys_primary_after_writes st w = Some awa
         ∧ wr_refresh_policy w = pol ∧ ¬ awa_refresh_pending awa
         ∧ ¬ awa_refresh_failed awa ∧ rls_allowed (sys_listeners st)"
```

## D13 bar

1. No premise assumes a conclusion. The theorems assume reachability, an
   acked write or a primary action that finished its refresh without
   failing, a policy other than NONE, and reads allowed. None mentions
   `sys_refreshed_writes` or the searcher.
2. Reachability does the work. `system_refresh_policies_ok` is proved by
   induction over every step, with explicit cases for the seven after-write
   steps, the ack, the public, post-recovery and forced refreshes, the
   primary write and the replica permit; the other steps close by
   simplification. The cases use the start's `needs_refresh` premise, the
   WAIT_UNTIL guard, the IMMEDIATE step's marking and the no-action ack's
   NONE; without any one of them a step of the witness run would break the
   invariant (argued, not proved). The premises are jointly satisfiable
   for both policies: witness (2) has every premise of the ack theorems
   with search returning the content, (3) every premise of
   `finished_refresh_covers_write_on_reachable`, and (1) has the refresh
   pending, reads allowed, the write unrefreshed and not ackable.
3. Wording, item by item (FIDELITY_GAPS A8):
   - "WAIT_UNTIL/IMMEDIATE can be acked with `needs_refresh=False`": the
     start and the replica write take `needs_refresh` from the policy, and
     with no action the ack needs NONE
     (`system_refresh_without_after_write_blocks_ack`).
   - "or after `finish_refresh` with no EXTERNAL refresh ever done": the
     IMMEDIATE finish is an external refresh; the WAIT_UNTIL finish needs
     one since the write while reads are allowed;
     `acked_refresh_policy_refreshed_on_reachable`.
   - "`post_write_refresh`, `add_refresh_listener`, `advance_synced_through`
     unused": `post_write_refresh` has been the refresh step's effect since
     M89, with a free policy until M107 and now only in the IMMEDIATE step;
     WAIT_UNTIL is modelled by its firing condition, the listener list and
     `rls_synced_through` staying abstract (B18).
   - Fill "carry policy + location in the action; finish only when
     covered": the write carries the policy, the action the location
     (M106); `finished_refresh_covers_write_on_reachable`.

## Java checked (pin `63c8c5e8a0cc`)

- `TransportWriteAction.java:416-439`: `needsRefreshAction =
  request.getRefreshPolicy() != NONE` (`:426`). `run` (`:459-507`): when
  `needsRefreshAction` (`:468`) it builds a listener that records the
  refresh failure (`:470-486`) and calls `postWriteRefresh.refreshShard`
  on the primary or `PostWriteRefresh.refreshReplicaShard` on a replica,
  both with the request's policy (`:488-498`).
- `PostWriteRefresh.java:43-76` (`refreshShard`) and `:78-90`
  (`refreshReplicaShard`): NONE answers at once; WAIT_UNTIL via
  `waitUntil` (`:96-102`: `addRefreshListener(location, …)`, or answer at
  once with no location); IMMEDIATE via `immediate` (`:92-94`:
  `IndexShard.externalRefresh`). Unpromotable shards: `refreshUnpromotables`
  and `sendUnpromotableRequests` (not modelled).
- `IndexShard.java:4998-5020` (`addRefreshListener`): before post-recovery
  has started the listener answers `false` at once; once it has, the
  listener waits for it to finish, then answers `false` if reads are not
  allowed and otherwise goes to `refreshListeners.addOrNotify`.
  `IndexShard.java:2182-2187`: `postRecovery` publishes
  `postRecoveryComplete` at its start and completes it after its
  `post_recovery` refresh.
- `RefreshListeners.java:132-167` (`addOrNotify`): a location at or before
  `lastRefreshedLocation` answers `false` at once; with a free slot and no
  refresh forcers the listener is registered; otherwise a refresh is
  forced and the listener answers `true`.
- `IndexShard.java:4281`: `refreshListeners` is an external refresh
  listener, so only external refreshes move the last refreshed location.

## Limits

- While reads are not allowed nothing is claimed: Java's WAIT_UNTIL answers
  at once then, and the post-recovery refresh covers every accepted write.
  The model's post-recovery is one step, so it has no window in which a
  listener waits for a post-recovery in progress; such a listener finds
  its write covered by the post-recovery refresh, as the model's finish
  does after the step.
- One listener set for the acting primary: after a failover the promoted
  copy keeps the old primary's listeners, or after a crash has reads
  disallowed until `sys_primary_post_recovery`, where Java's promoted shard
  has its own, already allowed (A9).
- WAIT_UNTIL coverage is the ghost `sys_refreshed_writes`, not the listener
  list or `rls_synced_through` (B18). The listener cap of the forced
  refresh is free, so the list decides nothing.
- Replica refresh only clears its flag (no replica searcher, B18);
  unpromotable shards are not modelled (B18, `Rare_Paths`).
- As for T1, the acting engine's writes since its last change (A6, A9).

## Decision

A8 is CLOSED (D59, unattended mode). The fill is in place and the criterion
holds on reachable states; what is left belongs to A9 and B18, as recorded
in O25. O23 is resolved. Next: A9.
