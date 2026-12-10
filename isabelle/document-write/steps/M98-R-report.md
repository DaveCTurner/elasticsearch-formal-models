# M98-R report

Key statements (`System.thy` unless noted):

```isabelle
| sys_permits_try_acquire:
    "try_acquire_permit (sys_permits st) = Some (permits', acquired) ⟹
     (acquired ⟶ rt_primary_mode (sys_tracker st)) ⟹                  (* new *)
     system_step st (st⦇sys_permits := permits'⦈)"
| sys_primary_write_locked:
    "holds_doc_id_lock (sys_held_doc_ids st) (pwr_id req) ⟹
     op_active (sys_permits st) > 0 ⟹
     rt_primary_mode (sys_tracker st) ⟹                                 (* new *)
     pt = pts_operation (sys_terms st) ⟹
     primary_append_only_fresh req (sys_primary st) ⟹
     system_step st (system_apply_primary_write req pt st)"

theorem primary_permits_need_primary_mode:
  assumes "system_reachable st" and "system_step st st'"
    and "op_active (sys_permits st) < op_active (sys_permits st')"
  shows "rt_primary_mode (sys_tracker st')
         ∨ (∃aid op_term gcp msu_marker outcome.
              system_apply_replica_permit aid op_term gcp msu_marker st = (outcome, st'))"

lemma system_step_leaves_primary_mode:
  assumes "system_step st st'"
    and "rt_primary_mode (sys_tracker st)" and "¬ rt_primary_mode (sys_tracker st')"
  shows "sys_permits st' = operation_permits_initial"

definition system_unstarted_ok st ⟷
  (rt_in_sync (srv_tracker (sys_routing st)) = {} ⟶
     ¬ rt_primary_mode (sys_tracker st)
     ∧ sys_promotion st = None ∧ sys_relocation st = None
     ∧ sys_replications st = Map.empty
     ∧ sys_accepted_writes st = {} ∧ sys_acked_writes st = {})

lemma system_reachable_unstarted_ok:
  "system_reachable st ⟹ system_unstarted_ok st"

theorem unstarted_shard_has_no_writes:
  assumes "system_reachable st"
    and "rt_in_sync (srv_tracker (sys_routing st)) = {}"
  shows "¬ rt_primary_mode (sys_tracker st)"
    and "sys_accepted_writes st = {}" and "sys_acked_writes st = {}"
    and "sys_replications st = Map.empty"

corollary takeover_keeps_writes:
  assumes "system_reachable st" and "system_step st st'"
    and "sys_primary_aid st' = Some aid" and "sys_primary_aid st ≠ Some aid"
  shows "st' = system_hand_over_primary aid st
         ∨ sys_accepted_writes st ⊆ sys_accepted_writes st'
           ∧ sys_acked_writes st ⊆ sys_acked_writes st'"

lemma acked_write_witness:                            (* Safety.thy *)
  "∃st w. system_reachable st ∧ w ∈ sys_acked_writes st
     ∧ sys_accepted_writes st = {w} ∧ rls_allowed (sys_listeners st)
     ∧ wr_id w = d ∧ wr_kind w = Primary_index ∧ wr_content w = c
     ∧ wr_seq_no w = 0 ∧ wr_term w = Suc t"
lemma seqno_occ_correct_on_reachable_witness:         (* Safety.thy *)
  assumes "0 < t" and "t' ≠ t"  ...
lemma append_only_cas_on_reachable_witness:           (* Safety.thy *)
  assumes "0 < t"  ...
```

The store recovery's guard includes `rt_in_sync (srv_tracker (sys_routing
st)) = {}` (M97), so `unstarted_shard_has_no_writes` says that wherever a
store recovery is enabled on a reachable state there is no accepted write,
acked write or replication operation for it to discard.

Grep facts: the tracker leaves primary mode only at the hand-over
(`tracker_as_replica`, `System.thy:1132-1134`) and the store recovery
(`replication_tracker_initial`, `:1174-1176`); both set
`operation_permits_initial`. The relocation handoff activates the target
with the primary context and also gives fresh permits (`:1248-1251`). The
crash (`:1554-1575`) keeps the tracker and permits. Every other tracker
update keeps the mode, which `system_step_leaves_primary_mode` checks case
by case.

Bar (for the primary-mode part; A4 stays OPEN):

1. No premise assumes the conclusion. `primary_permits_need_primary_mode`
   assumes reachability, a step and a larger active permit count; primary
   mode in the target state is concluded, not assumed. In the relocation
   cases it comes from the invariant `system_relocation_ok`. In the
   promotion case it comes from the step itself, which activates primary
   mode under its block. `system_step_leaves_primary_mode` assumes only the
   step and the change of mode. `unstarted_shard_has_no_writes` assumes
   reachability and an empty in-sync set. `takeover_keeps_writes` assumes
   reachability, a step and a change of acting primary. The new guards are
   Java preconditions: `wrapPrimaryOperationPermitListener` hands a permit
   to its holder only if `isPrimaryMode()` (`IndexShard.java:4343-4352`).
   The write's guard adds nothing for a write that holds a primary permit:
   that permit was granted in primary mode (by the guard, or by
   `primary_permits_need_primary_mode` when it was delayed), and if the mode
   was left since then the permits were reset
   (`system_step_leaves_primary_mode`). It only refuses writes whose active
   count comes from another copy's replica permit (A9).
2. Reachability does the work. `system_unstarted_ok` is a new inductive
   invariant. The store recovery installs a replica-mode tracker and an
   empty history. The master's start puts the copy into the in-sync set,
   so the empty case no longer applies. Activation, promotion and relocation
   need an active copy, which `system_serving_in_sync_ok` (reachable, M97)
   rules out while the in-sync set is empty. Writes, the replication and
   the ack need primary mode or an accepted write. Once the in-sync set is
   non-empty it stays so (`system_step_master_in_sync_nonempty`), so the
   implication is never re-entered. `primary_permits_need_primary_mode`
   uses `system_relocation_ok` (reachable, M95) for the two relocation
   failure steps that release queued permits. `takeover_keeps_writes`
   uses `unstarted_shard_has_no_writes` for the store recovery case.
   Before M98, `system_unstarted_ok` failed on a reachable state. The old
   `acked_write_witness` (up to M97, `d7fbc1c8`) acked a write
   straight from `system_initial` (lock, permit, write, mark-primary, ack)
   with no copy allocated and the in-sync set empty. A store-recovered copy
   could do the same before its start (M97 review).
3. Criterion. The M97 plan for M98 asked for "the primary-mode refusal for
   permits, and a theorem that a store recovery discards no accepted or
   acked write (O14)". Both hold under reachability alone: a permit is
   granted at once only in primary mode, a delayed one only by a step that
   ends in primary mode, and a store recovery finds no accepted or acked
   write. The T1–T3 non-vacuity witnesses now reach their writes through
   allocation, store recovery, post-recovery, start and activation, so
   they show the guarded write path is still reachable.

Java checked at the pin: `IndexShard.java:4306-4318`
(`acquirePrimaryOperationPermit`, wrapped at `:4317`), `:4333` (the
all-permits variant is wrapped too), `:4343-4352`
(`wrapPrimaryOperationPermitListener`: release and
`ShardNotInPrimaryModeException` outside primary mode, `:4345-4349`),
`:4499-4512` (`acquireReplicaOperationPermit` uses the same
`indexShardOperationPermits`, without the wrapper), `:874-912`
(`relocated`: `completeRelocationHandoff` inside the all-permits block),
`:3638-3647` (`activateWithPrimaryContext`), `:682-688` and `:741`
(activation of a started primary; `activatePrimaryMode` in the promotion's
block); `ReplicationTracker.java:966` (constructor, replica mode), `:1096`
(`activatePrimaryMode`), `:1440` (`completeRelocationHandoff` clears primary
mode), `:1461` (`activateWithPrimaryContext`);
`TransportReplicationAction.java:508-525` (routing entry and allocation id,
not modelled: A10), `:526-535` (pending term), `:537-547`
(`ShardNotInPrimaryModeException` → `RetryOnPrimaryException`). No Java bug
found.

Limits (recorded in FIDELITY_GAPS and the decisions named):

- The other copies' replica permits count against the acting primary's
  `sys_permits` and need no primary mode (A9, A10). Nothing links a write
  to the permit it holds, and a write holds no permit through its
  replication (A10, M93 note).
- The write does not check the routing entry or the request's allocation
  id, or the request term against the pending term (A10, B15).
- A hand-over to a promoted copy restarts the write history (D23, O4; A9,
  A6). A crash clears it (A6).
- Two-step failover and term timing (O5; M99). Existing-store allocation
  (O16; A6). Recovery limits (B11, B17).

Decision: A4 stays OPEN. Of its "Not met" list only O14 is resolved; M99
merges failure and promotion with the term rising at the failure (O5).
