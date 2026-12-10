# M93-R report

Key statements (`System.thy` unless noted):

```isabelle
definition system_ack_ok :: "system_state ⇒ write_receipt ⇒ bool" where
  "system_ack_ok st w ⟷
     (case sys_replications st w of
        None ⇒ False
      | Some rop ⇒ replication_may_ack rop) ∧
     (case sys_after_write st of
        None ⇒ sys_durability st ≠ Durability_request
      | Some awa ⇒ after_write_may_respond awa)"

lemma replication_may_ack_iff:   (* Replication_Operation.thy *)
  "replication_may_ack op ⟷
     rop_primary_applied op ∧ ¬ rop_failed op
     ∧ (∀aid action. rop_copies op aid = Some action ⟶ ¬ copy_action_pending action)"

definition copy_has_processed st aid w ⟷
  lcp_has_processed (res_lcp (sys_replicas st aid)) (wr_seq_no w)

theorem acked_write_replicated_or_removed:
  assumes "system_reachable st"
    and "w ∈ sys_acked_writes st"
  shows "∃rop. sys_replications st w = Some rop ∧ replication_may_ack rop
           ∧ (∀aid ∈ rop_targets rop.
                copy_has_processed st aid w
                ∨ (aid ∈ sys_retired_allocations st ∧ aid ∉ rt_in_sync (sys_tracker st)))
           ∧ (∀aid ∈ rop_unavailable rop.
                aid ∈ sys_retired_allocations st ∧ aid ∉ rt_in_sync (sys_tracker st))"

theorem acked_write_on_in_sync_copies:   (* Safety.thy *)
  assumes "system_reachable st" and "w ∈ sys_acked_writes st"
  shows "∃rop. sys_replications st w = Some rop ∧ replication_may_ack rop
           ∧ (∀aid ∈ rt_in_sync (sys_tracker st).
                aid ∈ rop_targets rop ∪ rop_unavailable rop ⟶
                copy_has_processed st aid w)"

corollary system_step_new_replication_group:
  assumes "system_step st st'"
    and "sys_replications st w = None"
    and "sys_replications st' w = Some rop"
  shows "rop_targets rop ∪ rop_unavailable rop =
           rt_in_sync (sys_tracker st) - set_option (srv_primary (sys_routing st))"
    and "rop_targets rop =
           rt_in_sync (sys_tracker st) ∩ srv_assigned (sys_routing st)
           - set_option (srv_primary (sys_routing st))"
    and "replication_may_ack rop ⟷
           rt_in_sync (sys_tracker st) - set_option (srv_primary (sys_routing st)) = {}"

corollary no_ack_right_after_mark_primary:
  assumes "system_step st st'"
    and "sys_replications st w = None"
    and "sys_replications st' w = Some rop"
    and "rt_in_sync (sys_tracker st) - set_option (srv_primary (sys_routing st)) ≠ {}"
  shows "¬ system_ack_ok st' w"

lemma system_step_keeps_replication_group:
  assumes "system_step st st'"
    and "sys_replications st w = Some rop"
    and "sys_replications st' w = Some rop'"
  shows "rop_targets rop' = rop_targets rop ∧ rop_unavailable rop' = rop_unavailable rop"

lemma system_step_ack_event:
  assumes "system_step st st'"
    and "w ∉ sys_acked_writes st"
    and "w ∈ sys_acked_writes st'"
  shows "system_ack_ok st w"

lemma a3_replication_witnesses:   (* Safety.thy *)
  assumes pr: "p ≠ r"
  shows "∃st w rop. system_reachable st ∧ sys_replications st w = Some rop
           ∧ rop_targets rop = {r} ∧ r ∈ rt_in_sync (sys_tracker st)
           ∧ ¬ copy_has_processed st r w ∧ ¬ system_ack_ok st w"
    and "∃st w rop. system_reachable st ∧ w ∈ sys_acked_writes st
           ∧ sys_replications st w = Some rop ∧ rop_targets rop = {r}
           ∧ rop_copies rop r = Some Copy_replicated
           ∧ copy_has_processed st r w ∧ r ∈ rt_in_sync (sys_tracker st)"
    and "∃st w rop. system_reachable st ∧ w ∈ sys_acked_writes st
           ∧ sys_replications st w = Some rop ∧ rop_targets rop = {r}
           ∧ rop_copies rop r = Some Copy_removed
           ∧ ¬ copy_has_processed st r w ∧ r ∉ rt_in_sync (sys_tracker st)
           ∧ r ∈ sys_retired_allocations st"
```

Both reachable theorems follow from `system_reachable_replication_ok`:

```isabelle
definition replication_copies_ok st w rop ⟷
  replication_operation_well_formed rop ∧ rop_primary_applied rop
  ∧ (∀aid. rop_copies rop aid = Some Copy_replicated ⟶ copy_has_processed st aid w)
  ∧ (∀aid. rop_copies rop aid = Some Copy_removed ⟶ aid ∈ sys_retired_allocations st)

definition system_replication_ok st ⟷
  (∀w rop. sys_replications st w = Some rop ⟶ replication_copies_ok st w rop)
  ∧ (∀w ∈ sys_acked_writes st. ∃rop. sys_replications st w = Some rop ∧ replication_may_ack rop)
  ∧ sys_retired_allocations st ∩ rt_in_sync (sys_tracker st) = {}
```

A3 bar:

1. No premise assumes the conclusion. The reachable theorems assume
   reachability and `w ∈ sys_acked_writes st` (the ack event's record). The
   step lemmas assume the step and that the write's operation is absent before
   and present after (or present in both), plus, for
   `no_ack_right_after_mark_primary`, a non-empty in-sync group. None assumes
   a replication, apply or ack-eligibility fact.
2. Reachability does the work: `system_replication_ok` is an induction over
   every step. The replica-success case uses `replica_apply_step_processes_op`;
   the other replica-engine steps keep processed seqnos
   (`replica_apply_step_keeps_processed`); the tracker steps use the in-sync
   growth lemmas and the retirement guards; the ack case uses `system_ack_ok`.
3. Criterion: the ack is an event for one write (`system_step_ack_event`);
   right after the primary op a write whose group is non-empty cannot be acked
   (`no_ack_right_after_mark_primary`); the group is the tracker's in-sync set
   minus the primary, sampled at that step and never changed; on reachable
   states every copy in it has applied the write's seqno or was removed from
   in-sync by a completed fail-shard or mark-stale (retired, never in-sync
   again), so every copy of the group still in-sync has applied the write. The
   witnesses reach the pending state, the replicated ack and the removed ack on
   a two-copy run.

Java checked: `ReplicationOperation.java:111-142` (coordination ref, primary
op), `144-232` (`handlePrimaryResult`: GCP, then group, after the primary op),
`234-250` (one ref per unavailable in-sync copy), `252-278` (one ref per target
other than the primary), `280-380` (success releases after checkpoint update;
failure hands the ref to `failShardIfNeeded`), `445-490` (`onNoLongerPrimary`
fails the op and the primary shard); `ReplicationGroup.java:33-74` (unavailable
= in-sync − routing ids; targets = tracked routing entries, in-sync ⇒ tracked);
`TransportWriteAction.java:518-546` (every write-replica failure, including
shard-not-available, calls `remoteShardFailed` with mark-stale). No Java bug
found.

Limits (recorded in FIDELITY_GAPS A3 and the gaps named):

- Copies that become in-sync after the group was sampled are not covered;
  Java covers them through recovery tracking and replay (B11, B12). Java's
  tracked initializing copies and relocation targets are not targets here.
- "Applied" is "seqno processed on that copy's checkpoint tracker"; the free
  `sys_replica_apply` step can process the seqno with another op (A5, B9).
- After-write gate is global (A7); the operation holds no primary permit (A10,
  B15); master completion and no-longer-primary are free choices without a term
  check, and the latter does not fail the primary (B13); the group reads the
  routing view, not the tracker's applied routing table (A9); the tracker drops
  a failed copy at the master's acknowledgement (D19); a crash clears
  operations and acks (A6).

Decision (D21, unattended): A3 closed; the later-in-sync extension moves to
B11/B12 (open-decisions O2).
