# M103-R report

Key statements (`System.thy`, then `Safety.thy`):

```isabelle
(* system_state *)  sys_history :: "write_receipt set"      (* every write a primary accepted *)
                    sys_ack_history :: "write_receipt set"  (* every write a client saw acked *)
(* written only by system_apply_primary_write (accept: insert the receipt) and sys_ack_write *)

definition system_history_sets_ok st ⟷
  sys_accepted_writes st ⊆ sys_history st ∧ sys_acked_writes st ⊆ sys_ack_history st
  ∧ sys_ack_history st ⊆ sys_history st
lemma system_reachable_history_sets_ok: "system_reachable st ⟹ system_history_sets_ok st"

definition system_history_terms_ok st ⟷
  history_unique (sys_history st)
  ∧ history_terms_at_most (sys_history st) (srv_primary_term (sys_routing st))
  ∧ history_terms_at_most (sys_history st) (pts_operation (sys_terms st))
  ∧ (rt_primary_mode (sys_tracker st) ⟶
       history_seqs_at_term (sys_history st) (pts_operation (sys_terms st))
         (lcp_max_seq_no (pes_lcp (sys_primary st))))
  ∧ (∀pps. sys_promotion st = Some pps ⟶ pps_phase pps = Promotion_idle ⟶
       ¬ rt_primary_mode (sys_tracker st) ∧ history_terms_below (sys_history st) (pps_primary_term pps))
  ∧ (sys_primary_aid st ≠ None ⟶ ¬ rt_primary_mode (sys_tracker st) ⟶ sys_promotion st = None ⟶
       history_terms_below (sys_history st) (pts_operation (sys_terms st)))
  ∧ (∀b. srv_primary (sys_routing st) = Some b ⟶ b ∈ system_initializing_copies st ⟶
       history_terms_below (sys_history st) (srv_primary_term (sys_routing st))
       ∧ (rt_primary_mode (sys_tracker st) ⟶ pts_operation (sys_terms st) < srv_primary_term (sys_routing st))
       ∧ (∀pps. sys_promotion st = Some pps ⟶ pps_phase pps = Promotion_idle ⟶
            pps_primary_term pps < srv_primary_term (sys_routing st)))
  ∧ (rt_in_sync (srv_tracker (sys_routing st)) = {} ⟶ sys_history st = {})
lemma system_reachable_history_terms_ok: "system_reachable st ⟹ system_history_terms_ok st"

definition system_provenance_ok st ⟷
  engine_in_history (sys_history st) (sys_primary st)
  ∧ (∀aid. replica_in_history (sys_history st) (sys_replicas st aid))
  ∧ (∀aid. store_in_history (sys_history st) (sys_stores st aid))
(* engine/replica_in_history: version map (current, old, tombstones), Lucene doc values,
   translog; store_in_history: Lucene doc values and translog. A version comes from the
   history iff ∃w ∈ H. wr_id w = d ∧ receipt_version w = v; a translog op is a no-op or
   receipt_translog_op w for some w ∈ H. *)
lemma system_reachable_provenance_ok: "system_reachable st ⟹ system_provenance_ok st"

lemma system_current_version_in_history:
  assumes "system_reachable st" and "system_current_version st d = Some v"
  shows "∃w ∈ sys_history st. wr_id w = d ∧ receipt_version w = v"

theorem history_keeps_writes:                                                (* Safety *)
  assumes "system_step⇧*⇧* st st'"
  shows "sys_history st ⊆ sys_history st' ∧ sys_ack_history st ⊆ sys_ack_history st'"

theorem ack_record_in_history:
  assumes "system_reachable st"
  shows "sys_accepted_writes st ⊆ sys_history st" and "sys_acked_writes st ⊆ sys_ack_history st"
    and "sys_ack_history st ⊆ sys_history st"

theorem history_seqno_term_unique:
  assumes "system_reachable st" and "w ∈ sys_history st" and "w' ∈ sys_history st"
    and "wr_seq_no w = wr_seq_no w'" and "wr_term w = wr_term w'"
  shows "w = w'"

theorem primary_mode_entry_above_history:
  assumes "system_reachable st" and "system_step st st'"
    and "¬ rt_primary_mode (sys_tracker st)" and "rt_primary_mode (sys_tracker st')"
  shows "∀w ∈ sys_history st'. wr_term w < pts_operation (sys_terms st')"

theorem writes_after_primary_mode_ends_use_higher_term:
  assumes "system_reachable st" and "¬ rt_primary_mode (sys_tracker st)"
    and "system_step⇧*⇧* st st'"
    and "w ∈ sys_history st" and "w' ∈ sys_history st'" "w' ∉ sys_history st"
  shows "wr_term w < wr_term w'"

corollary writes_after_crash_use_higher_term:
  assumes "system_reachable st" and "system_step st st1"
    and "sys_primary_aid st = Some p" "p ∉ sys_crashed_copies st" "p ∈ sys_crashed_copies st1"
    and "system_step⇧*⇧* st1 st2"
    and "w ∈ sys_history st" and "w2 ∈ sys_history st2" "w2 ∉ sys_history st1"
  shows "wr_term w < wr_term w2"

theorem seqno_occ_accept_names_history_write:
  assumes "system_reachable st"
    and "pwr_if_seq_no req = Some if_seq_no" "pwr_if_primary_term req = Some if_primary_term"
    and "fst (primary_write_step req pt (sys_primary st)) = Primary_accept"
  shows "∃w ∈ sys_history st. wr_id w = pwr_id req ∧ wr_kind w = Primary_index
           ∧ wr_seq_no w = if_seq_no ∧ wr_term w = if_primary_term
           ∧ system_current_version st (pwr_id req) = Some (receipt_version w)"

theorem seqno_occ_on_history:
  assumes "system_reachable st"
    and "pwr_if_seq_no req = Some if_seq_no" "pwr_if_primary_term req = Some if_primary_term"
      "pwr_version_type req = Version_internal" "pwr_version req = versions_match_any"
  shows "fst (primary_write_step req pt (sys_primary st)) = Primary_accept
         ⟷ (∃w ∈ sys_history st. wr_id w = pwr_id req ∧ wr_kind w = Primary_index
                ∧ wr_seq_no w = if_seq_no ∧ wr_term w = if_primary_term
                ∧ system_current_version st (pwr_id req) = Some (receipt_version w))"

corollary seqno_occ_names_history_write:
  assumes "system_reachable st" and "w ∈ sys_history st"
    and "pwr_if_seq_no req = Some (wr_seq_no w)" "pwr_if_primary_term req = Some (wr_term w)"
      "pwr_version_type req = Version_internal" "pwr_version req = versions_match_any"
  shows "fst (primary_write_step req pt (sys_primary st)) = Primary_accept
         ⟷ wr_id w = pwr_id req ∧ wr_kind w = Primary_index
             ∧ system_current_version st (pwr_id req) = Some (receipt_version w)"

corollary seqno_occ_unknown_rejected:
  assumes "system_reachable st"
    and "pwr_if_seq_no req = Some if_seq_no" "pwr_if_primary_term req = Some if_primary_term"
    and "∀w ∈ sys_history st. wr_seq_no w = if_seq_no ⟶ wr_term w ≠ if_primary_term"
  shows "fst (primary_write_step req pt (sys_primary st)) ≠ Primary_accept"

lemma a6_history_witness:
  shows "∃st0 st1 st2 w w2.
           system_reachable st0 ∧ sys_durability st0 = Durability_async
           ∧ w ∈ sys_acked_writes st0 ∧ sys_primary_aid st0 = Some p
           ∧ system_step st0 st1 ∧ p ∈ sys_crashed_copies st1
           ∧ ¬ store_has_op (system_durable_store st1 p) (translog_op_of_replica_op (replica_op_of_receipt w))
           ∧ system_step⇧*⇧* st1 st2 ∧ sys_primary_aid st2 = Some p
           ∧ w ∈ sys_ack_history st2 ∧ w ∈ sys_history st2
           ∧ w2 ∈ sys_accepted_writes st2 ∧ w2 ∈ sys_history st2
           ∧ wr_id w2 = wr_id w ∧ wr_seq_no w2 = wr_seq_no w ∧ wr_term w < wr_term w2
           ∧ system_current_version st2 (wr_id w) = Some (receipt_version w2)
           ∧ (∀req pt. pwr_id req = wr_id w ⟶ pwr_if_seq_no req = Some (wr_seq_no w)
                ⟶ pwr_if_primary_term req = Some (wr_term w)
                ⟶ fst (primary_write_step req pt (sys_primary st2)) ≠ Primary_accept)"
```

The witness starts from `a6_ack_state`: from `index_created_witness`, p takes
the uid lock and a permit, indexes d at term t + 1 with seqno 0, marks the
write applied (empty group) and acks it under ASYNC, with nothing synced.
Then:

1. p's node crashes (`sys_crash_primary`). Its translog was never synced, so
   the store's translog is empty and lacks w's operation; the ack record
   keeps w.
2. The master fails p; as the last active copy it stays in-sync, and the
   term rises to t + 2.
3. The master allocates p from its store at t + 3.
4. p restarts with nothing to replay (`sys_restart_from_store p []`): the
   engine opens on the empty commit, max seqno `NO_OPS_PERFORMED`.
5. Post-recovery, the master starts p, p activates, takes the uid lock and a
   permit, and accepts a new write w2 of d, which gets seqno 0 at term t + 3.
   d's current version is w2's, and a compare-and-set naming (0, t + 1) is
   rejected (`seqno_occ_rejects_other_primary_term`).

Bar for M103 (D13):

1. No premise assumes the conclusion.
   - `history_keeps_writes` assumes a run; `ack_record_in_history` assumes
     reachability.
   - `history_seqno_term_unique` assumes reachability and two history
     writes with the same seqno and term; that they are equal is concluded.
   - `primary_mode_entry_above_history` assumes reachability and a step
     into primary mode. The step's kind and every bound on terms are
     concluded.
   - `writes_after_primary_mode_ends_use_higher_term` assumes reachability,
     a state out of primary mode, a run, a write in the history at its start
     and one that joined later. Nothing about terms is assumed.
   - `writes_after_crash_use_higher_term` assumes the step that crashes or
     closes the acting primary. That the copy is then out of primary mode
     comes from `crash_resets_primary_node`.
   - The T3 theorems assume reachability and the request's shape (a
     compare-and-set; for the iff, internal versioning and no expected
     version). `seqno_occ_accept_names_history_write` assumes acceptance and
     concludes the history write; `seqno_occ_unknown_rejected` assumes only
     that no history write has the named seqno and term.
   - The witness assumes nothing.
2. Reachability does the work.
   - `system_history_sets_ok` is an induction over every step; the ack case
     uses `system_write_receipts_ok`.
   - `system_history_terms_ok` is an induction over every step that uses
     `system_terms_ok`, `system_guarantee_holds`, `system_unstarted_ok` and
     `system_relocation_ok`. The master's fail and initialize changes raise
     the routing term above every history term while the primary
     initializes. The promotion's blocked step raises the operation term to
     the promotion's (`bump_terms_under_block_operation`). The store
     recovery and the restart set the terms to the routing term, and
     activation keeps them. A primary write takes seqno max + 1 at the
     operation term.
   - `system_provenance_ok` is an induction over every step that uses
     `system_history_sets_ok` and `system_write_receipts_ok`: a replica
     applies only operations of accepted writes, which are in the history.
     Its cases cover the primary accept, the replica apply, peer and store
     recovery, the restart's replay of the store's translog, the flush, both
     crashes, the hand-over and the relocation.
   - The run-level theorem also uses `system_reachable_operation_term_monotone`
     (M92) and `system_step_history_new` (a write joins the history only from
     a primary in primary mode, at its operation term).
3. Criterion (FIDELITY_GAPS A6, D54 part 3): every part holds.
   - "Clients do not forget acks they observed, so the ack record must
     survive a crash." The requirement names `sys_acked_writes`; D54 makes
     `sys_ack_history` the ack record and keeps `sys_acked_writes` per
     engine, because T1 and T2 since the last change are stated over it. No
     step removes from `sys_ack_history` (`history_keeps_writes`), and it
     holds every write any engine acked (`ack_record_in_history`). The
     witness shows it keeping an ack whose operation the crash lost.
   - "After a crash the copy takes writes again only at a higher primary
     term": `writes_after_crash_use_higher_term`, from
     `writes_after_primary_mode_ends_use_higher_term`, under reachability
     alone.
   - "So no (seqno, term) names two writes": `history_seqno_term_unique`
     over the whole run.
   - "T3 is re-proved over a write history that a crash does not clear":
     `seqno_occ_on_history`, `seqno_occ_names_history_write` and
     `seqno_occ_unknown_rejected` over `sys_history`. The witness shows a
     compare-and-set naming a lost write rejected after its seqno was given
     out again at a higher term.

   A6 as a whole is not met. "T1/T2 must be re-proved across crashes for
   the acks Java keeps" is M104 (O19): T1 and T2 are still stated over the
   engine's acked writes, so they cover acks since the last crash or
   primary change.

Java checked at the pin:

- `IndexMetadataUpdater.shardInitialized` (`:53-56`): `increasePrimaryTerm`
  for every initialized primary; `shardFailed` (`:90-98`):
  `increasePrimaryTerm` when an active primary fails.
- `IndexShard` constructor (`:464-474`): the pending term and the tracker's
  term are the index metadata's term.
- `IndexShard.updateShardState` (`:682-741`): a term change on a primary
  routing is only a promotion (`:690`), terms only go up, and
  `bumpPrimaryTerm` runs before `activatePrimaryMode` under the permit
  block.
- `LocalCheckpointTracker` (`:65-87`): `nextSeqNo` starts at the commit's
  max seqno + 1 and `generateSeqNo` hands out the next one.
- `InternalEngine.resolveDocVersion` (`:1157-1162`) and the compare-and-set
  plans (`:2125-2147` for index, `:2624-2641` for delete): `ifSeqNo` and
  `ifPrimaryTerm` are compared with the current version from the version
  map, else Lucene.

No Java bug found.

Limits (recorded in FIDELITY_GAPS A6, D54 and the open decisions named):

- T1 and T2 across restarts, for the acks whose operation is durable in the
  store the restart reads, are M104 (O19); so is REQUEST against ASYNC on
  replica stores (D52, D54).
- `seqno_occ_on_history` is for internal versioning with no expected
  version; for other version types only the necessary direction holds
  (`seqno_occ_accept_names_history_write`), as the version check adds its
  own condition.
- Acks across a failover need A9, B9 and B13. The restart's global
  checkpoint (O20), the finite replay set (O21) and the gap no-ops' translog
  entries (B8) are as after M102.

Decision: M103's criterion holds. A6 stays OPEN (D52, D54); part 4 is M104.
