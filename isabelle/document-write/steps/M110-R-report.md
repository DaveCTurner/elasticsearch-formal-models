# M110-R report — A9 part 3 against Java; A9 stays open

## Key statements

```isabelle
(* System: the line's copies, a ghost no guard reads *)
definition line_start_ok :: "primary_engine_state ⇒ write_receipt set ⇒ write_receipt set ⇒
     replica_engine_state ⇒ bool" where
  "line_start_ok p ks ws res ⟷
     (∀s. lcp_has_processed (res_lcp res) s ⟶ s ≤ lcp_max_seq_no (pes_lcp p))
     ∧ (∀d. resolve_doc_version (res_version_map res) (res_lucene res) d =
            primary_current_version p d)
     ∧ (∀k ∈ ks. engine_covers_write ws res k)"

definition line_start_copies p ks st = {aid. line_start_ok p ks (sys_history st) (sys_replicas st aid)}

  system_initial:                    sys_line_copies = UNIV
  system_hand_over_primary aid st:   sys_line_copies := line_start_copies
                                       (engine_of_replica (sys_replicas st aid)) (takeover_kept_writes aid st) st
  system_recover_from_store, sys_crash_primary:
                                     sys_line_copies := line_start_copies primary_engine_initial {} st
  system_restart_from_store aid:     sys_line_copies := line_start_copies
                                       (restarted engine, gaps filled) (restart_kept_writes aid st) st
  sys_recovery_initiate_tracking:    sys_line_copies := insert aid (sys_line_copies st)
  system_complete_relocation_handoff source target:
                                     sys_line_copies := insert source (sys_line_copies st)

(* M108: what a copy's engine covers *)
definition engine_covers_write ws e w ⟷
  (∃wl ∈ ws. wr_id wl = wr_id w ∧ (wl = w ∨ wr_seq_no w < wr_seq_no wl)
     ∧ wr_seq_no wl ≤ lcp_max_seq_no (res_lcp e)
     ∧ primary_realtime_get (engine_of_replica e) (wr_id wl) = write_get_result wl
     ∧ lucene_docs (res_lucene e) (wr_id wl) = write_search_result wl)

(* Line_Copies: well-formed engines and the line's base *)
definition engine_parts_ok m l lu ⟷
  lcp_bounded l
  ∧ (∀d v. lvm_get m d = Some v ⟶ lvv_seq_no v ≤ lcp_max_seq_no l)
  ∧ (∀d dm. lucene_meta lu d = Some dm ⟶ ldm_seq_no dm ≤ lcp_max_seq_no l)
  ∧ (∀d v. lvm_get m d = Some v ⟶ is_delete_version v ⟶ lucene_docs lu d = None)

definition system_engines_ok st ⟷
  pes_parts_ok (sys_primary st) ∧ (∀aid. res_parts_ok (sys_replicas st aid))
  ∧ (∀aid. store_parts_ok (sys_stores st aid))

definition system_line_base_ok st ⟷
  (∀d v. sys_restored_versions st d = Some v ⟶
     lvv_seq_no v ≤ lcp_max_seq_no (pes_lcp (sys_primary st))
     ∧ (∀w ∈ sys_accepted_writes st. lvv_seq_no v < wr_seq_no w))
  ∧ (∀k ∈ sys_kept_writes st. ∀w ∈ sys_accepted_writes st. wr_seq_no k < wr_seq_no w)
  ∧ sys_kept_writes st ⊆ sys_history st

lemma system_reachable_engines_ok:   "system_reachable st ⟹ system_engines_ok st"
lemma system_reachable_line_base_ok: "system_reachable st ⟹ system_line_base_ok st"

(* Line_Copies: the per-copy invariant *)
definition copy_version e = resolve_doc_version (res_version_map e) (res_lucene e)

definition engine_shows e w ⟷
  primary_realtime_get (engine_of_replica e) (wr_id w) = write_get_result w
  ∧ lucene_docs (res_lucene e) (wr_id w) = write_search_result w

definition latest_processed st aid w ⟷
  w ∈ sys_accepted_writes st ∧ copy_has_processed st aid w
  ∧ (∀w' ∈ sys_accepted_writes st. wr_id w' = wr_id w ⟶ copy_has_processed st aid w' ⟶
       wr_seq_no w' ≤ wr_seq_no w)

definition line_copy_ok st aid ⟷
  (∀s. lcp_has_processed (res_lcp (sys_replicas st aid)) s ⟶
     s ≤ lcp_max_seq_no (pes_lcp (sys_primary st)))
  ∧ (∀w. latest_processed st aid w ⟶
       wr_seq_no w ≤ lcp_max_seq_no (res_lcp (sys_replicas st aid))
       ∧ copy_version (sys_replicas st aid) (wr_id w) = Some (receipt_version w)
       ∧ engine_shows (sys_replicas st aid) w)
  ∧ (∀d. (∀w ∈ sys_accepted_writes st. wr_id w = d ⟶ ¬ copy_has_processed st aid w) ⟶
       copy_version (sys_replicas st aid) d = sys_restored_versions st d
       ∧ (∀k ∈ sys_kept_writes st. wr_id k = d ⟶
            engine_covers_write (sys_history st) (sys_replicas st aid) k))
  ∧ (∀w ∈ sys_accepted_writes st. copy_has_processed st aid w ⟶
       (∀w' ∈ earlier_writes (sys_accepted_writes st) w. wr_seq_no w' ≤ res_msu (sys_replicas st aid)))

definition system_line_copies_ok st ⟷ (∀aid ∈ sys_line_copies st. line_copy_ok st aid)

lemma system_reachable_line_copies_ok: "system_reachable st ⟹ system_line_copies_ok st"

theorem line_copy_covers_processed_writes:
  assumes "system_reachable st" and "aid ∈ sys_line_copies st"
    and "w ∈ sys_accepted_writes st" and "copy_has_processed st aid w"
  shows "engine_covers_write (sys_history st) (sys_replicas st aid) w"

corollary line_copy_covers_acked_writes:
  assumes "system_reachable st" and "aid ∈ sys_line_copies st"
    and "w ∈ sys_acked_writes st" and "copy_has_processed st aid w"
  shows "engine_covers_write (sys_history st) (sys_replicas st aid) w"

theorem line_copy_covers_kept_writes:
  assumes "system_reachable st" and "aid ∈ sys_line_copies st"
    and "k ∈ sys_kept_writes st"
  shows "engine_covers_write (sys_history st) (sys_replicas st aid) k"

lemma promoted_copy_in_new_line:
  assumes "system_reachable st"
  shows "aid ∈ sys_line_copies (system_hand_over_primary aid st)"

(* Safety: witnesses *)
lemma a9_msu_witness:  assumes "p ≠ r" and "0 < t"  shows ... and
  "∃st w w'. system_reachable st ∧ r ∈ sys_line_copies st
     ∧ w ∈ sys_accepted_writes st ∧ copy_has_processed st r w
     ∧ w' ∈ sys_accepted_writes st ∧ wr_id w' = wr_id w
     ∧ wr_seq_no w' < wr_seq_no w ∧ ¬ copy_has_processed st r w'"                     (4)

lemma a4_failover_witness:  assumes "p ≠ r" and "0 < t"  shows ... and
  "∃s_ack w st. system_reachable s_ack ∧ w ∈ sys_acked_writes s_ack
     ∧ r ∈ sys_line_copies s_ack ∧ copy_has_processed s_ack r w
     ∧ system_step⇧*⇧* s_ack st ∧ system_reachable st
     ∧ w ∈ sys_kept_writes st ∧ r ∈ sys_line_copies st"                                  (3)

lemma a9_line_copies_witness:
  assumes "p ≠ r" and "p ≠ q" and "r ≠ q" and "0 < t"
  shows "∃st w. system_reachable st ∧ q ∈ sys_line_copies st
           ∧ w ∈ sys_accepted_writes st ∧ copy_has_processed st q w"                     (1)
    and "∃st w. system_reachable st ∧ system_step st (system_hand_over_primary r st)
           ∧ w ∈ sys_accepted_writes st ∧ q ∈ sys_line_copies st
           ∧ copy_has_processed st q w ∧ ¬ copy_has_processed st r w
           ∧ q ∉ sys_line_copies (system_hand_over_primary r st)
           ∧ r ∈ sys_line_copies (system_hand_over_primary r st)"                        (2)
```

## D13 bar

1. No premise assumes a conclusion. The theorems take reachability,
   membership of the line set, a write accepted, acked or kept, and
   `copy_has_processed`, which is about the copy's local checkpoint tracker.
   The conclusion is about the copy's realtime get and Lucene store.
   Membership is set at a line start by `line_start_ok`, whose third part is
   coverage of the kept writes. So right after a line start the kept-write
   theorem holds by definition for the copies that agreed. The content is
   that it stays true while the copy applies the line's writes, which can
   overwrite those documents, and for the copies a recovery or a handoff adds
   without any such check. The line has no writes when it starts, so
   membership says nothing about the processed and acked writes the other
   two theorems cover.
2. Reachability does the work. `system_line_copies_ok` is proved by
   induction over all 74 step rules (`system_step_preserves_line_copies_ok`,
   with named cases and a frame lemma for the rest):
   - Line starts use `line_copy_ok_at_line_start`: the line has no writes,
     and agreement gives the base.
   - Peer recovery tracking and the handoff's source use
     `line_copy_ok_of_primary`, from the primary's own invariants: it
     processed every accepted write, `system_occ_history_ok`, the kept
     writes realtime-visible, and `system_msu_ok`.
   - The replica write follows the replica plan:
     - a processed op is skipped;
     - a stale op is below the copy's version, which is the latest processed
       write's or the restored version, so the latest write does not change;
     - the append-only path cannot reach a document with an earlier processed
       write, by the MSU conjunct and I1;
     - an applied op becomes the latest write, and the restored version is
       below every line write (`system_line_base_ok`).
   - The permit acquire, the translog sync and the after-write sync use
     `line_copy_ok_engine_mono`.
   - The primary's write uses `line_copy_ok_primary_accept`: its seqno is
     above everything a copy processed.

   `system_engines_ok` and `system_line_base_ok` are themselves reachable
   invariants proved over every step.
3. Wording. FIDELITY_GAPS A9 item (a): "acked writes survive failover"
   needs to know which acked writes the promoted engine covers. M110
   proves the per-copy half for the line's copies: each covers every acked
   write it processed and every write the line kept. That a takeover by a
   copy of the line keeps every acked write, and that such a copy processed
   them, is M111. M110's criterion: the ghost set, the engine and base
   well-formedness, the per-copy invariant, the three theorems and the
   witnesses all hold as stated.

Witnesses (premises jointly satisfiable).
- `a9_msu_witness` (4): `r` is in the line set and has applied the second
  write on `d` but not the first. These are the processed-write theorem's
  premises, out of order.
- `a4_failover_witness` (3): `r` is in the line set and has applied an
  acked write (the acked corollary's premises). After `r`'s takeover the
  write is kept and `r` is in the new line (the kept theorem's premises).
- `a9_line_copies_witness`:
  - (1) `q` joins the line by recovering from `p` once `p` accepted a
    write, so `q` processed it.
  - (2) The master fails `p`, and with it the still initializing `q`, and
    promotes `r`, which never applied the write. `r`'s takeover leaves `q`
    out of the new line and keeps `r` in it, so membership is not trivial.

All of these are reachable states, and the proofs run the steps.

## Java checked (pin `63c8c5e8a0cc`)

- `InternalEngine.java:2172-2206` (`planIndexingAsNonPrimary`): a processed
  op skips Lucene; with the MSU at or below the processed checkpoint the op
  is appended (asserting MSU < seqno); otherwise
  `compareOpToLuceneDocBasedOnSeqNo` (`:1119-1154`) makes it stale
  (`processAsStaleOp`) or normal. `:2587-2607` (`planDeletionAsNonPrimary`)
  is the same without the append branch. The seqno is marked processed in
  every case (`:1447`, `:2517`). The model plans the same way (M109,
  `replay_outcome_non_primary_plan`), and the preservation proof follows
  these branches.
- `InternalEngine.java:3316-3340`: tombstones are pruned only at or below
  the processed checkpoint, for the reason the stale case uses: a later
  delete above it must stay visible to the comparison.
- `IndexShard.java:4598-4612`: a copy that sees a newer primary term rolls
  its engine back to the global checkpoint if it has operations above it.
  `:727`, `:768`: a promoted copy bumps its term under the permit block and
  resyncs its operations above the global checkpoint. Neither is modelled
  (B9, B10), which is why only the line's copies are claimed.
- `IndexShard.java:751`: the promoted copy keeps its engine; the line
  starts from it (M108).
- `RoutingNodes.java:637-663`: failing a primary fails its initializing
  replicas; the model's `copies_failed_with` does too, which the witness
  exercises with `q`.
- Peer recovery sends the source's Lucene commit, then operations above it
  (`RecoverySourceHandler`). The model copies the primary's engine in one
  step at tracking (B11), which is why a tracked target joins the line.

## Limits

- Only the line's copies are claimed. A copy outside the set may not show a
  write it processed; a Java copy in its place would be rolled back and
  resynced (B9, B10). `a9_line_copies_witness` (2) has one.
- Coverage is of the realtime get and the Lucene store. A replica's
  searcher and refresh are not modelled (B18).
- Peer recovery copies the primary's engine in one step (B11).
- The model never prunes tombstones (B5). Java prunes at or below the
  processed checkpoint, where an op is skipped as processed, so the stale
  case would not change.
- The invariant is over the current line. Writes of earlier lines enter
  only through the kept writes.

## Decision

M110 is accepted as A9 part 3. Each copy of the acting primary's line
covers every accepted, and so every acked, write it processed and every
write the line kept, on all reachable states, with reachable witnesses for
each theorem and for a copy left out at a takeover. A9 stays OPEN. Next:
M111, a takeover by a copy of the line keeps every acked write.
