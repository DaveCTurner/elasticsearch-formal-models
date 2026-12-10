theory Engine_NoOp
  imports Lucene Translog Local_Checkpoint_Tracker Operation_Origin
begin

section \<open>Engine NoOp (M54)\<close>

text \<open>
  Abstract \<^verbatim>\<open>InternalEngine.innerNoOp\<close> / \<^verbatim>\<open>applyNoOpToLucene\<close>: soft-delete
  noop tombstone in Lucene (when not already processed), append a translog
  NoOp unless origin is from-translog, mark processed, and mark persisted
  when there is no new translog location. \<^verbatim>\<open>fillSeqNoGaps\<close> issues primary-
  origin NoOps then syncs the translog (persisted catches up).
\<close>

typedecl noop_reason

record engine_noop =
  noop_seq_no :: seq_no
  noop_primary_term :: primary_term
  noop_origin :: operation_origin
  noop_reason :: noop_reason

record noop_engine_state =
  nes_lucene_tombstones :: "seq_no set"
  nes_translog :: translog
  nes_translog_noops :: "seq_no set"
  nes_lcp :: local_checkpoint_tracker

definition noop_engine_initial :: noop_engine_state where
  "noop_engine_initial =
     \<lparr>
       nes_lucene_tombstones = {},
       nes_translog          = translog_initial,
       nes_translog_noops    = {},
       nes_lcp               = lcp_initial
     \<rparr>"

definition apply_noop_to_lucene ::
  "engine_noop \<Rightarrow> noop_engine_state \<Rightarrow> noop_engine_state"
  where
  "apply_noop_to_lucene op st =
     (let st1 = st\<lparr>nes_lcp :=
                     (nes_lcp st)\<lparr>lcp_max_seq_no :=
                        max (lcp_max_seq_no (nes_lcp st)) (noop_seq_no op)\<rparr>\<rparr>
      in if lcp_has_processed (nes_lcp st1) (noop_seq_no op) then st1
         else st1\<lparr>nes_lucene_tombstones :=
                    insert (noop_seq_no op) (nes_lucene_tombstones st1)\<rparr>)"

definition translog_append_noop ::
  "engine_noop \<Rightarrow> noop_engine_state \<Rightarrow> translog_location option \<times> noop_engine_state"
  where
  "translog_append_noop op st =
     (if origin_is_from_translog (noop_origin op) then (None, st)
      else
        (let (loc, tr') = translog_append
                            (Translog_no_op (noop_seq_no op) (noop_primary_term op)) 1
                            (nes_translog st)
         in (Some loc,
             st\<lparr>
               nes_translog       := tr',
               nes_translog_noops := insert (noop_seq_no op) (nes_translog_noops st)
             \<rparr>)))"

definition inner_noop ::
  "engine_noop \<Rightarrow> noop_engine_state \<Rightarrow> noop_engine_state"
  where
  "inner_noop op st =
     (let st1 = apply_noop_to_lucene op st;
          (loc_opt, st2) = translog_append_noop op st1;
          st3 = st2\<lparr>nes_lcp := lcp_mark_processed (noop_seq_no op) (nes_lcp st2)\<rparr>
      in if loc_opt = None then
           st3\<lparr>nes_lcp := lcp_mark_persisted (noop_seq_no op) (nes_lcp st3)\<rparr>
         else st3)"

definition sync_translog_after_noops :: "noop_engine_state \<Rightarrow> noop_engine_state" where
  "sync_translog_after_noops st =
     st\<lparr>nes_lcp :=
          lcp_mark_persisted (lcp_max_seq_no (nes_lcp st)) (nes_lcp st)\<rparr>"

definition fill_seq_no_gaps_noops ::
  "primary_term \<Rightarrow> noop_reason \<Rightarrow> noop_engine_state \<Rightarrow> nat \<times> noop_engine_state"
  where
  "fill_seq_no_gaps_noops primary_term reason st =
     (let cp = lcp_processed_checkpoint (nes_lcp st);
          mx = lcp_max_seq_no (nes_lcp st);
          count = (if cp < mx then nat (mx - cp) else 0);
          st' = (if cp < mx then
                   fold
                       (\<lambda>i s.
                          inner_noop
                            \<lparr>
                              noop_seq_no       = cp + 1 + int i,
                              noop_primary_term = primary_term,
                              noop_origin       = Origin_primary,
                              noop_reason       = reason
                            \<rparr>
                            s)
                       [0..<count]
                       st
                 else st)
      in (count, sync_translog_after_noops st'))"

lemma apply_noop_advances_max:
  "lcp_max_seq_no (nes_lcp (apply_noop_to_lucene op st))
     ≥ max (lcp_max_seq_no (nes_lcp st)) (noop_seq_no op)"
  by (simp add: apply_noop_to_lucene_def Let_def lcp_has_processed_def)

lemma apply_noop_tombstone_when_fresh:
  assumes "¬ lcp_has_processed (nes_lcp st) (noop_seq_no op)"
  shows "noop_seq_no op
           ∈ nes_lucene_tombstones (apply_noop_to_lucene op st)"
  using assms
  by (simp add: apply_noop_to_lucene_def Let_def lcp_has_processed_def
                lcp_has_processed_def)

lemma apply_noop_skips_tombstone_when_processed:
  assumes "lcp_has_processed (nes_lcp st) (noop_seq_no op)"
    and "noop_seq_no op ≤ lcp_max_seq_no (nes_lcp st)"
  shows "nes_lucene_tombstones (apply_noop_to_lucene op st) =
           nes_lucene_tombstones st"
  using assms
  by (simp add: apply_noop_to_lucene_def Let_def lcp_has_processed_def
                lcp_has_processed_def)

lemma translog_append_noop_skipped_from_translog:
  assumes "origin_is_from_translog (noop_origin op)"
  shows "fst (translog_append_noop op st) = None"
    and "snd (translog_append_noop op st) = st"
  using assms by (simp_all add: translog_append_noop_def)

lemma translog_append_noop_records_when_not_from_translog:
  assumes "¬ origin_is_from_translog (noop_origin op)"
  shows "fst (translog_append_noop op st) ≠ None"
    and "noop_seq_no op ∈ nes_translog_noops (snd (translog_append_noop op st))"
  using assms
  by (simp_all add: translog_append_noop_def Let_def split_beta)

lemma inner_noop_marks_processed:
  "lcp_has_processed (nes_lcp (inner_noop op st)) (noop_seq_no op)"
proof -
  let ?st1 = "apply_noop_to_lucene op st"
  let ?loc = "fst (translog_append_noop op ?st1)"
  let ?st2 = "snd (translog_append_noop op ?st1)"
  have marked:
    "lcp_has_processed
       (lcp_mark_processed (noop_seq_no op) (nes_lcp ?st2))
       (noop_seq_no op)"
    by (rule lcp_mark_processed_records_or_below)
  show ?thesis
  proof (cases ?loc)
    case None
    then show ?thesis
      using marked
      by (simp add: inner_noop_def Let_def split_beta lcp_has_processed_def
                    lcp_mark_persisted_def)
  next
    case (Some location)
    then show ?thesis
      using marked
      by (simp add: inner_noop_def Let_def split_beta)
  qed
qed

lemma inner_noop_from_translog_no_translog_location:
  assumes "origin_is_from_translog (noop_origin op)"
  shows "fst (translog_append_noop op (apply_noop_to_lucene op st)) = None"
  using assms by (simp add: translog_append_noop_def)

lemma fill_gaps_noop_count:
  "fst (fill_seq_no_gaps_noops primary_term reason st) =
     (if lcp_processed_checkpoint (nes_lcp st) < lcp_max_seq_no (nes_lcp st)
      then nat (lcp_max_seq_no (nes_lcp st) - lcp_processed_checkpoint (nes_lcp st))
      else 0)"
  by (simp add: fill_seq_no_gaps_noops_def Let_def)

lemma sync_after_noops_persists_to_max:
  "lcp_persisted_checkpoint (nes_lcp (sync_translog_after_noops st))
     ≥ lcp_persisted_checkpoint (nes_lcp st)"
  by (simp add: sync_translog_after_noops_def lcp_mark_persisted_def)

end
