theory Primary_Promotion
  imports Local_Checkpoint_Tracker Cluster_State Engine_NoOp
begin

section \<open>Primary promotion\<close>

text \<open>
  Primary promotion (pin \<^verbatim>\<open>IndexShard.updateShardState\<close> for a copy that
  becomes primary with a newer term, \<^verbatim>\<open>fillSeqNoGaps\<close>,
  \<^verbatim>\<open>PrimaryReplicaSyncer\<close>). M94: the term bump, \<^verbatim>\<open>activatePrimaryMode\<close>
  and the gap fill act on the shard's own terms, tracker and engine in System.
  This theory keeps the promotion's phase, its target term and the resync
  stream (M29), and the gap fill as a function on the engine's checkpoint
  tracker (M28). M54: Lucene+translog+LCP NoOps live in
  \<^theory_text>\<open>Engine_NoOp\<close>.
\<close>

datatype promotion_phase =
    Promotion_idle
  | Promotion_resyncing
  | Promotion_resync_done

record primary_promotion_state =
  pps_phase :: promotion_phase
  pps_primary_term :: primary_term
  pps_resync_remaining :: "seq_no list"
  pps_resync_in_flight :: "seq_no set"
  pps_resync_acked :: "seq_no set"

definition primary_promotion_initial :: "primary_term \<Rightarrow> primary_promotion_state" where
  "primary_promotion_initial term =
     \<lparr>
       pps_phase            = Promotion_idle,
       pps_primary_term     = term,
       pps_resync_remaining = [],
       pps_resync_in_flight = {},
       pps_resync_acked     = {}
     \<rparr>"

subsection \<open>fillSeqNoGaps fidelity (M28)\<close>

text \<open>
  Java \<^verbatim>\<open>InternalEngine.fillSeqNoGaps\<close>: for each seqno from
  \<open>processed + 1\<close> through \<^verbatim>\<open>maxSeqNo\<close>, leap-frogging seqnos already
  processed, issue a primary-origin NoOp, then sync the translog so persisted
  reaches \<^verbatim>\<open>maxSeqNo\<close>. Max is not raised by the fill itself. The fill runs
  under the operation block, so System applies its end result in one step;
  the NoOps' Lucene and translog entries are FIDELITY_GAPS B8.
\<close>

definition gap_noop_count :: "local_checkpoint_tracker \<Rightarrow> nat" where
  "gap_noop_count tracker =
     (if lcp_processed_checkpoint tracker < lcp_max_seq_no tracker
      then nat (lcp_max_seq_no tracker - lcp_processed_checkpoint tracker)
      else 0)"

definition lcp_apply_gap_noops ::
  "local_checkpoint_tracker \<Rightarrow> nat \<times> local_checkpoint_tracker"
  where
  "lcp_apply_gap_noops tracker =
     (gap_noop_count tracker,
      (if lcp_processed_checkpoint tracker < lcp_max_seq_no tracker
       then lcp_set_processed_checkpoint (lcp_max_seq_no tracker) tracker
       else tracker))"

definition fill_seq_no_gaps_lcp ::
  "local_checkpoint_tracker \<Rightarrow> local_checkpoint_tracker"
  where
  "fill_seq_no_gaps_lcp tracker =
     (let lcp1 = snd (lcp_apply_gap_noops tracker)
      in lcp_mark_persisted (lcp_max_seq_no lcp1) lcp1)"

lemma lcp_apply_gap_noops_count:
  "fst (lcp_apply_gap_noops tracker) = gap_noop_count tracker"
  by (simp add: lcp_apply_gap_noops_def)

lemma lcp_apply_gap_noops_closes:
  assumes "lcp_well_formed tracker"
  shows "lcp_processed_checkpoint (snd (lcp_apply_gap_noops tracker)) =
           lcp_max_seq_no tracker"
    and "lcp_max_seq_no (snd (lcp_apply_gap_noops tracker)) =
           lcp_max_seq_no tracker"
    and "lcp_well_formed (snd (lcp_apply_gap_noops tracker))"
  using assms
  by (auto simp: lcp_apply_gap_noops_def lcp_set_processed_checkpoint_def
                 lcp_well_formed_def)

lemma fill_seq_no_gaps_lcp_max [simp]:
  "lcp_max_seq_no (fill_seq_no_gaps_lcp tracker) = lcp_max_seq_no tracker"
  by (simp add: fill_seq_no_gaps_lcp_def lcp_apply_gap_noops_def
                lcp_set_processed_checkpoint_def lcp_mark_persisted_def Let_def)

lemma fill_seq_no_gaps_lcp_closes:
  assumes "lcp_well_formed tracker"
  shows "lcp_processed_checkpoint (fill_seq_no_gaps_lcp tracker) =
           lcp_max_seq_no tracker"
    and "lcp_persisted_checkpoint (fill_seq_no_gaps_lcp tracker) =
           lcp_max_seq_no tracker"
    and "lcp_processed_pending (fill_seq_no_gaps_lcp tracker) = {}"
  using assms
  by (auto simp: fill_seq_no_gaps_lcp_def lcp_apply_gap_noops_def
                 lcp_set_processed_checkpoint_def lcp_mark_persisted_def
                 lcp_well_formed_def Let_def)

text \<open>
  One NoOp of the Java loop marks the seqno just above the processed
  checkpoint; with nothing pending, the checkpoint moves up by one.
\<close>

lemma lcp_mark_next_empty_pending:
  assumes "lcp_processed_pending tracker = {}"
    and "seq_no = lcp_processed_checkpoint tracker + 1"
  shows "lcp_processed_checkpoint (lcp_mark_processed seq_no tracker) = seq_no"
    and "lcp_max_seq_no (lcp_mark_processed seq_no tracker) =
           max (lcp_max_seq_no tracker) seq_no"
    and "lcp_processed_pending (lcp_mark_processed seq_no tracker) = {}"
  using assms
  by (simp_all add: lcp_mark_processed_def Let_def split_beta
                    advance_processed_checkpoint_def card_insert_if)

subsection \<open>PrimaryReplicaSyncer stream (M29)\<close>

text \<open>
  Java \<^verbatim>\<open>PrimaryReplicaSyncer.resync\<close>: snapshot ops from
  \<open>lastKnownGlobalCheckpoint + 1\<close> through max, send in batches
  (\<^verbatim>\<open>ResyncReplicationRequest\<close>), await replica responses, then complete.
  We model the stream as remaining / in-flight / acked seqno sets; the replica
  side is FIDELITY_GAPS B10.
\<close>

definition seqnos_from_to :: "seq_no \<Rightarrow> seq_no \<Rightarrow> seq_no list" where
  "seqnos_from_to lo hi =
     (if lo \<le> hi then map (\<lambda>i. lo + int i) [0..<Suc (nat (hi - lo))] else [])"

definition start_primary_replica_sync ::
  "seq_no \<Rightarrow> seq_no \<Rightarrow> primary_promotion_state \<Rightarrow> primary_promotion_state"
  where
  "start_primary_replica_sync starting_seq_no max_seq_no st =
     (if pps_phase st \<noteq> Promotion_idle then st
      else st\<lparr>
        pps_phase            := Promotion_resyncing,
        pps_resync_remaining := seqnos_from_to starting_seq_no max_seq_no,
        pps_resync_in_flight := {},
        pps_resync_acked     := {}
      \<rparr>)"

definition resync_send_one ::
  "primary_promotion_state \<Rightarrow> primary_promotion_state"
  where
  "resync_send_one st =
     (if pps_phase st \<noteq> Promotion_resyncing then st
      else case pps_resync_remaining st of
             [] \<Rightarrow> st
           | sn # rest \<Rightarrow>
               st\<lparr>
                 pps_resync_remaining := rest,
                 pps_resync_in_flight := insert sn (pps_resync_in_flight st)
               \<rparr>)"

definition resync_ack_one ::
  "seq_no \<Rightarrow> primary_promotion_state \<Rightarrow> primary_promotion_state"
  where
  "resync_ack_one sn st =
     (if pps_phase st \<noteq> Promotion_resyncing then st
      else if sn \<notin> pps_resync_in_flight st then st
      else
        st\<lparr>
          pps_resync_in_flight := pps_resync_in_flight st - {sn},
          pps_resync_acked     := insert sn (pps_resync_acked st)
        \<rparr>)"

definition complete_primary_replica_sync ::
  "primary_promotion_state \<Rightarrow> primary_promotion_state"
  where
  "complete_primary_replica_sync st =
     (if pps_phase st \<noteq> Promotion_resyncing then st
      else if pps_resync_remaining st \<noteq> [] \<or> pps_resync_in_flight st \<noteq> {}
           then st
      else st\<lparr>pps_phase := Promotion_resync_done\<rparr>)"

lemma start_resync_from_idle:
  assumes "pps_phase st = Promotion_idle"
  shows "pps_phase (start_primary_replica_sync starting max_sn st) = Promotion_resyncing"
    and "pps_resync_remaining (start_primary_replica_sync starting max_sn st) =
           seqnos_from_to starting max_sn"
    and "pps_primary_term (start_primary_replica_sync starting max_sn st) =
           pps_primary_term st"
  using assms by (simp_all add: start_primary_replica_sync_def)

lemma resync_send_moves_to_in_flight:
  assumes "pps_phase st = Promotion_resyncing"
    and "pps_resync_remaining st = sn # rest"
  shows "pps_resync_remaining (resync_send_one st) = rest"
    and "sn \<in> pps_resync_in_flight (resync_send_one st)"
  using assms by (simp_all add: resync_send_one_def)

lemma resync_ack_moves_to_acked:
  assumes "pps_phase st = Promotion_resyncing"
    and "sn \<in> pps_resync_in_flight st"
  shows "sn \<notin> pps_resync_in_flight (resync_ack_one sn st)"
    and "sn \<in> pps_resync_acked (resync_ack_one sn st)"
  using assms by (simp_all add: resync_ack_one_def)

lemma resync_ack_requires_in_flight:
  assumes "pps_phase st = Promotion_resyncing"
    and "sn \<notin> pps_resync_in_flight st"
  shows "resync_ack_one sn st = st"
  using assms by (simp add: resync_ack_one_def)

lemma complete_resync_when_drained:
  assumes "pps_phase st = Promotion_resyncing"
    and "pps_resync_remaining st = []"
    and "pps_resync_in_flight st = {}"
  shows "pps_phase (complete_primary_replica_sync st) = Promotion_resync_done"
  using assms by (simp add: complete_primary_replica_sync_def)

lemma complete_resync_blocked_while_pending:
  assumes "pps_phase st = Promotion_resyncing"
    and "pps_resync_remaining st \<noteq> [] \<or> pps_resync_in_flight st \<noteq> {}"
  shows "complete_primary_replica_sync st = st"
  using assms by (auto simp: complete_primary_replica_sync_def)

lemma promotion_order_resync_complete:
  assumes "pps_phase st = Promotion_idle"
    and "starting > max_sn"
  shows "pps_phase
           (complete_primary_replica_sync
              (start_primary_replica_sync starting max_sn st)) =
         Promotion_resync_done"
  using assms
  by (simp add: start_primary_replica_sync_def complete_primary_replica_sync_def
                seqnos_from_to_def)

end
