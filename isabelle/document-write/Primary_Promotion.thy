theory Primary_Promotion
  imports Local_Checkpoint_Tracker Cluster_State Engine_NoOp
begin

section \<open>Primary promotion\<close>

text \<open>
  Primary promotion (pin promotion / \<^verbatim>\<open>fillSeqNoGaps\<close> /
  \<^verbatim>\<open>PrimaryReplicaSyncer\<close>). Alphabet: term bump via cluster-state RMW
  (success or failed/thrown), gap fill via successive NoOps to
  \<^verbatim>\<open>maxSeqNo\<close> then sync/persist (M28), PrimaryReplicaSyncer op stream
  (M29). Failed/thrown cluster-state outcomes leave the promotion state
  unchanged (M21). M54: Lucene+translog+LCP NoOp lives in
  \<^theory_text>\<open>Engine_NoOp\<close> (\<^verbatim>\<open>inner_noop\<close> / \<^verbatim>\<open>fill_seq_no_gaps_noops\<close>); this
  alphabet keeps LCP-shaped gap steps for System until M70 composition.
\<close>

datatype promotion_phase =
    Promotion_idle
  | Promotion_term_bumped
  | Promotion_gaps_filled
  | Promotion_resyncing
  | Promotion_resync_done

record primary_promotion_state =
  pps_phase :: promotion_phase
  pps_primary_term :: primary_term
  pps_lcp :: local_checkpoint_tracker
  pps_cluster :: cluster_state_register
  pps_resync_pending :: bool
  pps_resync_remaining :: "seq_no list"
  pps_resync_in_flight :: "seq_no set"
  pps_resync_acked :: "seq_no set"

definition primary_promotion_initial ::
  "primary_term \<Rightarrow> cluster_state \<Rightarrow> primary_promotion_state"
  where
  "primary_promotion_initial term initial_cs =
     \<lparr>
       pps_phase            = Promotion_idle,
       pps_primary_term     = term,
       pps_lcp              = lcp_initial,
       pps_cluster          = \<lparr>cluster_state_value = initial_cs\<rparr>,
       pps_resync_pending   = False,
       pps_resync_remaining = [],
       pps_resync_in_flight = {},
       pps_resync_acked     = {}
     \<rparr>"

definition bump_primary_term ::
  "cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow> primary_promotion_state \<Rightarrow>
     primary_promotion_state"
  where
  "bump_primary_term modify_step outcome st =
     (if pps_phase st \<noteq> Promotion_idle then st
      else if outcome = Cluster_state_failed \<or> outcome = Cluster_state_thrown then st
      else if \<not> cluster_state_rmw_allowed (cluster_state_value (pps_cluster st)) modify_step outcome
           then st
      else st\<lparr>
        pps_phase          := Promotion_term_bumped,
        pps_primary_term   := Suc (pps_primary_term st),
        pps_cluster        := pps_cluster st\<lparr>cluster_state_value :=
                 apply_cluster_state_rmw (cluster_state_value (pps_cluster st)) modify_step outcome\<rparr>,
        pps_resync_pending := True
      \<rparr>)"

subsection \<open>fillSeqNoGaps fidelity (M28)\<close>

text \<open>
  Java \<^verbatim>\<open>InternalEngine.fillSeqNoGaps\<close>: for each seqno from
  \<open>processed + 1\<close> through \<open>maxSeqNo\<close>, issue a primary-origin NoOp that
  advances the processed checkpoint, then sync the translog so persisted
  reaches \<open>maxSeqNo\<close>. Max is not raised by the fill itself.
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

definition promotion_gap_noop_step ::
  "primary_promotion_state \<Rightarrow> primary_promotion_state"
  where
  "promotion_gap_noop_step st =
     (if pps_phase st \<noteq> Promotion_term_bumped then st
      else if \<not> (lcp_processed_checkpoint (pps_lcp st) < lcp_max_seq_no (pps_lcp st))
           then st
      else
        st\<lparr>pps_lcp :=
             lcp_mark_processed
               (lcp_processed_checkpoint (pps_lcp st) + 1)
               (pps_lcp st)\<rparr>)"

definition promotion_finish_gap_fill ::
  "primary_promotion_state \<Rightarrow> primary_promotion_state"
  where
  "promotion_finish_gap_fill st =
     (if pps_phase st \<noteq> Promotion_term_bumped then st
      else if lcp_processed_checkpoint (pps_lcp st) \<noteq> lcp_max_seq_no (pps_lcp st)
           then st
      else
        let lcp = lcp_mark_persisted
                    (lcp_max_seq_no (pps_lcp st)) (pps_lcp st)
        in st\<lparr>pps_phase := Promotion_gaps_filled, pps_lcp := lcp\<rparr>)"

definition fill_seq_no_gaps ::
  "primary_promotion_state \<Rightarrow> primary_promotion_state"
  where
  "fill_seq_no_gaps st =
     (if pps_phase st \<noteq> Promotion_term_bumped then st
      else
        st\<lparr>
          pps_phase := Promotion_gaps_filled,
          pps_lcp   := (let lcp1 = snd (lcp_apply_gap_noops (pps_lcp st))
                        in lcp_mark_persisted (lcp_max_seq_no lcp1) lcp1)
        \<rparr>)"

text \<open>
  Single NoOp alphabet step \<^const>\<open>promotion_gap_noop_step\<close> is one iteration of
  the Java for-loop. Composite \<^const>\<open>fill_seq_no_gaps\<close> matches repeating that
  until processed equals max, then syncing persisted via
  \<^const>\<open>promotion_finish_gap_fill\<close>.
\<close>

subsection \<open>PrimaryReplicaSyncer stream (M29)\<close>

text \<open>
  Java \<^verbatim>\<open>PrimaryReplicaSyncer.resync\<close>: snapshot ops from
  \<open>lastKnownGlobalCheckpoint + 1\<close> through max, send in batches
  (\<^verbatim>\<open>ResyncReplicationRequest\<close>), await replica responses, then complete.
  We model the stream as remaining / in-flight / acked seqno sets.
\<close>

definition seqnos_from_to :: "seq_no \<Rightarrow> seq_no \<Rightarrow> seq_no list" where
  "seqnos_from_to lo hi =
     (if lo \<le> hi then map (\<lambda>i. lo + int i) [0..<Suc (nat (hi - lo))] else [])"

definition start_primary_replica_sync ::
  "seq_no \<Rightarrow> primary_promotion_state \<Rightarrow> primary_promotion_state"
  where
  "start_primary_replica_sync starting_seq_no st =
     (if pps_phase st \<noteq> Promotion_gaps_filled \<or> \<not> pps_resync_pending st then st
      else
        let max_sn = lcp_max_seq_no (pps_lcp st)
        in st\<lparr>
          pps_phase            := Promotion_resyncing,
          pps_resync_remaining := seqnos_from_to starting_seq_no max_sn,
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
      else
        st\<lparr>pps_phase := Promotion_resync_done, pps_resync_pending := False\<rparr>)"

lemma bump_requires_idle:
  assumes "pps_phase st \<noteq> Promotion_idle"
  shows "bump_primary_term modify_step outcome st = st"
  using assms by (simp add: bump_primary_term_def)

lemma successful_bump_advances_term:
  assumes "pps_phase st = Promotion_idle"
    and "cluster_state_rmw_allowed
             (cluster_state_value (pps_cluster st))
             modify_step
             (Cluster_state_success new_state)"
  shows "pps_primary_term
           (bump_primary_term modify_step (Cluster_state_success new_state) st) =
         Suc (pps_primary_term st)"
    and "pps_phase
           (bump_primary_term modify_step (Cluster_state_success new_state) st) =
         Promotion_term_bumped"
    and "pps_resync_pending
           (bump_primary_term modify_step (Cluster_state_success new_state) st)"
  using assms by (simp_all add: bump_primary_term_def)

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

lemma fill_gaps_after_term_bump:
  assumes "pps_phase st = Promotion_term_bumped"
  shows "pps_phase (fill_seq_no_gaps st) = Promotion_gaps_filled"
  using assms by (simp add: fill_seq_no_gaps_def)

lemma fill_gaps_closes_processed_to_max:
  assumes "pps_phase st = Promotion_term_bumped"
    and "lcp_well_formed (pps_lcp st)"
  shows "lcp_processed_checkpoint (pps_lcp (fill_seq_no_gaps st)) =
           lcp_max_seq_no (pps_lcp st)"
    and "lcp_max_seq_no (pps_lcp (fill_seq_no_gaps st)) =
           lcp_max_seq_no (pps_lcp st)"
    and "lcp_persisted_checkpoint (pps_lcp (fill_seq_no_gaps st)) =
           lcp_max_seq_no (pps_lcp st)"
  using assms
  by (auto simp: fill_seq_no_gaps_def lcp_apply_gap_noops_def
                 lcp_set_processed_checkpoint_def
                 lcp_mark_persisted_def lcp_well_formed_def Let_def)

lemma fill_gaps_noop_count:
  "fst (lcp_apply_gap_noops (pps_lcp st)) = gap_noop_count (pps_lcp st)"
  by (simp add: lcp_apply_gap_noops_count)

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

lemma gap_noop_step_reduces_count:
  assumes "pps_phase st = Promotion_term_bumped"
    and "lcp_processed_checkpoint (pps_lcp st) < lcp_max_seq_no (pps_lcp st)"
    and "lcp_processed_pending (pps_lcp st) = {}"
  shows "gap_noop_count (pps_lcp (promotion_gap_noop_step st)) =
           gap_noop_count (pps_lcp st) - 1"
proof -
  let ?p = "lcp_processed_checkpoint (pps_lcp st)"
  let ?m = "lcp_max_seq_no (pps_lcp st)"
  from assms have marked_cp:
    "lcp_processed_checkpoint
       (lcp_mark_processed (?p + 1) (pps_lcp st)) = ?p + 1"
    by (simp add: lcp_mark_next_empty_pending)
  from assms have marked_max:
    "lcp_max_seq_no (lcp_mark_processed (?p + 1) (pps_lcp st)) = ?m"
    by (simp add: lcp_mark_next_empty_pending)
  from assms marked_cp have step_cp:
    "lcp_processed_checkpoint (pps_lcp (promotion_gap_noop_step st)) = ?p + 1"
    by (simp add: promotion_gap_noop_step_def)
  from assms marked_max have step_max:
    "lcp_max_seq_no (pps_lcp (promotion_gap_noop_step st)) = ?m"
    by (simp add: promotion_gap_noop_step_def)
  show ?thesis
  proof (cases "?p + 1 < ?m")
    case True
    with step_cp step_max show ?thesis
      by (simp add: gap_noop_count_def nat_diff_distrib')
  next
    case False
    with assms have "?p + 1 = ?m" by auto
    with step_cp step_max show ?thesis
      by (simp add: gap_noop_count_def)
  qed
qed

lemma promotion_gap_noop_advances:
  assumes "pps_phase st = Promotion_term_bumped"
    and "lcp_processed_checkpoint (pps_lcp st) < lcp_max_seq_no (pps_lcp st)"
    and "lcp_processed_pending (pps_lcp st) = {}"
  shows "lcp_processed_checkpoint (pps_lcp (promotion_gap_noop_step st)) =
           lcp_processed_checkpoint (pps_lcp st) + 1"
    and "pps_phase (promotion_gap_noop_step st) = Promotion_term_bumped"
proof -
  let ?p = "lcp_processed_checkpoint (pps_lcp st)"
  from assms have
    "lcp_processed_checkpoint
       (lcp_mark_processed (?p + 1) (pps_lcp st)) = ?p + 1"
    by (simp add: lcp_mark_next_empty_pending)
  then show
    "lcp_processed_checkpoint (pps_lcp (promotion_gap_noop_step st)) =
       lcp_processed_checkpoint (pps_lcp st) + 1"
    and "pps_phase (promotion_gap_noop_step st) = Promotion_term_bumped"
    using assms by (simp_all add: promotion_gap_noop_step_def)
qed

lemma promotion_finish_gap_fill_phase:
  assumes "pps_phase st = Promotion_term_bumped"
    and "lcp_processed_checkpoint (pps_lcp st) = lcp_max_seq_no (pps_lcp st)"
  shows "pps_phase (promotion_finish_gap_fill st) = Promotion_gaps_filled"
  using assms by (simp add: promotion_finish_gap_fill_def Let_def)

lemma start_resync_after_gaps:
  assumes "pps_phase st = Promotion_gaps_filled"
    and "pps_resync_pending st"
  shows "pps_phase (start_primary_replica_sync starting st) = Promotion_resyncing"
    and "pps_resync_remaining (start_primary_replica_sync starting st) =
           seqnos_from_to starting (lcp_max_seq_no (pps_lcp st))"
  using assms by (simp_all add: start_primary_replica_sync_def Let_def)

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
    and "\<not> pps_resync_pending (complete_primary_replica_sync st)"
  using assms by (simp_all add: complete_primary_replica_sync_def)

lemma complete_resync_blocked_while_pending:
  assumes "pps_phase st = Promotion_resyncing"
    and "pps_resync_remaining st \<noteq> [] \<or> pps_resync_in_flight st \<noteq> {}"
  shows "complete_primary_replica_sync st = st"
  using assms by (auto simp: complete_primary_replica_sync_def)

lemma promotion_order_term_gaps_resync:
  assumes "pps_phase st = Promotion_idle"
    and "pps_resync_remaining st = []"
    and "pps_resync_in_flight st = {}"
    and "cluster_state_rmw_allowed
             (cluster_state_value (pps_cluster st))
             modify_step
             (Cluster_state_success new_state)"
    and "starting > lcp_max_seq_no (pps_lcp st)"
  shows "pps_phase
           (complete_primary_replica_sync
              (start_primary_replica_sync starting
                 (fill_seq_no_gaps
                    (bump_primary_term modify_step (Cluster_state_success new_state) st)))) =
         Promotion_resync_done"
  using assms
  by (simp add: bump_primary_term_def fill_seq_no_gaps_def
                start_primary_replica_sync_def complete_primary_replica_sync_def
                seqnos_from_to_def lcp_apply_gap_noops_def
                lcp_set_processed_checkpoint_def lcp_mark_persisted_def Let_def)

subsection \<open>Faults (failed / thrown cluster-state updates)\<close>

lemma bump_failed_leaves_state:
  assumes "pps_phase st = Promotion_idle"
  shows "bump_primary_term modify_step Cluster_state_failed st = st"
  using assms by (simp add: bump_primary_term_def)

lemma bump_thrown_leaves_state:
  assumes "pps_phase st = Promotion_idle"
  shows "bump_primary_term modify_step Cluster_state_thrown st = st"
  using assms by (simp add: bump_primary_term_def)

lemma bump_failed_preserves_term:
  "pps_primary_term (bump_primary_term modify_step Cluster_state_failed st) =
     pps_primary_term st"
  by (cases "pps_phase st = Promotion_idle")
     (simp_all add: bump_primary_term_def)

lemma bump_thrown_preserves_cluster_register:
  "pps_cluster (bump_primary_term modify_step Cluster_state_thrown st) =
     pps_cluster st"
  by (cases "pps_phase st = Promotion_idle")
     (simp_all add: bump_primary_term_def)

end
