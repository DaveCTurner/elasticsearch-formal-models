theory Primary_Promotion
  imports Local_Checkpoint_Tracker Cluster_State
begin

section \<open>Primary promotion shell\<close>

text \<open>
  Happy-path shell for primary promotion (pin promotion / \<^verbatim>\<open>fillSeqNoGaps\<close> /
  \<^verbatim>\<open>PrimaryReplicaSyncer\<close>). Fault expansions belong to M21. Alphabet: term bump
  via cluster-state RMW, gap fill to advance local checkpoint, resync record.
\<close>

datatype promotion_phase =
    Promotion_idle
  | Promotion_term_bumped
  | Promotion_gaps_filled
  | Promotion_resync_done

record primary_promotion_state =
  pps_phase :: promotion_phase
  pps_primary_term :: primary_term
  pps_lcp :: local_checkpoint_tracker
  pps_cluster :: cluster_state_register
  pps_resync_pending :: bool

definition primary_promotion_initial ::
  "primary_term \<Rightarrow> cluster_state \<Rightarrow> primary_promotion_state"
  where
  "primary_promotion_initial term initial_cs =
     \<lparr>
       pps_phase          = Promotion_idle,
       pps_primary_term   = term,
       pps_lcp            = lcp_initial,
       pps_cluster        = \<lparr>cluster_state_value = initial_cs\<rparr>,
       pps_resync_pending = False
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

definition fill_seq_no_gaps ::
  "seq_no \<Rightarrow> primary_promotion_state \<Rightarrow> primary_promotion_state"
  where
  "fill_seq_no_gaps up_to st =
     (if pps_phase st \<noteq> Promotion_term_bumped then st
      else
        let lcp0 = pps_lcp st;
            lcp1 = lcp0\<lparr>lcp_max_seq_no := max (lcp_max_seq_no lcp0) up_to\<rparr>;
            lcp2 = (if lcp_processed_checkpoint lcp1 < up_to
                    then lcp1\<lparr>lcp_processed_checkpoint := up_to\<rparr>
                    else lcp1)
        in st\<lparr>pps_phase := Promotion_gaps_filled, pps_lcp := lcp2\<rparr>)"

definition complete_primary_replica_sync ::
  "primary_promotion_state \<Rightarrow> primary_promotion_state"
  where
  "complete_primary_replica_sync st =
     (if pps_phase st \<noteq> Promotion_gaps_filled then st
      else st\<lparr>pps_phase := Promotion_resync_done, pps_resync_pending := False\<rparr>)"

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

lemma fill_gaps_after_term_bump:
  assumes "pps_phase st = Promotion_term_bumped"
  shows "pps_phase (fill_seq_no_gaps up_to st) = Promotion_gaps_filled"
  using assms by (simp add: fill_seq_no_gaps_def Let_def)

lemma fill_gaps_sets_processed_to_up_to:
  assumes "pps_phase st = Promotion_term_bumped"
    and "lcp_processed_checkpoint (pps_lcp st) \<le> up_to"
  shows "lcp_processed_checkpoint (pps_lcp (fill_seq_no_gaps up_to st)) = up_to"
  using assms by (simp add: fill_seq_no_gaps_def Let_def)

lemma sync_completes_after_gaps:
  assumes "pps_phase st = Promotion_gaps_filled"
  shows "pps_phase (complete_primary_replica_sync st) = Promotion_resync_done"
    and "\<not> pps_resync_pending (complete_primary_replica_sync st)"
  using assms by (simp_all add: complete_primary_replica_sync_def)

lemma promotion_order_term_then_gaps_then_sync:
  assumes "pps_phase st = Promotion_idle"
    and "cluster_state_rmw_allowed
             (cluster_state_value (pps_cluster st))
             modify_step
             (Cluster_state_success new_state)"
  shows "pps_phase
           (complete_primary_replica_sync
              (fill_seq_no_gaps up_to
                 (bump_primary_term modify_step (Cluster_state_success new_state) st))) =
         Promotion_resync_done"
  using assms
  by (simp add: bump_primary_term_def fill_seq_no_gaps_def
                complete_primary_replica_sync_def Let_def)

end
