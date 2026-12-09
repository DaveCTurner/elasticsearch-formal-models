theory Recovery
  imports Lucene Translog Local_Checkpoint_Tracker Refresh_Listeners
begin

section \<open>Recovery shell\<close>

text \<open>
  Recovery (pin \<^verbatim>\<open>RecoverySourceHandler\<close> / \<^verbatim>\<open>RecoveryTarget\<close> /
  \<^verbatim>\<open>recoverFromTranslog\<close>). Uses Lucene disk-copy then translog replay.
  Abort before post-recovery leaves listeners disabled (M22).
\<close>

datatype recovery_phase =
    Recovery_idle
  | Recovery_files_copied
  | Recovery_translog_replayed
  | Recovery_post_recovery
  | Recovery_failed

record recovery_state =
  rec_phase :: recovery_phase
  rec_source_lucene :: lucene_store
  rec_target_lucene :: lucene_store
  rec_translog :: translog
  rec_lcp :: local_checkpoint_tracker
  rec_listeners :: refresh_listeners_state

definition recovery_initial ::
  "lucene_store \<Rightarrow> translog \<Rightarrow> recovery_state"
  where
  "recovery_initial source_lucene tr =
     \<lparr>
       rec_phase         = Recovery_idle,
       rec_source_lucene = source_lucene,
       rec_target_lucene = lucene_initial,
       rec_translog      = tr,
       rec_lcp           = lcp_initial,
       rec_listeners     = refresh_listeners_initial
     \<rparr>"

definition recovery_copy_files :: "recovery_state \<Rightarrow> recovery_state" where
  "recovery_copy_files st =
     (if rec_phase st \<noteq> Recovery_idle then st
      else st\<lparr>
        rec_phase         := Recovery_files_copied,
        rec_target_lucene := lucene_disk_copy (rec_source_lucene st)
      \<rparr>)"

definition recovery_replay_translog ::
  "seq_no \<Rightarrow> recovery_state \<Rightarrow> recovery_state"
  where
  "recovery_replay_translog up_to st =
     (if rec_phase st \<noteq> Recovery_files_copied then st
      else
        let lcp0 = rec_lcp st;
            lcp1 = lcp0\<lparr>lcp_max_seq_no := max (lcp_max_seq_no lcp0) up_to\<rparr>;
            lcp2 = (if lcp_processed_checkpoint lcp1 < up_to
                    then lcp1\<lparr>lcp_processed_checkpoint := up_to\<rparr>
                    else lcp1)
        in st\<lparr>rec_phase := Recovery_translog_replayed, rec_lcp := lcp2\<rparr>)"

definition recovery_post_recovery :: "recovery_state \<Rightarrow> recovery_state" where
  "recovery_post_recovery st =
     (if rec_phase st \<noteq> Recovery_translog_replayed then st
      else st\<lparr>
        rec_phase     := Recovery_post_recovery,
        rec_listeners := enable_refresh_listeners (rec_listeners st)
      \<rparr>)"

lemma recovery_copy_uses_disk_copy:
  assumes "rec_phase st = Recovery_idle"
  shows "rec_target_lucene (recovery_copy_files st) =
           lucene_disk_copy (rec_source_lucene st)"
    and "rec_phase (recovery_copy_files st) = Recovery_files_copied"
  using assms by (simp_all add: recovery_copy_files_def)

lemma recovery_replay_after_copy:
  assumes "rec_phase st = Recovery_files_copied"
  shows "rec_phase (recovery_replay_translog up_to st) = Recovery_translog_replayed"
  using assms by (simp add: recovery_replay_translog_def Let_def)

lemma recovery_post_enables_listeners:
  assumes "rec_phase st = Recovery_translog_replayed"
  shows "rec_phase (recovery_post_recovery st) = Recovery_post_recovery"
    and "rls_allowed (rec_listeners (recovery_post_recovery st))"
  using assms
  by (simp_all add: recovery_post_recovery_def enable_refresh_listeners_def)

lemma recovery_order_copy_replay_post:
  assumes "rec_phase st = Recovery_idle"
  shows "rec_phase
           (recovery_post_recovery
              (recovery_replay_translog up_to (recovery_copy_files st))) =
         Recovery_post_recovery"
  using assms
  by (simp add: recovery_copy_files_def recovery_replay_translog_def
                recovery_post_recovery_def Let_def)

subsection \<open>Faults (abort / out-of-phase)\<close>

definition recovery_fail :: "recovery_state \<Rightarrow> recovery_state" where
  "recovery_fail st =
     (if rec_phase st = Recovery_post_recovery \<or> rec_phase st = Recovery_failed
      then st
      else st\<lparr>rec_phase := Recovery_failed\<rparr>)"

lemma recovery_copy_out_of_phase:
  assumes "rec_phase st \<noteq> Recovery_idle"
  shows "recovery_copy_files st = st"
  using assms by (simp add: recovery_copy_files_def)

lemma recovery_replay_out_of_phase:
  assumes "rec_phase st \<noteq> Recovery_files_copied"
  shows "recovery_replay_translog up_to st = st"
  using assms by (simp add: recovery_replay_translog_def)

lemma recovery_post_out_of_phase:
  assumes "rec_phase st \<noteq> Recovery_translog_replayed"
  shows "recovery_post_recovery st = st"
  using assms by (simp add: recovery_post_recovery_def)

lemma recovery_fail_before_post:
  assumes "rec_phase st \<noteq> Recovery_post_recovery"
    and "rec_phase st \<noteq> Recovery_failed"
  shows "rec_phase (recovery_fail st) = Recovery_failed"
    and "rec_listeners (recovery_fail st) = rec_listeners st"
  using assms by (simp_all add: recovery_fail_def)

lemma recovery_fail_preserves_post:
  assumes "rec_phase st = Recovery_post_recovery"
  shows "recovery_fail st = st"
  using assms by (simp add: recovery_fail_def)

lemma recovery_fail_idempotent:
  assumes "rec_phase st = Recovery_failed"
  shows "recovery_fail st = st"
  using assms by (simp add: recovery_fail_def)

lemma copy_replay_keep_listeners_disabled:
  assumes "\<not> rls_allowed (rec_listeners st)"
    and "rec_phase st = Recovery_idle"
  shows "\<not> rls_allowed
           (rec_listeners
              (recovery_replay_translog up_to (recovery_copy_files st)))"
  using assms
  by (simp add: recovery_copy_files_def recovery_replay_translog_def Let_def)

lemma fail_after_copy_keeps_listeners_disabled:
  assumes "\<not> rls_allowed (rec_listeners st)"
    and "rec_phase st = Recovery_idle"
  shows "\<not> rls_allowed
           (rec_listeners (recovery_fail (recovery_copy_files st)))"
  using assms by (simp add: recovery_copy_files_def recovery_fail_def)

lemma fail_after_replay_keeps_listeners_disabled:
  assumes "\<not> rls_allowed (rec_listeners st)"
    and "rec_phase st = Recovery_idle"
  shows "\<not> rls_allowed
           (rec_listeners
              (recovery_fail
                 (recovery_replay_translog up_to (recovery_copy_files st))))"
  using assms
  by (simp add: recovery_copy_files_def recovery_replay_translog_def
                recovery_fail_def Let_def)

end

