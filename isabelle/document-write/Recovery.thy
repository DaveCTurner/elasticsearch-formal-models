theory Recovery
  imports Lucene Translog Local_Checkpoint_Tracker Refresh_Listeners Replica_Apply
    Safe_Commit
begin

section \<open>Recovery\<close>

text \<open>
  Recovery (pin \<^verbatim>\<open>RecoverySourceHandler\<close> / \<^verbatim>\<open>RecoveryTarget\<close> /
  \<^verbatim>\<open>recoverFromTranslog\<close>). Peer-recovery file phase (M30) prepares a file
  list and transfers files over a peer RPC alphabet before applying
  \<^const>\<open>lucene_disk_copy\<close>. Translog / finalize / postRecovery (M31) apply
  ops on the target via \<^const>\<open>replica_apply_step\<close>. Abort before
  post-recovery leaves listeners disabled (M22). M55: starting seqno from
  safe commit / GCP (\<^const>\<open>peer_recovery_starting_from_commits\<close>).
\<close>

typedecl recovery_file_id

datatype recovery_phase =
    Recovery_idle
  | Recovery_prepared
  | Recovery_transferring
  | Recovery_files_copied
  | Recovery_translog_ready
  | Recovery_translog_replayed
  | Recovery_post_recovery
  | Recovery_failed

record recovery_state =
  rec_phase :: recovery_phase
  rec_source_lucene :: lucene_store
  rec_target_lucene :: lucene_store
  rec_translog :: translog
  rec_lcp :: local_checkpoint_tracker
  rec_version_map :: live_version_map
  rec_listeners :: refresh_listeners_state
  rec_files_remaining :: "recovery_file_id list"
  rec_files_in_flight :: "recovery_file_id set"
  rec_files_received :: "recovery_file_id set"
  rec_ops_remaining :: "replica_operation list"
  rec_starting_seq_no :: seq_no

definition recovery_initial ::
  "lucene_store \<Rightarrow> translog \<Rightarrow> recovery_state"
  where
  "recovery_initial source_lucene tr =
     \<lparr>
       rec_phase           = Recovery_idle,
       rec_source_lucene   = source_lucene,
       rec_target_lucene   = lucene_initial,
       rec_translog        = tr,
       rec_lcp             = lcp_initial,
       rec_version_map     = lvm_initial,
       rec_listeners       = refresh_listeners_initial,
       rec_files_remaining = [],
       rec_files_in_flight = {},
       rec_files_received  = {},
       rec_ops_remaining   = [],
       rec_starting_seq_no = unassigned_seq_no
     \<rparr>"

subsection \<open>Peer-recovery file phase (M30)\<close>

text \<open>
  Java phase1: files-info exchange, then \<^verbatim>\<open>sendFiles\<close> /
  \<^verbatim>\<open>RecoveryFileChunkRequest\<close> over peer RPC, then clean/prepare for
  translog. File payloads stay abstract (no Lucene segments).
\<close>

definition recovery_prepare_files ::
  "recovery_file_id list \<Rightarrow> recovery_state \<Rightarrow> recovery_state"
  where
  "recovery_prepare_files files st =
     (if rec_phase st \<noteq> Recovery_idle then st
      else st\<lparr>
        rec_phase           := Recovery_prepared,
        rec_files_remaining := files,
        rec_files_in_flight := {},
        rec_files_received  := {}
      \<rparr>)"

definition recovery_send_file :: "recovery_state \<Rightarrow> recovery_state" where
  "recovery_send_file st =
     (if rec_phase st = Recovery_prepared \<or> rec_phase st = Recovery_transferring
      then
        (case rec_files_remaining st of
           [] \<Rightarrow> st
         | f # rest \<Rightarrow>
             st\<lparr>
               rec_phase           := Recovery_transferring,
               rec_files_remaining := rest,
               rec_files_in_flight := insert f (rec_files_in_flight st)
             \<rparr>)
      else st)"

definition recovery_ack_file ::
  "recovery_file_id \<Rightarrow> recovery_state \<Rightarrow> recovery_state"
  where
  "recovery_ack_file f st =
     (if rec_phase st \<noteq> Recovery_transferring then st
      else if f \<notin> rec_files_in_flight st then st
      else
        st\<lparr>
          rec_files_in_flight := rec_files_in_flight st - {f},
          rec_files_received  := insert f (rec_files_received st)
        \<rparr>)"

definition recovery_complete_file_phase :: "recovery_state \<Rightarrow> recovery_state" where
  "recovery_complete_file_phase st =
     (if (rec_phase st = Recovery_prepared \<or> rec_phase st = Recovery_transferring)
         \<and> rec_files_remaining st = []
         \<and> rec_files_in_flight st = {}
      then st\<lparr>
        rec_phase         := Recovery_files_copied,
        rec_target_lucene := lucene_disk_copy (rec_source_lucene st)
      \<rparr>
      else st)"

definition recovery_copy_files ::
  "recovery_file_id list \<Rightarrow> recovery_state \<Rightarrow> recovery_state"
  where
  "recovery_copy_files files st =
     (if rec_phase st \<noteq> Recovery_idle then st
      else
        st\<lparr>
          rec_phase           := Recovery_files_copied,
          rec_target_lucene   := lucene_disk_copy (rec_source_lucene st),
          rec_files_remaining := [],
          rec_files_in_flight := {},
          rec_files_received  := set files
        \<rparr>)"

subsection \<open>Peer-recovery translog / finalize / post (M31)\<close>

text \<open>
  Java \<^verbatim>\<open>prepareTargetForTranslog\<close>, \<^verbatim>\<open>indexTranslogOperations\<close>,
  \<^verbatim>\<open>finalizeRecovery\<close>, \<^verbatim>\<open>postRecovery\<close>. Ops apply on the target with the
  replica-apply alphabet (not an LCP-only bump).
\<close>

definition recovery_bind_starting_seq_no ::
  "index_commit_list \<Rightarrow> seq_no \<Rightarrow> recovery_state \<Rightarrow> recovery_state"
  where
  "recovery_bind_starting_seq_no commits gcp st =
     st\<lparr>rec_starting_seq_no :=
          peer_recovery_starting_from_commits commits gcp\<rparr>"

definition recovery_prepare_translog ::
  "replica_operation list \<Rightarrow> recovery_state \<Rightarrow> recovery_state"
  where
  "recovery_prepare_translog ops st =
     (if rec_phase st \<noteq> Recovery_files_copied then st
      else st\<lparr>
        rec_phase         := Recovery_translog_ready,
        rec_ops_remaining := (if rec_starting_seq_no st = unassigned_seq_no then ops
                              else filter (\<lambda>op. ro_seq_no op \<ge> rec_starting_seq_no st) ops)
      \<rparr>)"

definition recovery_index_translog_op :: "recovery_state \<Rightarrow> recovery_state" where
  "recovery_index_translog_op st =
     (if rec_phase st \<noteq> Recovery_translog_ready then st
      else case rec_ops_remaining st of
             [] \<Rightarrow> st
           | op # rest \<Rightarrow>
               (let eng0 = \<lparr>
                 res_version_map       = rec_version_map st,
                 res_lcp               = rec_lcp st,
                 res_msu               = msu_initial,
                 res_global_checkpoint = -1,
                 res_lucene            = rec_target_lucene st
               \<rparr>;
                    eng1 = snd (replica_apply_step op eng0)
                in st\<lparr>
                  rec_ops_remaining := rest,
                  rec_version_map   := res_version_map eng1,
                  rec_lcp           := res_lcp eng1,
                  rec_target_lucene := res_lucene eng1
                \<rparr>))"

definition recovery_finalize :: "recovery_state \<Rightarrow> recovery_state" where
  "recovery_finalize st =
     (if rec_phase st = Recovery_translog_ready \<and> rec_ops_remaining st = []
      then st\<lparr>rec_phase := Recovery_translog_replayed\<rparr>
      else st)"

definition recovery_replay_translog ::
  "replica_operation list \<Rightarrow> recovery_state \<Rightarrow> recovery_state"
  where
  "recovery_replay_translog ops st =
     recovery_finalize (recovery_prepare_translog ops st)"

definition recovery_post_recovery :: "recovery_state \<Rightarrow> recovery_state" where
  "recovery_post_recovery st =
     (if rec_phase st \<noteq> Recovery_translog_replayed then st
      else st\<lparr>
        rec_phase     := Recovery_post_recovery,
        rec_listeners := enable_refresh_listeners (rec_listeners st)
      \<rparr>)"

lemma recovery_prepare_sets_files:
  assumes "rec_phase st = Recovery_idle"
  shows "rec_phase (recovery_prepare_files files st) = Recovery_prepared"
    and "rec_files_remaining (recovery_prepare_files files st) = files"
  using assms by (simp_all add: recovery_prepare_files_def)

lemma recovery_send_moves_in_flight:
  assumes "rec_phase st = Recovery_prepared \<or> rec_phase st = Recovery_transferring"
    and "rec_files_remaining st = f # rest"
  shows "rec_files_remaining (recovery_send_file st) = rest"
    and "f \<in> rec_files_in_flight (recovery_send_file st)"
    and "rec_phase (recovery_send_file st) = Recovery_transferring"
  using assms by (auto simp: recovery_send_file_def)

lemma recovery_ack_moves_received:
  assumes "rec_phase st = Recovery_transferring"
    and "f \<in> rec_files_in_flight st"
  shows "f \<notin> rec_files_in_flight (recovery_ack_file f st)"
    and "f \<in> rec_files_received (recovery_ack_file f st)"
  using assms by (simp_all add: recovery_ack_file_def)

lemma recovery_complete_files_applies_disk_copy:
  assumes "rec_phase st = Recovery_prepared \<or> rec_phase st = Recovery_transferring"
    and "rec_files_remaining st = []"
    and "rec_files_in_flight st = {}"
  shows "rec_target_lucene (recovery_complete_file_phase st) =
           lucene_disk_copy (rec_source_lucene st)"
    and "rec_phase (recovery_complete_file_phase st) = Recovery_files_copied"
  using assms by (auto simp: recovery_complete_file_phase_def)

lemma recovery_copy_files_atomic:
  assumes "rec_phase st = Recovery_idle"
  shows "rec_target_lucene (recovery_copy_files files st) =
           lucene_disk_copy (rec_source_lucene st)"
    and "rec_phase (recovery_copy_files files st) = Recovery_files_copied"
    and "rec_files_received (recovery_copy_files files st) = set files"
  using assms by (simp_all add: recovery_copy_files_def)

lemma recovery_prepare_translog_ready:
  assumes "rec_phase st = Recovery_files_copied"
    and "rec_starting_seq_no st = unassigned_seq_no"
  shows "rec_phase (recovery_prepare_translog ops st) = Recovery_translog_ready"
    and "rec_ops_remaining (recovery_prepare_translog ops st) = ops"
  using assms by (simp_all add: recovery_prepare_translog_def)

lemma recovery_bind_sets_starting_from_safe:
  "rec_starting_seq_no (recovery_bind_starting_seq_no commits gcp st) =
     peer_recovery_starting_from_commits commits gcp"
  by (simp add: recovery_bind_starting_seq_no_def)

lemma recovery_prepare_filters_below_starting:
  assumes "rec_phase st = Recovery_files_copied"
    and "rec_starting_seq_no st \<noteq> unassigned_seq_no"
  shows "\<forall>op \<in> set (rec_ops_remaining (recovery_prepare_translog ops st)).
            ro_seq_no op \<ge> rec_starting_seq_no st"
  using assms by (simp add: recovery_prepare_translog_def)

lemma recovery_index_applies_replica_step:
  assumes "rec_phase st = Recovery_translog_ready"
    and "rec_ops_remaining st = op # rest"
  shows "rec_ops_remaining (recovery_index_translog_op st) = rest"
    and "rec_version_map (recovery_index_translog_op st) =
           res_version_map
             (snd (replica_apply_step op
                     \<lparr>
                       res_version_map       = rec_version_map st,
                       res_lcp               = rec_lcp st,
                       res_msu               = msu_initial,
                       res_global_checkpoint = -1,
                       res_lucene            = rec_target_lucene st
                     \<rparr>))"
  using assms by (simp_all add: recovery_index_translog_op_def Let_def)

lemma recovery_finalize_when_drained:
  assumes "rec_phase st = Recovery_translog_ready"
    and "rec_ops_remaining st = []"
  shows "rec_phase (recovery_finalize st) = Recovery_translog_replayed"
  using assms by (simp add: recovery_finalize_def)

lemma recovery_finalize_blocked_while_ops:
  assumes "rec_phase st = Recovery_translog_ready"
    and "rec_ops_remaining st \<noteq> []"
  shows "recovery_finalize st = st"
  using assms by (simp add: recovery_finalize_def)

lemma recovery_replay_empty_after_copy:
  assumes "rec_phase st = Recovery_files_copied"
  shows "rec_phase (recovery_replay_translog [] st) = Recovery_translog_replayed"
  using assms
  by (simp add: recovery_replay_translog_def recovery_prepare_translog_def
                recovery_finalize_def)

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
              (recovery_replay_translog []
                 (recovery_copy_files files st))) =
         Recovery_post_recovery"
  using assms
  by (simp add: recovery_copy_files_def recovery_replay_translog_def
                recovery_prepare_translog_def recovery_finalize_def
                recovery_post_recovery_def)

subsection \<open>Faults (abort / out-of-phase)\<close>

definition recovery_fail :: "recovery_state \<Rightarrow> recovery_state" where
  "recovery_fail st =
     (if rec_phase st = Recovery_post_recovery \<or> rec_phase st = Recovery_failed
      then st
      else st\<lparr>rec_phase := Recovery_failed\<rparr>)"

lemma recovery_prepare_out_of_phase:
  assumes "rec_phase st \<noteq> Recovery_idle"
  shows "recovery_prepare_files files st = st"
  using assms by (simp add: recovery_prepare_files_def)

lemma recovery_complete_blocked_while_pending:
  assumes "rec_phase st = Recovery_prepared \<or> rec_phase st = Recovery_transferring"
    and "rec_files_remaining st \<noteq> [] \<or> rec_files_in_flight st \<noteq> {}"
  shows "recovery_complete_file_phase st = st"
  using assms by (auto simp: recovery_complete_file_phase_def)

lemma recovery_prepare_translog_out_of_phase:
  assumes "rec_phase st \<noteq> Recovery_files_copied"
  shows "recovery_prepare_translog ops st = st"
  using assms by (simp add: recovery_prepare_translog_def)

lemma recovery_replay_out_of_phase:
  assumes "rec_phase st \<noteq> Recovery_files_copied"
    and "rec_phase st \<noteq> Recovery_translog_ready"
  shows "recovery_replay_translog ops st = st"
  using assms
  by (simp add: recovery_replay_translog_def recovery_prepare_translog_def
                recovery_finalize_def)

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
              (recovery_replay_translog [] (recovery_copy_files files st)))"
  using assms
  by (simp add: recovery_copy_files_def recovery_replay_translog_def
                recovery_prepare_translog_def recovery_finalize_def)

lemma fail_after_copy_keeps_listeners_disabled:
  assumes "\<not> rls_allowed (rec_listeners st)"
    and "rec_phase st = Recovery_idle"
  shows "\<not> rls_allowed
           (rec_listeners (recovery_fail (recovery_copy_files files st)))"
  using assms by (simp add: recovery_copy_files_def recovery_fail_def)

lemma fail_after_replay_keeps_listeners_disabled:
  assumes "\<not> rls_allowed (rec_listeners st)"
    and "rec_phase st = Recovery_idle"
  shows "\<not> rls_allowed
           (rec_listeners
              (recovery_fail
                 (recovery_replay_translog []
                    (recovery_copy_files files st))))"
  using assms
  by (simp add: recovery_copy_files_def recovery_replay_translog_def
                recovery_prepare_translog_def recovery_finalize_def
                recovery_fail_def)

end
