theory Safety
  imports System Predicates_System Safe_Commit
begin

section \<open>Headline safety theorems\<close>

text \<open>
  T3 (M18): seqno OCC on the primary path of the composed system. T2/T1 follow
  in M19/M20.
\<close>

subsection \<open>T3 — seqno OCC\<close>

text \<open>
  The primary plans OCC on the resolved current version of the id: the version
  map, else the Lucene doc values (M92). The single-step characterization
  below is the plan itself; the reachable statement relating it to the
  accepted-write history is \<open>seqno_occ_correct_on_reachable\<close>.
\<close>

definition system_primary_occ_ok ::
  "system_state \<Rightarrow> primary_write_request \<Rightarrow> bool"
  where
  "system_primary_occ_ok st req \<longleftrightarrow> primary_write_ok (sys_primary st) req"

theorem seqno_occ_correct:
  fixes st :: system_state
    and req :: primary_write_request
    and primary_term :: primary_term
  assumes cas: "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows
    "\<comment> \<open>accept iff live seqno/term match\<close>
     (fst (primary_write_step req primary_term (sys_primary st)) = Primary_accept)
     \<longleftrightarrow> system_primary_occ_ok st req"
    and
    "\<comment> \<open>reject leaves primary engine state unchanged\<close>
     (\<not> system_primary_occ_ok st req \<longrightarrow>
        snd (snd (primary_write_step req primary_term (sys_primary st))) =
          sys_primary st
        \<and> fst (snd (primary_write_step req primary_term (sys_primary st))) = None)"
    and
    "\<comment> \<open>accept assigns a fresh seqno and updates the live map for index\<close>
     (system_primary_occ_ok st req \<longrightarrow>
        fst (primary_write_step req primary_term (sys_primary st)) = Primary_accept
        \<and> fst (snd (primary_write_step req primary_term (sys_primary st))) =
             Some (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1))"
proof -
  show "(fst (primary_write_step req primary_term (sys_primary st)) = Primary_accept)
        \<longleftrightarrow> system_primary_occ_ok st req"
    by (simp add: system_primary_occ_ok_def primary_write_step_outcome)
  show "\<not> system_primary_occ_ok st req \<longrightarrow>
          snd (snd (primary_write_step req primary_term (sys_primary st))) =
            sys_primary st
          \<and> fst (snd (primary_write_step req primary_term (sys_primary st))) = None"
    by (simp add: system_primary_occ_ok_def primary_reject_no_seq_no)
  show "system_primary_occ_ok st req \<longrightarrow>
          fst (primary_write_step req primary_term (sys_primary st)) = Primary_accept
          \<and> fst (snd (primary_write_step req primary_term (sys_primary st))) =
               Some (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)"
    by (simp add: system_primary_occ_ok_def primary_write_step_outcome
                  primary_accept_assigns_seq_no)
qed

lemma seqno_occ_matches_current_version:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows "system_primary_occ_ok st req \<longleftrightarrow>
           \<not> current_not_found_or_deleted (system_current_version st (pwr_id req))
           \<and> current_seq_no (system_current_version st (pwr_id req)) = Some if_seq_no
           \<and> current_primary_term (system_current_version st (pwr_id req)) =
               Some if_primary_term
           \<and> primary_version_ok (system_current_version st (pwr_id req)) req"
  using assms
  by (simp add: system_primary_occ_ok_def primary_write_ok_def system_current_version_def
                primary_occ_ok_def primary_if_seq_ok_def)

lemma seqno_occ_rejects_if_seq_on_deleted_or_missing:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
    and "current_not_found_or_deleted (system_current_version st (pwr_id req))"
  shows "\<not> system_primary_occ_ok st req"
    and "fst (primary_write_step req primary_term (sys_primary st)) =
           Primary_reject_occ"
  using assms
  by (auto simp: system_primary_occ_ok_def primary_write_ok_def system_current_version_def
                 primary_occ_ok_def primary_if_seq_ok_def primary_write_step_def
                 plan_as_primary_def)

lemma seqno_occ_rejects_other_primary_term:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
    and "current_primary_term (system_current_version st (pwr_id req)) = Some live_term"
    and "live_term \<noteq> if_primary_term"
  shows "\<not> system_primary_occ_ok st req"
    and "fst (primary_write_step req primary_term (sys_primary st)) =
           Primary_reject_occ"
  using assms
  by (auto simp: system_primary_occ_ok_def primary_write_ok_def system_current_version_def
                 primary_occ_ok_def primary_if_seq_ok_def primary_write_step_def
                 plan_as_primary_def)

lemma seqno_occ_accept_assigns_fresh_seq_no:
  assumes "system_primary_occ_ok st req"
  shows "fst (snd (primary_write_step req primary_term (sys_primary st))) =
           Some (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)"
    and "lcp_max_seq_no (pes_lcp (sys_primary st))
           < lcp_max_seq_no
               (pes_lcp (snd (snd (primary_write_step req primary_term (sys_primary st)))))"
proof -
  have ok: "primary_write_ok (sys_primary st) req"
    using assms by (simp add: system_primary_occ_ok_def)
  then show
    "fst (snd (primary_write_step req primary_term (sys_primary st))) =
       Some (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)"
    by (rule primary_accept_assigns_seq_no)
  have
    "lcp_max_seq_no (pes_lcp (snd (apply_primary_accept req primary_term (sys_primary st))))
     \<ge> lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
    by (simp add: apply_primary_accept_def lcp_generate_seq_no_def
                  lcp_mark_processed_def Let_def split: prod.splits)
  then have
    "lcp_max_seq_no
       (pes_lcp (snd (snd (primary_write_step req primary_term (sys_primary st)))))
     \<ge> lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
    using primary_accept_step[OF ok, of primary_term] by simp
  then show
    "lcp_max_seq_no (pes_lcp (sys_primary st))
       < lcp_max_seq_no
           (pes_lcp (snd (snd (primary_write_step req primary_term (sys_primary st)))))"
    by simp
qed

lemma seqno_occ_accept_updates_current_version:
  assumes "system_primary_occ_ok st req"
    and "fst (primary_auto_id_step req (pes_auto_id (sys_primary st))) =
           Some Lucene_add_document
         \<longrightarrow> lvm_get (pes_version_map (sys_primary st)) (pwr_id req) = None"
  shows "primary_current_version
           (snd (snd (primary_write_step req primary_term (sys_primary st)))) (pwr_id req)
         = Some (case pwr_kind req of
                   Primary_index \<Rightarrow>
                     Index_version (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
                       primary_term (primary_assigned_version req (sys_primary st))
                 | Primary_delete \<Rightarrow>
                     Delete_version (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
                       primary_term (primary_assigned_version req (sys_primary st)))"
proof -
  have ok: "primary_write_ok (sys_primary st) req"
    using assms(1) by (simp add: system_primary_occ_ok_def)
  show ?thesis
    using primary_accept_current_version[OF assms(2), of primary_term]
          primary_accept_step[OF ok, of primary_term]
    by simp
qed

text \<open>
  M92 (FIDELITY_GAPS A2). On every reachable state the current version of an
  id is the last write accepted to it since the last crash, or, when none was,
  the version that crash restored (\<open>system_occ_history_ok\<close>). A
  compare-and-set write (internal versioning and MATCH_ANY, the only form Java
  accepts with \<open>ifSeqNo\<close>, \<^verbatim>\<open>DocWriteRequest\<close> 315–347) is therefore accepted
  exactly when the last accepted write to its id is an index with the given
  seqno and term. Accepted seqnos are unique, a higher seqno never carries a
  lower term, every accepted term is at most the operation primary term, and
  a newly accepted write carries the operation term and a seqno and term at
  least those of every earlier accepted write (\<^verbatim>\<open>IndexShard\<close> 1039, 1350:
  primary writes use \<open>getOperationPrimaryTerm\<close>). Keeping accepted writes
  across a crash is A6.
\<close>

theorem seqno_occ_correct_on_reachable:
  assumes "system_reachable st"
    and "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
    and "pwr_version_type req = Version_internal"
    and "pwr_version req = versions_match_any"
    and "last_accepted_write (sys_accepted_writes st) w"
    and "wr_id w = pwr_id req"
  shows "fst (primary_write_step req pt (sys_primary st)) = Primary_accept
         \<longleftrightarrow> wr_kind w = Primary_index \<and> wr_seq_no w = if_seq_no
             \<and> wr_term w = if_primary_term"
proof -
  have "system_current_version st (pwr_id req) = Some (receipt_version w)"
    using system_reachable_occ_history_ok[OF assms(1)] assms(6,7)
    by (auto simp: system_occ_history_ok_def)
  then show ?thesis
    by (simp add: primary_write_step_outcome primary_write_ok_def system_current_version_def
                  primary_cas_ok_iff[OF assms(2-5)] receipt_version_def is_delete_version_def
           split: primary_write_kind.splits)
qed

theorem seqno_occ_unwritten_on_reachable:
  assumes "system_reachable st"
    and "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
    and "pwr_version_type req = Version_internal"
    and "pwr_version req = versions_match_any"
    and "\<forall>w \<in> sys_accepted_writes st. wr_id w \<noteq> pwr_id req"
  shows "fst (primary_write_step req pt (sys_primary st)) = Primary_accept
         \<longleftrightarrow> (\<exists>v. sys_restored_versions st (pwr_id req) = Some v
                \<and> \<not> is_delete_version v \<and> lvv_seq_no v = if_seq_no
                \<and> lvv_primary_term v = if_primary_term)"
proof -
  have "system_current_version st (pwr_id req) = sys_restored_versions st (pwr_id req)"
    using system_reachable_occ_history_ok[OF assms(1)] assms(6)
    by (auto simp: system_occ_history_ok_def)
  then show ?thesis
    by (simp add: primary_write_step_outcome primary_write_ok_def system_current_version_def
                  primary_cas_ok_iff[OF assms(2-5)])
qed

corollary seqno_occ_system_write_on_reachable:
  assumes r: "system_reachable st"
    and cas: "pwr_if_seq_no req = Some if_seq_no"
      "pwr_if_primary_term req = Some if_primary_term"
      "pwr_version_type req = Version_internal" "pwr_version req = versions_match_any"
    and last: "last_accepted_write (sys_accepted_writes st) w"
    and id: "wr_id w = pwr_id req"
  shows "sys_accepted_writes (system_apply_primary_write req pt st) \<noteq> sys_accepted_writes st
         \<longleftrightarrow> wr_kind w = Primary_index \<and> wr_seq_no w = if_seq_no
             \<and> wr_term w = if_primary_term"
proof -
  have ok: "primary_write_ok (sys_primary st) req \<longleftrightarrow>
              wr_kind w = Primary_index \<and> wr_seq_no w = if_seq_no
              \<and> wr_term w = if_primary_term"
    using seqno_occ_correct_on_reachable[OF r cas last id, of pt]
    by (simp add: primary_write_step_outcome)
  show ?thesis
  proof (cases "primary_write_ok (sys_primary st) req")
    case True
    let ?wn = "write_receipt_of req pt (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
                 (primary_assigned_version req (sys_primary st))"
    have acc: "sys_accepted_writes (system_apply_primary_write req pt st) =
                 insert ?wn (sys_accepted_writes st)"
      using True by (rule system_apply_primary_write_accept(2))
    have notin: "?wn \<notin> sys_accepted_writes st"
    proof
      assume "?wn \<in> sys_accepted_writes st"
      then have "wr_seq_no ?wn \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
        using system_reachable_write_receipts_ok[OF r]
        by (auto simp: system_write_receipts_ok_def)
      then show False by (simp add: write_receipt_of_def)
    qed
    have "sys_accepted_writes (system_apply_primary_write req pt st) \<noteq> sys_accepted_writes st"
      using acc notin by (metis insertI1)
    then show ?thesis using True ok by simp
  next
    case False
    then show ?thesis
      using ok system_apply_primary_write_reject(2)[OF False, of pt] by simp
  qed
qed

theorem accepted_seq_no_unique_on_reachable:
  assumes "system_reachable st"
    and "w \<in> sys_accepted_writes st" and "w' \<in> sys_accepted_writes st"
    and "wr_seq_no w = wr_seq_no w'"
  shows "w = w'"
  using system_reachable_occ_history_ok[OF assms(1)] assms(2-4)
  by (auto simp: system_occ_history_ok_def)

theorem accepted_terms_monotone_on_reachable:
  assumes "system_reachable st"
    and "w \<in> sys_accepted_writes st" and "w' \<in> sys_accepted_writes st"
    and "wr_seq_no w < wr_seq_no w'"
  shows "wr_term w \<le> wr_term w'"
  using system_reachable_occ_history_ok[OF assms(1)] assms(2-4)
  by (auto simp: system_occ_history_ok_def)

theorem accepted_term_le_operation_term_on_reachable:
  assumes "system_reachable st" and "w \<in> sys_accepted_writes st"
  shows "wr_term w \<le> pts_operation (sys_terms st)"
  using system_reachable_occ_history_ok[OF assms(1)] assms(2)
  by (auto simp: system_occ_history_ok_def)

theorem accepted_write_uses_operation_term_on_reachable:
  assumes "system_reachable st"
    and "system_step st st'"
    and "w \<in> sys_accepted_writes st'" and "w \<notin> sys_accepted_writes st"
  shows "wr_term w = pts_operation (sys_terms st)"
    and "\<forall>w' \<in> sys_accepted_writes st. wr_seq_no w' < wr_seq_no w \<and> wr_term w' \<le> wr_term w"
proof -
  obtain req where w:
    "w = write_receipt_of req (pts_operation (sys_terms st))
           (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
           (primary_assigned_version req (sys_primary st))"
    using system_step_new_accepted_write[OF assms(2-4)] by blast
  then show t: "wr_term w = pts_operation (sys_terms st)"
    by (simp add: write_receipt_of_def)
  have "\<forall>w' \<in> sys_accepted_writes st.
          wr_seq_no w' \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
    using system_reachable_write_receipts_ok[OF assms(1)]
    by (auto simp: system_write_receipts_ok_def)
  moreover have "\<forall>w' \<in> sys_accepted_writes st. wr_term w' \<le> pts_operation (sys_terms st)"
    using system_reachable_occ_history_ok[OF assms(1)]
    by (auto simp: system_occ_history_ok_def)
  ultimately show
    "\<forall>w' \<in> sys_accepted_writes st. wr_seq_no w' < wr_seq_no w \<and> wr_term w' \<le> wr_term w"
    using w t by (auto simp: write_receipt_of_def)
qed

subsection \<open>T2 — acked \<Rightarrow> realtime-get-visible\<close>

text \<open>
  M90 (FIDELITY_GAPS A1). An ack names a write: \<open>sys_mark_primary_applied\<close>
  binds an accepted write receipt to the replication operation, and
  \<open>sys_ack_write\<close> records that receipt once \<open>system_ack_ok\<close> holds. On every
  reachable state each acked write is visible to the primary's realtime get
  (\<open>system_realtime_get\<close>: version map, then INTERNAL searcher; no EXTERNAL
  refresh): the get returns that write's result, or the result of a later
  accepted write to the same id. Acks from before a crash are not covered: the
  model has no translog replay (FIDELITY_GAPS A6).
\<close>

theorem acked_realtime_get_visible_on_reachable:
  assumes "system_reachable st"
    and "w \<in> sys_acked_writes st"
  shows "\<exists>w' \<in> sys_accepted_writes st.
           wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> system_realtime_get st (wr_id w) = write_get_result w'"
proof -
  have inv: "system_write_receipts_ok st"
    using assms(1) by (rule system_reachable_write_receipts_ok)
  then have "w \<in> sys_accepted_writes st"
    using assms(2) by (auto simp: system_write_receipts_ok_def)
  with inv show ?thesis
    unfolding system_write_receipts_ok_def by blast
qed

corollary acked_index_realtime_get_visible_on_reachable:
  assumes "system_reachable st"
    and "w \<in> sys_acked_writes st"
    and "wr_kind w = Primary_index"
  shows "system_realtime_get st (wr_id w) = Realtime_from_internal (wr_content w)
         \<or> (\<exists>w' \<in> sys_accepted_writes st.
              wr_id w' = wr_id w \<and> wr_seq_no w < wr_seq_no w'
              \<and> system_realtime_get st (wr_id w) = write_get_result w')"
  using acked_realtime_get_visible_on_reachable[OF assms(1,2)] assms(3)
  by (auto simp: write_get_result_def)

theorem ack_ok_realtime_get_visible_on_reachable:
  assumes "system_reachable st"
    and "system_ack_ok st"
  shows "\<exists>w. sys_op_write st = Some w
             \<and> (\<exists>w' \<in> sys_accepted_writes st.
                  wr_id w' = wr_id w
                  \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
                  \<and> system_realtime_get st (wr_id w) = write_get_result w')"
proof -
  have inv: "system_write_receipts_ok st"
    using assms(1) by (rule system_reachable_write_receipts_ok)
  have "rop_primary_applied (sys_replication st)"
    using assms(2) by (simp add: system_ack_ok_def replication_may_ack_def)
  with inv obtain w where op: "sys_op_write st = Some w"
    by (auto simp: system_write_receipts_ok_def)
  with inv have "w \<in> sys_accepted_writes st"
    by (simp add: system_write_receipts_ok_def)
  with inv op show ?thesis
    unfolding system_write_receipts_ok_def by blast
qed

text \<open>
  Non-vacuity: from any initial state, a doc lock, an operation permit, one
  plain index write, mark-primary and the ack step reach a state with an acked
  write, whose realtime get returns its content.
\<close>

lemma acked_write_witness:
  fixes required :: nat and gcp :: seq_no and t :: primary_term
    and cs :: cluster_state and d :: document_id and c :: document_content
    and orig :: operation_origin
  shows "\<exists>st w. system_reachable st \<and> w \<in> sys_acked_writes st
                \<and> sys_accepted_writes st = {w}
                \<and> \<not> rls_allowed (sys_listeners st)
                \<and> wr_id w = d \<and> wr_kind w = Primary_index \<and> wr_content w = c
                \<and> wr_seq_no w = 0 \<and> wr_term w = t"
proof -
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c\<rparr>"
  define w where
    "w = write_receipt_of req t 0 (primary_assigned_version req primary_engine_initial)"
  define s0 where "s0 = system_initial required gcp t cs"
  define s1 where "s1 = s0\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s0)\<rparr>"
  define s2 where "s2 =
    s1\<lparr>sys_permits := (sys_permits s1)\<lparr>op_active := op_active (sys_permits s1) + 1\<rparr>\<rparr>"
  define s3 where "s3 = system_apply_primary_write req t s2"
  define s4 where "s4 =
    s3\<lparr>sys_replication :=
          mark_primary_applied (rt_in_sync (sys_tracker s3)) (sys_replication s3),
        sys_op_write := Some w\<rparr>"
  define s5 where "s5 = s4\<lparr>sys_acked_writes := insert w (sys_acked_writes s4)\<rparr>"
  have r0: "system_reachable s0"
    unfolding s0_def
    by (rule document_write_system.reachable_initial) (auto simp: system_is_initial_def)
  have "system_step s0 s1"
    unfolding s1_def
    by (rule sys_acquire_doc_lock)
       (simp add: s0_def system_initial_def holds_doc_id_lock_def)
  with r0 have r1: "system_reachable s1"
    by (rule document_write_system.reachable_step)
  have "system_step s1 s2"
    unfolding s2_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp add: s1_def s0_def system_initial_def operation_permits_initial_def
                  try_acquire_permit_def)
  with r1 have r2: "system_reachable s2"
    by (rule document_write_system.reachable_step)
  have s2_simps:
    "sys_held_doc_ids s2 = {d}" "op_active (sys_permits s2) = 1"
    "sys_terms s2 = primary_terms_initial t" "sys_primary s2 = primary_engine_initial"
    "sys_replication s2 = replication_operation_initial {}"
    "sys_after_write s2 = None" "sys_durability s2 = Durability_async"
    "sys_accepted_writes s2 = {}" "sys_acked_writes s2 = {}"
    by (simp_all add: s2_def s1_def s0_def system_initial_def
                      operation_permits_initial_def)
  have "system_step s2 s3"
    unfolding s3_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s2) (pwr_id req)"
      by (simp add: s2_simps req_def holds_doc_id_lock_def)
    show "op_active (sys_permits s2) > 0"
      by (simp add: s2_simps)
    show "t = pts_operation (sys_terms s2)"
      by (simp add: s2_simps primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s2)"
      by (simp add: primary_append_only_fresh_def req_def primary_auto_id_step_def
                    plan_auto_id_index_mode_def can_optimize_add_document_def
                    has_auto_generated_id_def)
  qed
  with r2 have r3: "system_reachable s3"
    by (rule document_write_system.reachable_step)
  have occ: "primary_write_ok (sys_primary s2) req"
    by (simp add: req_def primary_write_ok_def primary_occ_ok_def primary_if_seq_ok_def
                  primary_version_ok_def is_version_conflict_for_writes_def)
  have acc3: "sys_accepted_writes s3 = {w}"
    using system_apply_primary_write_accept(2)[OF occ, of t]
    by (simp add: s3_def w_def s2_simps primary_engine_initial_def lcp_initial_def
                  no_ops_performed_def)
  have s3_simps:
    "sys_replication s3 = replication_operation_initial {}"
    "sys_after_write s3 = None" "sys_durability s3 = Durability_async"
    "sys_acked_writes s3 = {}"
    by (simp_all add: s3_def s2_simps system_apply_primary_write_preserves_replication
                      system_apply_primary_write_preserves_receipt_fields
                      system_apply_primary_write_preserves_after_write
                      system_apply_primary_write_preserves_durability)
  have "system_step s3 s4"
    unfolding s4_def
    by (rule sys_mark_primary_applied)
       (simp_all add: acc3 s3_simps replication_operation_initial_def)
  with r3 have r4: "system_reachable s4"
    by (rule document_write_system.reachable_step)
  have ack4: "system_ack_ok s4"
    by (simp add: s4_def s3_simps system_ack_ok_def replication_may_ack_def
                  mark_primary_applied_def complete_pending_action_def
                  replication_operation_initial_def Let_def)
  have "system_step s4 s5"
    unfolding s5_def
    by (rule sys_ack_write[OF ack4]) (simp add: s4_def)
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  have acked5: "w \<in> sys_acked_writes s5"
    by (simp add: s5_def)
  have acc5: "sys_accepted_writes s5 = {w}"
    by (simp add: s5_def s4_def acc3)
  have "\<not> rls_allowed (sys_listeners s5)"
    by (simp add: s5_def s4_def s3_def system_apply_primary_write_preserves_allowed
                  s2_def s1_def s0_def system_initial_def refresh_listeners_initial_def)
  moreover have "wr_id w = d" "wr_kind w = Primary_index" "wr_content w = c"
    "wr_seq_no w = 0" "wr_term w = t"
    by (simp_all add: w_def write_receipt_of_def req_def)
  ultimately show ?thesis
    using r5 acked5 acc5 by blast
qed

lemma acked_write_reachable:
  "\<exists>st w. system_reachable st \<and> w \<in> sys_acked_writes st
          \<and> wr_id w = d \<and> wr_kind w = Primary_index \<and> wr_content w = c
          \<and> system_realtime_get st d = Realtime_from_internal c"
proof -
  obtain st w where r: "system_reachable st" and acked: "w \<in> sys_acked_writes st"
    and acc: "sys_accepted_writes st = {w}"
    and w: "wr_id w = d" "wr_kind w = Primary_index" "wr_content w = c"
    using acked_write_witness[of d c] by blast
  from acked_realtime_get_visible_on_reachable[OF r acked] acc
  have "system_realtime_get st (wr_id w) = write_get_result w"
    by auto
  then have "system_realtime_get st d = Realtime_from_internal c"
    using w by (simp add: write_get_result_def)
  then show ?thesis
    using r acked w by blast
qed

subsection \<open>T1 — acked + refreshed \<Rightarrow> search-visible\<close>

text \<open>
  M91 (FIDELITY_GAPS A1). A write is refreshed once a step runs an EXTERNAL
  refresh of the primary's listener searcher after the write was accepted: the
  refresh API or a scheduled refresh, an IMMEDIATE post-write refresh, a forced
  refresh at the listener cap, or the post-recovery refresh. On every reachable
  state each acked, refreshed write is returned by the EXTERNAL searcher with
  its own result (content for an index, nothing for a delete), unless a later
  write to the same id has been accepted. Scope: the primary's searcher only
  (replica searchers, B18) and writes since the last crash (A6).
\<close>

theorem refreshed_search_visible_on_reachable:
  assumes "system_reachable st"
    and "w \<in> sys_refreshed_writes st"
  shows "system_search_get st (wr_id w) = write_search_result w
         \<or> receipt_superseded (sys_accepted_writes st) w"
proof -
  have "system_search_receipts_ok st"
    using assms(1) by (rule system_reachable_search_receipts_ok)
  then show ?thesis
    using assms(2)
    by (auto simp: system_search_receipts_ok_def search_receipts_ok_def
                   system_search_get_def)
qed

theorem acked_refreshed_search_visible_on_reachable:
  assumes "system_reachable st"
    and "w \<in> sys_acked_writes st"
    and "w \<in> sys_refreshed_writes st"
  shows "system_search_get st (wr_id w) = write_search_result w
         \<or> receipt_superseded (sys_accepted_writes st) w"
  using assms(1,3) by (rule refreshed_search_visible_on_reachable)

corollary acked_refreshed_index_search_visible_on_reachable:
  assumes "system_reachable st"
    and "w \<in> sys_acked_writes st"
    and "w \<in> sys_refreshed_writes st"
    and "wr_kind w = Primary_index"
  shows "system_search_visible st (wr_id w) (wr_content w)
         \<or> receipt_superseded (sys_accepted_writes st) w"
proof -
  have "rls_allowed (sys_listeners st)"
    using system_reachable_refreshed_allowed[OF assms(1)] assms(3)
    by (auto simp: system_refreshed_allowed_def)
  then show ?thesis
    using acked_refreshed_search_visible_on_reachable[OF assms(1-3)] assms(4)
    by (auto simp: system_search_visible_def system_search_get_def
                   write_search_result_def)
qed

text \<open>
  Non-vacuity: after the acked write of \<open>acked_write_witness\<close>, the primary's
  post-recovery refresh makes reads allowed and covers the write, which search
  then returns.
\<close>

lemma acked_refreshed_write_reachable:
  "\<exists>st w. system_reachable st \<and> w \<in> sys_acked_writes st \<and> w \<in> sys_refreshed_writes st
          \<and> wr_id w = d \<and> wr_kind w = Primary_index \<and> wr_content w = c
          \<and> system_search_visible st d c"
proof -
  obtain s w where r: "system_reachable s" and acked: "w \<in> sys_acked_writes s"
    and acc: "sys_accepted_writes s = {w}"
    and na: "\<not> rls_allowed (sys_listeners s)"
    and w: "wr_id w = d" "wr_kind w = Primary_index" "wr_content w = c"
    using acked_write_witness[of d c] by blast
  define s' where "s' =
    s\<lparr>sys_listeners := public_shard_refresh (enable_refresh_listeners (sys_listeners s)),
      sys_refreshed_writes := sys_accepted_writes s\<rparr>"
  have "system_step s s'"
    unfolding s'_def by (rule sys_primary_post_recovery[OF na])
  with r have r': "system_reachable s'"
    by (rule document_write_system.reachable_step)
  have acked': "w \<in> sys_acked_writes s'" and refr': "w \<in> sys_refreshed_writes s'"
    and acc': "sys_accepted_writes s' = {w}"
    using acked acc by (simp_all add: s'_def)
  have "\<not> receipt_superseded (sys_accepted_writes s') w"
    using acc' by (simp add: receipt_superseded_def)
  then have "system_search_visible s' (wr_id w) (wr_content w)"
    using acked_refreshed_index_search_visible_on_reachable[OF r' acked' refr' w(2)]
    by blast
  then show ?thesis
    using r' acked' refr' w by blast
qed

lemma immediate_refresh_exposes_indexed_doc:
  assumes "rls_allowed listeners"
    and "rls_searcher listeners = engine_searcher_with_history_initial"
  shows "engine_visible_in_scope
             (rls_searcher
                (post_write_refresh
                     Refresh_immediate
                     loc
                     (listeners\<lparr>rls_searcher :=
                        engine_index_tracked document_id content (rls_searcher listeners)\<rparr>)))
             Searcher_external
             document_id
         =
         Some content"
  using assms
  by (simp add: post_write_refresh_def fire_covered_listeners_def
                engine_index_then_external_refresh_visible)

subsection \<open>T1–T3 under Phase-F disruptions (M24)\<close>

text \<open>
  Headline predicates read primary / realtime / listener searcher state. Component
  fault steps on promotion, recovery, and relocation do not rewrite those fields
  unless composition wires them; the lemmas below record the independence used in
  the M21–M23 fault pass.
\<close>

lemma system_primary_occ_ok_ignores_recovery:
  "system_primary_occ_ok (st\<lparr>sys_recovery := recovery\<rparr>) req =
     system_primary_occ_ok st req"
  by (simp add: system_primary_occ_ok_def)

lemma system_primary_occ_ok_ignores_promotion:
  "system_primary_occ_ok (st\<lparr>sys_promotion := promotion\<rparr>) req =
     system_primary_occ_ok st req"
  by (simp add: system_primary_occ_ok_def)

subsection \<open>T3 across disruption (M41)\<close>

text \<open>
  Seqno OCC on reachable states is \<open>seqno_occ_correct_on_reachable\<close> and
  \<open>seqno_occ_unwritten_on_reachable\<close> above; Phase G steps other than primary
  writes and crash leave the resolved current version alone. A crash empties
  the version map (\<open>restore_after_crash\<close>), so the primary then resolves
  versions from the doc values of the durable Lucene commit, as Java does
  after restart through \<^verbatim>\<open>loadDocIdAndVersion\<close>.
\<close>

lemma system_primary_occ_ok_iff_occ_match:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows "system_primary_occ_ok st req \<longleftrightarrow>
           \<not> current_not_found_or_deleted (system_current_version st (pwr_id req))
           \<and> system_occ_match st (pwr_id req) if_seq_no if_primary_term
           \<and> primary_version_ok (system_current_version st (pwr_id req)) req"
  using assms
  by (simp add: system_primary_occ_ok_def primary_write_ok_def system_current_version_def
                primary_occ_ok_def primary_if_seq_ok_def system_occ_match_iff_live)

lemma system_primary_occ_ok_stable_under_messages:
  "system_primary_occ_ok (st\<lparr>sys_messages := b\<rparr>) req = system_primary_occ_ok st req"
  by (simp add: system_primary_occ_ok_def)

lemma system_primary_occ_ok_stable_under_baseline:
  "system_primary_occ_ok (st\<lparr>sys_baseline := b\<rparr>) req = system_primary_occ_ok st req"
  by (simp add: system_primary_occ_ok_def)

lemma system_primary_occ_ok_stable_under_cs_view:
  "system_primary_occ_ok (st\<lparr>sys_cs_view := v\<rparr>) req = system_primary_occ_ok st req"
  by (simp add: system_primary_occ_ok_def)

lemma system_primary_occ_ok_stable_under_routing:
  "system_primary_occ_ok (st\<lparr>sys_routing := r\<rparr>) req = system_primary_occ_ok st req"
  by (simp add: system_primary_occ_ok_def)

lemma system_primary_occ_ok_stable_under_cs_observer_set:
  "system_primary_occ_ok (system_set_cs_observer st obs) req =
     system_primary_occ_ok st req"
  by (simp add: system_primary_occ_ok_def system_set_cs_observer_def)

lemma crash_restored_version_from_durable_lucene:
  "resolve_doc_version (ve_version_map (restore_after_crash b))
     (ve_lucene (restore_after_crash b)) d
   = lucene_version_of (db_lucene b) d"
  by (simp add: resolve_doc_version_def restore_after_crash_def lvm_get_def
                lvm_get_for_write_def lvm_initial_def version_lookup_empty_def)

lemma seqno_occ_correct_on_reachable_witness:
  fixes t t' :: primary_term and d :: document_id
  assumes "t' \<noteq> t"
  shows "\<exists>st w. system_reachable st \<and> sys_accepted_writes st = {w}
           \<and> wr_id w = d \<and> wr_kind w = Primary_index \<and> wr_seq_no w = 0 \<and> wr_term w = t
           \<and> (\<forall>req pt. pwr_id req = d \<and> pwr_version_type req = Version_internal
                 \<and> pwr_version req = versions_match_any \<and> pwr_if_seq_no req = Some 0
                 \<longrightarrow> (pwr_if_primary_term req = Some t
                        \<longrightarrow> fst (primary_write_step req pt (sys_primary st)) = Primary_accept)
                   \<and> (pwr_if_primary_term req = Some t'
                        \<longrightarrow> fst (primary_write_step req pt (sys_primary st))
                              \<noteq> Primary_accept))"
proof -
  obtain st w where r: "system_reachable st" and acc: "sys_accepted_writes st = {w}"
    and w: "wr_id w = d" "wr_kind w = Primary_index" "wr_seq_no w = 0" "wr_term w = t"
    using acked_write_witness[of d _ t] by blast
  have last: "last_accepted_write (sys_accepted_writes st) w"
    by (simp add: acc last_accepted_write_def)
  have "(pwr_if_primary_term req = Some t
           \<longrightarrow> fst (primary_write_step req pt (sys_primary st)) = Primary_accept)
        \<and> (pwr_if_primary_term req = Some t'
           \<longrightarrow> fst (primary_write_step req pt (sys_primary st)) \<noteq> Primary_accept)"
    if "pwr_id req = d" "pwr_version_type req = Version_internal"
      "pwr_version req = versions_match_any" "pwr_if_seq_no req = Some 0" for req pt
  proof (intro conjI impI)
    assume "pwr_if_primary_term req = Some t"
    then show "fst (primary_write_step req pt (sys_primary st)) = Primary_accept"
      using seqno_occ_correct_on_reachable[OF r that(4) _ that(2,3) last, of t pt] w that(1)
      by simp
  next
    assume "pwr_if_primary_term req = Some t'"
    then show "fst (primary_write_step req pt (sys_primary st)) \<noteq> Primary_accept"
      using seqno_occ_correct_on_reachable[OF r that(4) _ that(2,3) last, of t' pt] w that(1)
            assms
      by auto
  qed
  then show ?thesis
    using r acc w by blast
qed

text \<open>
  An append-only write leaves the version map without an entry for its id
  (\<^verbatim>\<open>InternalEngine\<close> 1441–1445 and \<^verbatim>\<open>LiveVersionMap\<close> 390–402: without safe
  access the map only marks itself unsafe), so a later compare-and-set against
  it is decided on the Lucene doc values, as Java's \<^verbatim>\<open>resolveDocVersion\<close> does.
\<close>

lemma append_only_cas_on_reachable_witness:
  fixes required :: nat and gcp :: seq_no and t :: primary_term
    and cs :: cluster_state and d :: document_id and c :: document_content
    and orig :: operation_origin
  shows "\<exists>st w. system_reachable st \<and> sys_accepted_writes st = {w}
           \<and> lvm_get (pes_version_map (sys_primary st)) d = None
           \<and> wr_id w = d \<and> wr_kind w = Primary_index \<and> wr_seq_no w = 0 \<and> wr_term w = t
           \<and> (\<forall>req pt. pwr_id req = d \<and> pwr_version_type req = Version_internal
                 \<and> pwr_version req = versions_match_any \<and> pwr_if_seq_no req = Some 0
                 \<and> pwr_if_primary_term req = Some t
                 \<longrightarrow> fst (primary_write_step req pt (sys_primary st)) = Primary_accept)"
proof -
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None, pwr_auto_id_timestamp = 0,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c\<rparr>"
  define w where
    "w = write_receipt_of req t 0 (primary_assigned_version req primary_engine_initial)"
  define s0 where "s0 = system_initial required gcp t cs"
  define s1 where "s1 = s0\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s0)\<rparr>"
  define s2 where "s2 =
    s1\<lparr>sys_permits := (sys_permits s1)\<lparr>op_active := op_active (sys_permits s1) + 1\<rparr>\<rparr>"
  define s3 where "s3 = system_apply_primary_write req t s2"
  have req_simps: "pwr_id req = d" "pwr_kind req = Primary_index"
    by (simp_all add: req_def)
  have r0: "system_reachable s0"
    unfolding s0_def
    by (rule document_write_system.reachable_initial) (auto simp: system_is_initial_def)
  have "system_step s0 s1"
    unfolding s1_def
    by (rule sys_acquire_doc_lock)
       (simp add: s0_def system_initial_def holds_doc_id_lock_def)
  with r0 have r1: "system_reachable s1"
    by (rule document_write_system.reachable_step)
  have "system_step s1 s2"
    unfolding s2_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp add: s1_def s0_def system_initial_def operation_permits_initial_def
                  try_acquire_permit_def)
  with r1 have r2: "system_reachable s2"
    by (rule document_write_system.reachable_step)
  have s2_simps:
    "sys_held_doc_ids s2 = {d}" "op_active (sys_permits s2) = 1"
    "sys_terms s2 = primary_terms_initial t" "sys_primary s2 = primary_engine_initial"
    "sys_accepted_writes s2 = {}"
    by (simp_all add: s2_def s1_def s0_def system_initial_def
                      operation_permits_initial_def)
  have "fst (primary_auto_id_step req auto_id_initial) = Some Lucene_add_document"
    by (simp add: req_def primary_auto_id_step_def plan_auto_id_index_mode_def
                  can_optimize_add_document_def has_auto_generated_id_def
                  may_have_been_indexed_before_def auto_id_initial_def
                  unset_auto_generated_timestamp_def)
  then obtain aid' where mode:
    "primary_auto_id_step req auto_id_initial = (Some Lucene_add_document, aid')"
    by (cases "primary_auto_id_step req auto_id_initial") auto
  have "system_step s2 s3"
    unfolding s3_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s2) (pwr_id req)"
      by (simp add: s2_simps req_simps holds_doc_id_lock_def)
    show "op_active (sys_permits s2) > 0"
      by (simp add: s2_simps)
    show "t = pts_operation (sys_terms s2)"
      by (simp add: s2_simps primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s2)"
      by (simp add: primary_append_only_fresh_def s2_simps primary_engine_initial_def
                    lvm_get_def lvm_get_for_write_def lvm_initial_def
                    version_lookup_empty_def lucene_initial_def)
  qed
  with r2 have r3: "system_reachable s3"
    by (rule document_write_system.reachable_step)
  have occ: "primary_write_ok (sys_primary s2) req"
    by (simp add: req_def primary_write_ok_def primary_occ_ok_def primary_if_seq_ok_def
                  primary_version_ok_def is_version_conflict_for_writes_def)
  have acc3: "sys_accepted_writes s3 = {w}"
    using system_apply_primary_write_accept(2)[OF occ, of t]
    by (simp add: s3_def w_def s2_simps primary_engine_initial_def lcp_initial_def
                  no_ops_performed_def)
  have unmapped: "lvm_get (pes_version_map (sys_primary s3)) d = None"
    using system_apply_primary_write_accept(1)[OF occ, of t]
    by (simp add: s3_def s2_simps apply_primary_accept_def primary_engine_initial_def
                  mode req_simps lvm_maybe_put_index_def lvm_is_safe_access_mode_def
                  lvm_initial_def lvm_get_def lvm_get_for_write_def version_lookup_empty_def
                  Let_def split: prod.splits)
  have w_simps: "wr_id w = d" "wr_kind w = Primary_index" "wr_seq_no w = 0" "wr_term w = t"
    by (simp_all add: w_def write_receipt_of_def req_def)
  have last: "last_accepted_write (sys_accepted_writes s3) w"
    by (simp add: acc3 last_accepted_write_def)
  have "fst (primary_write_step req' pt (sys_primary s3)) = Primary_accept"
    if "pwr_id req' = d" "pwr_version_type req' = Version_internal"
      "pwr_version req' = versions_match_any" "pwr_if_seq_no req' = Some 0"
      "pwr_if_primary_term req' = Some t" for req' pt
    using seqno_occ_correct_on_reachable[OF r3 that(4,5,2,3) last, of pt] w_simps that(1)
    by simp
  then show ?thesis
    using r3 acc3 unmapped w_simps by blast
qed

lemma crash_clears_held_doc_locks:
  "sys_held_doc_ids
     (st\<lparr>sys_primary :=
           \<lparr>pes_version_map = ve_version_map (restore_after_crash (sys_baseline st)),
                   pes_lcp = ve_lcp (restore_after_crash (sys_baseline st)),
                   pes_auto_id = ve_auto_id (restore_after_crash (sys_baseline st)),
                   pes_lucene = ve_lucene (restore_after_crash (sys_baseline st)),
                   pes_translog = ve_translog (restore_after_crash (sys_baseline st)),
                   pes_msu = msu_initial,
                   pes_last_translog_loc = None\<rparr>,
         sys_held_doc_ids := {},
         sys_realtime := realtime_get_initial\<rparr>) = {}"
  by simp

subsection \<open>T2 across disruption (M42)\<close>

text \<open>
  T2 itself is stated on reachable states above. Failed copies do not serve
  realtime gets.
\<close>

lemma serving_realtime_required_for_correct_copy:
  assumes "system_serving_realtime st aid"
  shows "aid \<notin> srv_failed (sys_routing st)"
    and "aid \<in> srv_serving (sys_routing st)"
  using assms by (simp_all add: system_serving_realtime_def shard_copy_may_serve_def)

subsection \<open>T1 across disruption (M43)\<close>

text \<open>
  T1 itself is stated on reachable states above. Failed copies do not serve
  search, and search-visible implies refreshed_for.
\<close>

lemma serving_search_requires_allowed_listeners:
  assumes "system_serving_search st aid"
  shows "rls_allowed (sys_listeners st)"
    and "system_serving_realtime st aid"
  using assms
  by (simp_all add: system_serving_search_def system_serving_realtime_def)

lemma failed_copy_not_search_serving:
  assumes "aid \<in> srv_failed (sys_routing st)"
  shows "\<not> system_serving_search st aid"
  using assms by (rule failed_copy_not_serving_search)


subsection \<open>Phase H characterizing invariants (M71)\<close>

text \<open>
  Lift component characterizations to the composed system: append-only gating,
  safe-commit vs GCP, public refresh EXTERNAL advance, REQUEST durability before
  respond, no in-sync growth during handoff, pending ≥ operation term, and no
  silent ack while pendingActions remain.
\<close>

definition system_msu_allows_append_only :: "system_state \<Rightarrow> bool" where
  "system_msu_allows_append_only st \<longleftrightarrow>
     msu_allows_append_only (sys_msu st) (pes_lcp (sys_primary st))"

lemma system_append_only_requires_msu_le_processed:
  assumes "system_msu_allows_append_only st"
  shows "sys_msu st \<le> lcp_processed_checkpoint (pes_lcp (sys_primary st))"
  using assms by (simp add: system_msu_allows_append_only_def msu_allows_append_only_def)

lemma system_msu_blocks_append_only_when_above_processed:
  assumes "sys_msu st > lcp_processed_checkpoint (pes_lcp (sys_primary st))"
  shows "\<not> system_msu_allows_append_only st"
  using assms by (simp add: system_msu_allows_append_only_def msu_allows_append_only_def)

lemma system_safe_commit_max_le_gcp:
  assumes "find_safe_index_commit commits gcp = Some commit"
  shows "ic_max_seq_no commit \<le> gcp"
  using assms by (rule find_safe_index_commit_implies_max_le_gcp)

lemma system_public_refresh_advances_external:
  assumes "rls_allowed (sys_listeners st)"
  shows "es_external_generation
           (esh_searcher (rls_searcher
              (sys_listeners (st\<lparr>sys_listeners :=
                    public_shard_refresh (sys_listeners st)\<rparr>)))) =
         Suc (lucene_reader_generation
                (es_store (esh_searcher (rls_searcher (sys_listeners st)))))"
  using assms by (simp add: public_refresh_advances_external_when_allowed)

lemma system_force_refresh_advances_external_at_cap:
  assumes "rls_allowed (sys_listeners st)"
    and "\<not> length (rls_listeners (sys_listeners st)) < max_listeners"
  shows "es_external_generation
           (esh_searcher (rls_searcher
              (sys_listeners (st\<lparr>sys_listeners :=
                    force_refresh_for_wait_until max_listeners
                      (sys_listeners st)\<rparr>)))) =
         Suc (lucene_reader_generation
                (es_store (esh_searcher (rls_searcher (sys_listeners st)))))"
  using assms by (simp add: force_refresh_advances_external_at_cap)

lemma system_request_sync_pending_blocks_respond:
  assumes "awa =
             after_write_finish_core
               (after_write_initial Durability_request (Some loc) False tr)"
  shows "awa_sync_pending awa"
    and "\<not> after_write_may_respond awa"
proof -
  from assms show "awa_sync_pending awa"
    by (rule request_pending_sync_blocks_respond)
  from assms show "\<not> after_write_may_respond awa"
    by (rule request_pending_sync_blocks_respond)
qed

lemma system_async_may_respond_without_sync:
  "let awa = after_write_finish_core
               (after_write_initial Durability_async (Some loc) False tr)
   in after_write_may_respond awa"
  by (rule async_may_respond_without_sync)

lemma system_handoff_blocks_in_sync_growth:
  assumes "rt_handoff_in_progress (sys_tracker st)"
  shows "try_add_in_sync aid (sys_tracker st) = None"
    and "begin_mark_allocation_in_sync aid cp (sys_tracker st) = None"
  using assms
  by (simp_all add: handoff_blocks_checkpoint_mutation handoff_blocks_begin_mark_in_sync)

lemma system_pending_ge_operation_term:
  assumes "primary_terms_well_formed (sys_terms st)"
  shows "pts_operation (sys_terms st) \<le> pts_pending (sys_terms st)"
  using assms by (simp add: primary_terms_well_formed_def)

lemma system_reachable_pending_ge_operation_term:
  assumes "system_reachable st"
  shows "pts_operation (sys_terms st) \<le> pts_pending (sys_terms st)"
  using assms system_reachable_guarantee system_guarantee_holds_def
        primary_terms_well_formed_def by auto

lemma system_no_silent_ack_while_pending:
  assumes "\<not> rop_finished (sys_replication st)"
  shows "\<not> system_ack_ok st"
  using assms by (simp add: system_ack_ok_def no_ack_while_pending)

lemma system_request_without_after_write_blocks_ack:
  assumes "sys_durability st = Durability_request"
    and "sys_after_write st = None"
  shows "\<not> system_ack_ok st"
  using assms by (simp add: system_ack_ok_def)

lemma system_ack_requires_primary_applied:
  assumes "system_ack_ok st"
  shows "rop_primary_applied (sys_replication st)"
  using assms by (simp add: system_ack_ok_def ack_requires_primary_applied)

lemma system_guarantee_no_silent_ack:
  assumes "system_guarantee_holds st"
    and "system_ack_ok st"
  shows "rop_primary_applied (sys_replication st)"
    and "rop_finished (sys_replication st)"
  using assms
  by (simp_all add: system_guarantee_holds_def system_ack_ok_def
                    replication_may_ack_def)


end

