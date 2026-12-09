theory Safety
  imports System Predicates_System Safe_Commit
begin

section \<open>Headline safety theorems\<close>

text \<open>
  T3 (M18): seqno OCC on the primary path of the composed system. T2/T1 follow
  in M19/M20.
\<close>

subsection \<open>T3 — seqno OCC\<close>

definition system_primary_occ_ok ::
  "system_state \<Rightarrow> primary_write_request \<Rightarrow> bool"
  where
  "system_primary_occ_ok st req \<longleftrightarrow>
     primary_occ_ok (pes_version_map (sys_primary st)) req"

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
    by (simp add: system_primary_occ_ok_def primary_write_step_def plan_as_primary_def
             split: prod.splits)
  show "\<not> system_primary_occ_ok st req \<longrightarrow>
          snd (snd (primary_write_step req primary_term (sys_primary st))) =
            sys_primary st
          \<and> fst (snd (primary_write_step req primary_term (sys_primary st))) = None"
    by (simp add: system_primary_occ_ok_def primary_write_step_def plan_as_primary_def)
  show "system_primary_occ_ok st req \<longrightarrow>
          fst (primary_write_step req primary_term (sys_primary st)) = Primary_accept
          \<and> fst (snd (primary_write_step req primary_term (sys_primary st))) =
               Some (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)"
    by (simp add: system_primary_occ_ok_def primary_write_step_def plan_as_primary_def
                  apply_primary_accept_def lcp_generate_seq_no_def Let_def
           split: prod.splits)
qed

lemma seqno_occ_matches_live_version:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows "system_primary_occ_ok st req \<longleftrightarrow>
           \<not> live_not_found_or_deleted (pes_version_map (sys_primary st)) (pwr_id req)
           \<and> live_seq_no_of (pes_version_map (sys_primary st)) (pwr_id req) =
             Some if_seq_no
           \<and> live_primary_term_of (pes_version_map (sys_primary st)) (pwr_id req) =
               Some if_primary_term
           \<and> primary_version_ok (pes_version_map (sys_primary st)) req"
  using assms
  by (simp add: system_primary_occ_ok_def primary_occ_ok_def primary_if_seq_ok_def)

lemma seqno_occ_rejects_if_seq_on_deleted_or_missing:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
    and "live_not_found_or_deleted (pes_version_map (sys_primary st)) (pwr_id req)"
  shows "\<not> system_primary_occ_ok st req"
    and "fst (primary_write_step req primary_term (sys_primary st)) =
           Primary_reject_occ"
  using assms
  by (auto simp: system_primary_occ_ok_def primary_occ_ok_def primary_if_seq_ok_def
                 primary_write_step_def plan_as_primary_def)

lemma seqno_occ_rejects_stale_primary_term:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
    and "live_seq_no_of (pes_version_map (sys_primary st)) (pwr_id req) =
           Some if_seq_no"
    and "live_primary_term_of (pes_version_map (sys_primary st)) (pwr_id req) =
           Some live_term"
    and "live_term \<noteq> if_primary_term"
  shows "\<not> system_primary_occ_ok st req"
    and "fst (primary_write_step req primary_term (sys_primary st)) =
           Primary_reject_occ"
  using assms
  by (auto simp: system_primary_occ_ok_def primary_occ_ok_def primary_if_seq_ok_def
                 primary_write_step_def plan_as_primary_def)

text \<open>
  M82 / FIDELITY_GAPS A2: T3 consequences beyond unfolding \<^verbatim>\<open>plan_as_primary\<close> —
  live-match characterization, fresh seqno, last-write relation, and System
  write fencing by operation primary term.
\<close>

lemma seqno_occ_iff_live_match:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows "system_primary_occ_ok st req \<longleftrightarrow>
           \<not> live_not_found_or_deleted (pes_version_map (sys_primary st)) (pwr_id req)
           \<and> live_seq_no_of (pes_version_map (sys_primary st)) (pwr_id req) =
                Some if_seq_no
           \<and> live_primary_term_of (pes_version_map (sys_primary st)) (pwr_id req) =
                Some if_primary_term
           \<and> primary_version_ok (pes_version_map (sys_primary st)) req"
  using assms by (rule seqno_occ_matches_live_version)

lemma seqno_occ_accept_assigns_fresh_seq_no:
  assumes "system_primary_occ_ok st req"
  shows "fst (snd (primary_write_step req primary_term (sys_primary st))) =
           Some (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)"
    and "lcp_max_seq_no (pes_lcp (sys_primary st))
           < lcp_max_seq_no
               (pes_lcp (snd (snd (primary_write_step req primary_term (sys_primary st)))))"
proof -
  from assms show
    "fst (snd (primary_write_step req primary_term (sys_primary st))) =
       Some (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)"
    by (simp add: system_primary_occ_ok_def primary_write_step_def plan_as_primary_def
                  apply_primary_accept_def lcp_generate_seq_no_def Let_def
           split: prod.splits)
  from assms have
    "lcp_max_seq_no
       (pes_lcp (snd (snd (primary_write_step req primary_term (sys_primary st)))))
     ≥ lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
    by (simp add: system_primary_occ_ok_def primary_write_step_def plan_as_primary_def
                  apply_primary_accept_def lcp_generate_seq_no_def
                  lcp_mark_processed_def Let_def split: prod.splits)
  then show
    "lcp_max_seq_no (pes_lcp (sys_primary st))
       < lcp_max_seq_no
           (pes_lcp (snd (snd (primary_write_step req primary_term (sys_primary st)))))"
    by simp
qed

lemma seqno_occ_accept_updates_live_index:
  assumes "system_primary_occ_ok st req"
    and "pwr_kind req = Primary_index"
    and "fst (primary_auto_id_step req (pes_auto_id (sys_primary st)))
           \<noteq> Some Lucene_add_document"
  shows "live_seq_no_of
           (pes_version_map
              (snd (snd (primary_write_step req primary_term (sys_primary st)))))
           (pwr_id req)
         = Some (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)"
    and "live_primary_term_of
           (pes_version_map
              (snd (snd (primary_write_step req primary_term (sys_primary st)))))
           (pwr_id req)
         = Some primary_term"
  using assms primary_accept_updates_live_version
  by (auto simp: system_primary_occ_ok_def live_seq_no_of_def live_primary_term_of_def
                 live_version_value.simps)

lemma seqno_occ_accept_updates_live_delete:
  assumes "system_primary_occ_ok st req"
    and "pwr_kind req = Primary_delete"
  shows "live_seq_no_of
           (pes_version_map
              (snd (snd (primary_write_step req primary_term (sys_primary st)))))
           (pwr_id req)
         = Some (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)"
    and "live_primary_term_of
           (pes_version_map
              (snd (snd (primary_write_step req primary_term (sys_primary st)))))
           (pwr_id req)
         = Some primary_term"
  using assms
  by (simp_all add: system_primary_occ_ok_def primary_write_step_def plan_as_primary_def
                    apply_primary_accept_def lcp_generate_seq_no_def lvm_put_delete_def
                    lvm_get_def lvm_get_for_write_def live_seq_no_of_def
                    live_primary_term_of_def Let_def split: prod.splits)

lemma stale_operation_term_not_bounded:
  assumes "pts_operation (sys_terms st) < pt"
  shows "\<not> primary_op_term_bounded pt (sys_terms st)"
  using assms by (simp add: primary_op_term_bounded_def)

text \<open>
  The System write alphabet exposes accepts only through
  \<^term>\<open>sys_primary_write_locked\<close>, whose premise requires
  \<^term>\<open>primary_op_term_bounded\<close>. A term above the operation primary term
  therefore cannot enable that step (M76 fence; README T3 “no stale-term
  accepts after disruption” at the composition boundary).
\<close>

lemma primary_write_locked_only_with_term_bound:
  assumes "holds_doc_id_lock (sys_held_doc_ids st) (pwr_id req)"
    and "op_active (sys_permits st) > 0"
    and "primary_op_term_bounded pt (sys_terms st)"
    and "primary_append_only_fresh req (sys_primary st)"
  shows "system_step st (system_apply_primary_write req pt st)"
  by (rule primary_write_locked_intro[OF assms])

lemma primary_write_locked_requires_term_bound_premise:
  assumes "pts_operation (sys_terms st) < pt"
  shows "\<not> (holds_doc_id_lock (sys_held_doc_ids st) (pwr_id req)
            \<and> op_active (sys_permits st) > 0
            \<and> primary_op_term_bounded pt (sys_terms st))"
  using assms stale_operation_term_not_bounded by blast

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

lemma acked_write_reachable:
  fixes required :: nat and gcp :: seq_no and t :: primary_term
    and cs :: cluster_state and d :: document_id and c :: document_content
    and orig :: operation_origin
  shows "\<exists>st w. system_reachable st \<and> w \<in> sys_acked_writes st
                \<and> wr_id w = d \<and> wr_kind w = Primary_index \<and> wr_content w = c
                \<and> system_realtime_get st d = Realtime_from_internal c"
proof -
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c\<rparr>"
  define w where "w = write_receipt_of req 0"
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
    show "primary_op_term_bounded t (sys_terms s2)"
      by (simp add: s2_simps primary_op_term_bounded_def primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s2)"
      by (simp add: primary_append_only_fresh_def req_def primary_auto_id_step_def
                    plan_auto_id_index_mode_def can_optimize_add_document_def
                    has_auto_generated_id_def)
  qed
  with r2 have r3: "system_reachable s3"
    by (rule document_write_system.reachable_step)
  have occ: "primary_occ_ok (pes_version_map (sys_primary s2)) req"
    by (simp add: s2_simps req_def primary_occ_ok_def primary_if_seq_ok_def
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
  from acked_realtime_get_visible_on_reachable[OF r5 acked5] acc5
  have "system_realtime_get s5 (wr_id w) = write_get_result w"
    by auto
  then have "system_realtime_get s5 d = Realtime_from_internal c"
    by (simp add: w_def write_receipt_of_def write_get_result_def req_def)
  moreover have "wr_id w = d" "wr_kind w = Primary_index" "wr_content w = c"
    by (simp_all add: w_def write_receipt_of_def req_def)
  ultimately show ?thesis
    using r5 acked5 by blast
qed

subsection \<open>T1 — acked + refreshed \<Rightarrow> search-visible\<close>

text \<open>
  After an acked write that is indexed into the engine searcher history and an
  EXTERNAL refresh (IMMEDIATE / completed WAIT_UNTIL), the id is EXTERNAL-visible.
\<close>

definition system_acked_refreshed_indexed ::
  "system_state \<Rightarrow> document_id \<Rightarrow> document_content \<Rightarrow> bool"
  where
  "system_acked_refreshed_indexed st document_id content \<longleftrightarrow>
     system_ack_ok st
     \<and> rls_allowed (sys_listeners st)
     \<and> (\<exists>g. esh_last_change_gen (rls_searcher (sys_listeners st)) document_id = Some g
          \<and> g < es_external_generation (esh_searcher (rls_searcher (sys_listeners st)))
          \<and> lucene_docs (es_store (esh_searcher (rls_searcher (sys_listeners st))))
                document_id = Some content)"

theorem acked_refreshed_search_visible:
  assumes "system_acked_refreshed_indexed st document_id content"
  shows "engine_visible_in_scope (rls_searcher (sys_listeners st)) Searcher_external document_id =
         Some content"
  using assms
  by (auto simp: system_acked_refreshed_indexed_def engine_visible_in_scope_def
                 scope_generation_def lucene_visible_at_reader_def)

lemma primary_index_then_refresh_establishes_t1:
  assumes "primary_occ_ok (pes_version_map (sys_primary st)) req"
    and "pwr_kind req = Primary_index"
    and "rls_allowed (sys_listeners st)"
    and "system_ack_ok
           (st\<lparr>sys_primary := sys_primary (system_apply_primary_write req pt st),
               sys_realtime := sys_realtime (system_apply_primary_write req pt st),
               sys_listeners :=
                 public_shard_refresh
                   (sys_listeners (system_apply_primary_write req pt st))\<rparr>)"
  shows "system_acked_refreshed_indexed
           (st\<lparr>sys_primary := sys_primary (system_apply_primary_write req pt st),
               sys_realtime := sys_realtime (system_apply_primary_write req pt st),
               sys_listeners :=
                 public_shard_refresh
                   (sys_listeners (system_apply_primary_write req pt st))\<rparr>)
           (pwr_id req) (pwr_content req)"
proof -
  let ?st1 = "system_apply_primary_write req pt st"
  let ?listeners = "public_shard_refresh (sys_listeners ?st1)"
  let ?st2 = "st\<lparr>sys_primary := sys_primary ?st1,
                 sys_realtime := sys_realtime ?st1,
                 sys_listeners := ?listeners\<rparr>"
  from assms(1-3) have
    vis: "engine_visible_in_scope (rls_searcher ?listeners) Searcher_external (pwr_id req) =
            Some (pwr_content req)"
    by (rule system_index_write_then_refresh_external_visible)
  from vis have
    "\<exists>g. esh_last_change_gen (rls_searcher ?listeners) (pwr_id req) = Some g
       \<and> g < es_external_generation (esh_searcher (rls_searcher ?listeners))
       \<and> lucene_docs (es_store (esh_searcher (rls_searcher ?listeners))) (pwr_id req) =
           Some (pwr_content req)"
    by (auto simp: engine_visible_in_scope_def scope_generation_def
                   lucene_visible_at_reader_def split: option.splits if_splits)
  moreover from assms(3) have "rls_allowed ?listeners"
    by (simp add: system_apply_primary_write_preserves_allowed
                  public_shard_refresh_preserves_allowed)
  ultimately show ?thesis
    using assms(4)
    by (simp add: system_acked_refreshed_indexed_def)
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

lemma system_acked_refreshed_stable_under_relocation_fail:
  assumes "sys_relocation st = Some rel"
    and "rel_phase rel \<noteq> Relocation_handed_off"
    and "rel_phase rel \<noteq> Relocation_failed"
  shows "system_acked_refreshed_indexed
           (st\<lparr>sys_relocation := Some (relocation_fail rel)\<rparr>) document_id content =
         system_acked_refreshed_indexed st document_id content"
  using assms
  by (simp add: system_acked_refreshed_indexed_def relocation_fail_def)

lemma system_acked_refreshed_stable_under_recovery_fail:
  assumes "sys_recovery st = Some rec"
    and "rec_phase rec \<noteq> Recovery_post_recovery"
    and "rec_phase rec \<noteq> Recovery_failed"
  shows "system_acked_refreshed_indexed
           (st\<lparr>sys_recovery := Some (recovery_fail rec)\<rparr>) document_id content =
         system_acked_refreshed_indexed st document_id content"
  using assms
  by (simp add: system_acked_refreshed_indexed_def recovery_fail_def)

subsection \<open>T3 across disruption (M41)\<close>

text \<open>
  Seqno OCC remains a property of the primary live map on reachable states,
  including under Phase G disruption steps that do not rewrite that map.
  Crash clears the map, so prior ifSeqNo/ifPrimaryTerm matches fail.
\<close>

theorem seqno_occ_correct_on_reachable:
  fixes st :: system_state
    and req :: primary_write_request
    and primary_term :: primary_term
  assumes "system_reachable st"
    and "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows
    "(fst (primary_write_step req primary_term (sys_primary st)) = Primary_accept)
     \<longleftrightarrow> system_primary_occ_ok st req"
    and
    "(\<not> system_primary_occ_ok st req \<longrightarrow>
        snd (snd (primary_write_step req primary_term (sys_primary st))) =
          sys_primary st
        \<and> fst (snd (primary_write_step req primary_term (sys_primary st))) = None)"
    and
    "(system_primary_occ_ok st req \<longrightarrow>
        fst (primary_write_step req primary_term (sys_primary st)) = Primary_accept
        \<and> fst (snd (primary_write_step req primary_term (sys_primary st))) =
             Some (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1))"
  using assms(2,3) by (rule seqno_occ_correct)+

lemma system_primary_occ_ok_iff_occ_match:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows "system_primary_occ_ok st req \<longleftrightarrow>
           \<not> live_not_found_or_deleted (pes_version_map (sys_primary st)) (pwr_id req)
           \<and> system_occ_match st (pwr_id req) if_seq_no if_primary_term
           \<and> primary_version_ok (pes_version_map (sys_primary st)) req"
  using assms
  by (simp add: system_primary_occ_ok_def primary_occ_ok_def primary_if_seq_ok_def
                system_occ_match_iff_live)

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

lemma crash_clears_primary_occ_ok:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows "\<not> system_primary_occ_ok
            (st\<lparr>sys_primary :=
                  \<lparr>pes_version_map = ve_version_map (restore_after_crash (sys_baseline st)),
                   pes_lcp = ve_lcp (restore_after_crash (sys_baseline st)),
                   pes_auto_id = ve_auto_id (restore_after_crash (sys_baseline st)),
                   pes_lucene = ve_lucene (restore_after_crash (sys_baseline st)),
                   pes_translog = ve_translog (restore_after_crash (sys_baseline st)),
                   pes_msu = msu_initial,
                   pes_last_translog_loc = None\<rparr>,
                sys_held_doc_ids := {},
                sys_realtime := realtime_get_initial\<rparr>)
            req"
  using assms
  by (simp add: system_primary_occ_ok_def primary_occ_ok_def primary_if_seq_ok_def
                restore_after_crash_def live_seq_no_of_def live_primary_term_of_def
                lvm_get_def lvm_get_for_write_def lvm_initial_def
                version_lookup_empty_def)

lemma crash_rejects_prior_if_seq_no:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows "fst (primary_write_step req primary_term
                \<lparr>pes_version_map = ve_version_map (restore_after_crash (sys_baseline st)),
                   pes_lcp = ve_lcp (restore_after_crash (sys_baseline st)),
                   pes_auto_id = ve_auto_id (restore_after_crash (sys_baseline st)),
                   pes_lucene = ve_lucene (restore_after_crash (sys_baseline st)),
                   pes_translog = ve_translog (restore_after_crash (sys_baseline st)),
                   pes_msu = msu_initial,
                   pes_last_translog_loc = None\<rparr>) =
           Primary_reject_occ"
  using assms
  by (simp add: primary_write_step_def plan_as_primary_def primary_occ_ok_def
                primary_if_seq_ok_def restore_after_crash_def live_seq_no_of_def
                live_primary_term_of_def lvm_get_def lvm_get_for_write_def
                lvm_initial_def version_lookup_empty_def)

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
  Acked + EXTERNAL-refreshed content remains search-visible on reachable states.
  Disruption that leaves listeners/ack alone preserves T1; failed copies do not
  serve search; search-visible implies refreshed_for.
\<close>

theorem acked_refreshed_search_visible_on_reachable:
  assumes "system_reachable st"
    and idx: "system_acked_refreshed_indexed st document_id content"
  shows "engine_visible_in_scope (rls_searcher (sys_listeners st)) Searcher_external document_id =
           Some content"
    and "system_search_visible st document_id content"
    and "system_refreshed_for st document_id"
proof -
  from idx show
    "engine_visible_in_scope (rls_searcher (sys_listeners st)) Searcher_external document_id =
       Some content"
    by (rule acked_refreshed_search_visible)
  from idx have vis:
    "engine_visible_in_scope (rls_searcher (sys_listeners st)) Searcher_external document_id =
       Some content"
    by (rule acked_refreshed_search_visible)
  from idx have allowed: "rls_allowed (sys_listeners st)"
    by (simp add: system_acked_refreshed_indexed_def)
  from allowed vis show "system_search_visible st document_id content"
    by (simp add: system_search_visible_def)
  from allowed vis show "system_refreshed_for st document_id"
    by (simp add: system_refreshed_for_def)
qed

lemma system_acked_refreshed_implies_refined:
  assumes "system_acked_refreshed_indexed st document_id content"
  shows "system_acked st"
    and "system_search_visible st document_id content"
    and "system_refreshed_for st document_id"
proof -
  from assms show "system_acked st"
    by (simp add: system_acked_refreshed_indexed_def system_acked_def)
  from assms have vis:
    "engine_visible_in_scope (rls_searcher (sys_listeners st)) Searcher_external document_id =
       Some content"
    by (rule acked_refreshed_search_visible)
  from assms have allowed: "rls_allowed (sys_listeners st)"
    by (simp add: system_acked_refreshed_indexed_def)
  from allowed vis show "system_search_visible st document_id content"
    by (simp add: system_search_visible_def)
  from allowed vis show "system_refreshed_for st document_id"
    by (simp add: system_refreshed_for_def)
qed

lemma system_acked_refreshed_stable_under_messages:
  "system_acked_refreshed_indexed (st\<lparr>sys_messages := b\<rparr>) document_id content =
     system_acked_refreshed_indexed st document_id content"
  by (simp add: system_acked_refreshed_indexed_def)

lemma system_acked_refreshed_stable_under_baseline:
  "system_acked_refreshed_indexed (st\<lparr>sys_baseline := b\<rparr>) document_id content =
     system_acked_refreshed_indexed st document_id content"
  by (simp add: system_acked_refreshed_indexed_def)

lemma system_acked_refreshed_stable_under_cs_observer_set:
  "system_acked_refreshed_indexed (system_set_cs_observer st obs) document_id content =
     system_acked_refreshed_indexed st document_id content"
proof -
  have "system_ack_ok (system_set_cs_observer st obs) = system_ack_ok st"
    by simp
  then show ?thesis
    by (simp add: system_acked_refreshed_indexed_def system_set_cs_observer_def)
qed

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

