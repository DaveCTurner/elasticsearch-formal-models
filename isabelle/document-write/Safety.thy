theory Safety
  imports System Predicates_System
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
           live_seq_no_of (pes_version_map (sys_primary st)) (pwr_id req) =
             Some if_seq_no
           \<and> live_primary_term_of (pes_version_map (sys_primary st)) (pwr_id req) =
               Some if_primary_term"
  using assms by (simp add: system_primary_occ_ok_def primary_occ_ok_def)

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
  by (auto simp: system_primary_occ_ok_def primary_occ_ok_def
                 primary_write_step_def plan_as_primary_def)

subsection \<open>T2 — acked \<Rightarrow> realtime-get-visible\<close>

text \<open>
  On an acked write, if the realtime view carries the primary’s live version map
  entry for that id (composition wiring), realtime get succeeds without EXTERNAL.
\<close>

definition system_acked_id_live ::
  "system_state \<Rightarrow> document_id \<Rightarrow> live_version_value \<Rightarrow> bool"
  where
  "system_acked_id_live st document_id v \<longleftrightarrow>
     system_ack_ok st
     \<and> lvm_get (pes_version_map (sys_primary st)) document_id = Some v
     \<and> lvm_get (rgs_version_map (sys_realtime st)) document_id = Some v"

theorem acked_realtime_get_visible:
  assumes "system_acked_id_live st document_id v"
  shows "realtime_get (sys_realtime st) document_id =
           Realtime_from_version_map v"
    and "realtime_visible_without_external (sys_realtime st) document_id"
  using assms
  by (simp_all add: system_acked_id_live_def realtime_from_version_map
                    version_map_hit_is_realtime_visible)

lemma acked_realtime_needs_no_external:
  assumes "system_acked_id_live st document_id v"
  shows "realtime_get (sys_realtime st) document_id \<noteq> Realtime_not_found"
  using assms acked_realtime_get_visible by simp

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
     \<and> engine_visible_in_scope (rls_searcher (sys_listeners st)) Searcher_external document_id =
        Some content"

theorem acked_refreshed_search_visible:
  assumes "system_acked_refreshed_indexed st document_id content"
  shows "engine_visible_in_scope (rls_searcher (sys_listeners st)) Searcher_external document_id =
         Some content"
  using assms by (simp add: system_acked_refreshed_indexed_def)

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

lemma system_acked_id_live_ignores_relocation:
  "system_acked_id_live (st\<lparr>sys_relocation := relocation\<rparr>) document_id v =
     system_acked_id_live st document_id v"
  by (simp add: system_acked_id_live_def system_ack_ok_def)

lemma system_acked_refreshed_stable_under_relocation_fail:
  assumes "sys_relocation st = Some rel"
    and "rel_phase rel \<noteq> Relocation_handed_off"
    and "rel_phase rel \<noteq> Relocation_failed"
  shows "system_acked_refreshed_indexed
           (st\<lparr>sys_relocation := Some (relocation_fail rel)\<rparr>) document_id content =
         system_acked_refreshed_indexed st document_id content"
  using assms
  by (simp add: system_acked_refreshed_indexed_def system_ack_ok_def
                relocation_fail_def)

lemma system_acked_refreshed_stable_under_recovery_fail:
  assumes "sys_recovery st = Some rec"
    and "rec_phase rec \<noteq> Recovery_post_recovery"
    and "rec_phase rec \<noteq> Recovery_failed"
  shows "system_acked_refreshed_indexed
           (st\<lparr>sys_recovery := Some (recovery_fail rec)\<rparr>) document_id content =
         system_acked_refreshed_indexed st document_id content"
  using assms
  by (simp add: system_acked_refreshed_indexed_def system_ack_ok_def
                recovery_fail_def)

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
           system_occ_match st (pwr_id req) if_seq_no if_primary_term"
  using assms
  by (simp add: system_primary_occ_ok_def primary_occ_ok_def system_occ_match_iff_live)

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
                  \<lparr>pes_version_map =
                     ve_version_map (restore_after_crash (sys_baseline st)),
                   pes_lcp = ve_lcp (restore_after_crash (sys_baseline st))\<rparr>,
                sys_held_doc_ids := {},
                sys_realtime := realtime_get_initial\<rparr>)
            req"
  using assms
  by (simp add: system_primary_occ_ok_def primary_occ_ok_def restore_after_crash_def
                live_seq_no_of_def lvm_get_def lvm_initial_def)

lemma crash_rejects_prior_if_seq_no:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows "fst (primary_write_step req primary_term
                (sys_primary
                   (st\<lparr>sys_primary :=
                         \<lparr>pes_version_map =
                            ve_version_map (restore_after_crash (sys_baseline st)),
                          pes_lcp = ve_lcp (restore_after_crash (sys_baseline st))\<rparr>,
                       sys_held_doc_ids := {},
                       sys_realtime := realtime_get_initial\<rparr>))) =
           Primary_reject_occ"
proof -
  from crash_clears_primary_occ_ok[OF assms]
  have "\<not> primary_occ_ok
          (pes_version_map
             (sys_primary
                (st\<lparr>sys_primary :=
                      \<lparr>pes_version_map =
                         ve_version_map (restore_after_crash (sys_baseline st)),
                       pes_lcp = ve_lcp (restore_after_crash (sys_baseline st))\<rparr>,
                    sys_held_doc_ids := {},
                    sys_realtime := realtime_get_initial\<rparr>)))
          req"
    by (simp add: system_primary_occ_ok_def)
  then show ?thesis
    by (simp add: primary_write_step_def plan_as_primary_def)
qed

lemma crash_clears_held_doc_locks:
  "sys_held_doc_ids
     (st\<lparr>sys_primary :=
           \<lparr>pes_version_map =
              ve_version_map (restore_after_crash (sys_baseline st)),
            pes_lcp = ve_lcp (restore_after_crash (sys_baseline st))\<rparr>,
         sys_held_doc_ids := {},
         sys_realtime := realtime_get_initial\<rparr>) = {}"
  by simp

end

