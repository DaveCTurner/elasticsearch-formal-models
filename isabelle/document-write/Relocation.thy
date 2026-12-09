theory Relocation
  imports Engine_Searcher Refresh_Listeners
begin

section \<open>Relocation shell\<close>

text \<open>
  Relocation handoff (pin \<^verbatim>\<open>IndexShard.relocated\<close>): drain → force refreshes →
  context handoff. Abort before handoff leaves primary mode set; out-of-phase
  steps are no-ops (M23).
\<close>

datatype relocation_phase =
    Relocation_idle
  | Relocation_drained
  | Relocation_refreshed
  | Relocation_handed_off
  | Relocation_failed

record relocation_state =
  rel_phase :: relocation_phase
  rel_searcher :: engine_searcher_with_history
  rel_listeners :: refresh_listeners_state
  rel_primary_mode :: bool

definition relocation_initial ::
  "engine_searcher_with_history \<Rightarrow> refresh_listeners_state \<Rightarrow> relocation_state"
  where
  "relocation_initial searcher listeners =
     \<lparr>
       rel_phase        = Relocation_idle,
       rel_searcher     = searcher,
       rel_listeners    = listeners,
       rel_primary_mode = True
     \<rparr>"

definition relocation_drain :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_drain st =
     (if rel_phase st \<noteq> Relocation_idle then st
      else st\<lparr>rel_phase := Relocation_drained\<rparr>)"

definition relocation_force_refreshes :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_force_refreshes st =
     (if rel_phase st \<noteq> Relocation_drained then st
      else
        let searcher' = engine_refresh_external_tracked (rel_searcher st);
            listeners' = fire_covered_listeners
                           (rel_listeners st\<lparr>rls_searcher := searcher'\<rparr>)
        in st\<lparr>
          rel_phase     := Relocation_refreshed,
          rel_searcher  := searcher',
          rel_listeners := listeners'
        \<rparr>)"

definition relocation_handoff :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_handoff st =
     (if rel_phase st \<noteq> Relocation_refreshed then st
      else st\<lparr>rel_phase := Relocation_handed_off, rel_primary_mode := False\<rparr>)"

lemma relocation_drain_from_idle:
  assumes "rel_phase st = Relocation_idle"
  shows "rel_phase (relocation_drain st) = Relocation_drained"
  using assms by (simp add: relocation_drain_def)

lemma relocation_force_refreshes_advances_external:
  assumes "rel_phase st = Relocation_drained"
  shows "rel_phase (relocation_force_refreshes st) = Relocation_refreshed"
    and "es_external_generation
           (esh_searcher (rel_searcher (relocation_force_refreshes st))) =
         Suc (lucene_reader_generation
                (es_store (esh_searcher (rel_searcher st))))"
  using assms
  by (simp_all add: relocation_force_refreshes_def
                    engine_refresh_external_tracked_def engine_refresh_external_def
                    lucene_refresh_def fire_covered_listeners_def Let_def)

lemma relocation_handoff_leaves_primary:
  assumes "rel_phase st = Relocation_refreshed"
  shows "rel_phase (relocation_handoff st) = Relocation_handed_off"
    and "\<not> rel_primary_mode (relocation_handoff st)"
  using assms by (simp_all add: relocation_handoff_def)

lemma relocation_order_drain_refresh_handoff:
  assumes "rel_phase st = Relocation_idle"
  shows "rel_phase
           (relocation_handoff
              (relocation_force_refreshes (relocation_drain st))) =
         Relocation_handed_off"
  using assms
  by (simp add: relocation_drain_def relocation_force_refreshes_def
                relocation_handoff_def fire_covered_listeners_def
                engine_refresh_external_tracked_def Let_def)

subsection \<open>Faults (abort / out-of-phase)\<close>

definition relocation_fail :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_fail st =
     (if rel_phase st = Relocation_handed_off \<or> rel_phase st = Relocation_failed
      then st
      else st\<lparr>rel_phase := Relocation_failed\<rparr>)"

lemma relocation_drain_out_of_phase:
  assumes "rel_phase st \<noteq> Relocation_idle"
  shows "relocation_drain st = st"
  using assms by (simp add: relocation_drain_def)

lemma relocation_force_refreshes_out_of_phase:
  assumes "rel_phase st \<noteq> Relocation_drained"
  shows "relocation_force_refreshes st = st"
  using assms by (simp add: relocation_force_refreshes_def)

lemma relocation_handoff_out_of_phase:
  assumes "rel_phase st \<noteq> Relocation_refreshed"
  shows "relocation_handoff st = st"
  using assms by (simp add: relocation_handoff_def)

lemma relocation_fail_before_handoff:
  assumes "rel_phase st \<noteq> Relocation_handed_off"
    and "rel_phase st \<noteq> Relocation_failed"
  shows "rel_phase (relocation_fail st) = Relocation_failed"
    and "rel_primary_mode (relocation_fail st) = rel_primary_mode st"
    and "rel_searcher (relocation_fail st) = rel_searcher st"
  using assms by (simp_all add: relocation_fail_def)

lemma relocation_fail_preserves_handoff:
  assumes "rel_phase st = Relocation_handed_off"
  shows "relocation_fail st = st"
  using assms by (simp add: relocation_fail_def)

lemma relocation_fail_idempotent:
  assumes "rel_phase st = Relocation_failed"
  shows "relocation_fail st = st"
  using assms by (simp add: relocation_fail_def)

lemma fail_after_drain_keeps_primary:
  assumes "rel_phase st = Relocation_idle"
    and "rel_primary_mode st"
  shows "rel_primary_mode (relocation_fail (relocation_drain st))"
    and "rel_phase (relocation_fail (relocation_drain st)) = Relocation_failed"
  using assms by (simp_all add: relocation_drain_def relocation_fail_def)

lemma fail_after_refresh_keeps_external_advance:
  assumes "rel_phase st = Relocation_idle"
  shows "es_external_generation
           (esh_searcher (rel_searcher
              (relocation_fail
                 (relocation_force_refreshes (relocation_drain st))))) =
         Suc (lucene_reader_generation
                (es_store (esh_searcher (rel_searcher st))))"
    and "rel_primary_mode
           (relocation_fail
              (relocation_force_refreshes (relocation_drain st))) =
         rel_primary_mode st"
  using assms
  by (simp_all add: relocation_drain_def relocation_force_refreshes_def
                    relocation_fail_def engine_refresh_external_tracked_def
                    engine_refresh_external_def lucene_refresh_def
                    fire_covered_listeners_def Let_def)

end

