theory Relocation
  imports Engine_Searcher Refresh_Listeners Replication_Tracker
begin

section \<open>Relocation\<close>

text \<open>
  Relocation handoff (pin \<^verbatim>\<open>IndexShard.relocated\<close>): block/drain in-flight
  writes, force refreshes, then \<^verbatim>\<open>ReplicationTracker\<close> primary-context
  handoff (M32). Abort before handoff leaves primary mode set; out-of-phase
  steps are no-ops (M23).
\<close>

datatype relocation_phase =
    Relocation_idle
  | Relocation_blocked
  | Relocation_drained
  | Relocation_refreshed
  | Relocation_handoff_started
  | Relocation_handed_off
  | Relocation_failed

record relocation_state =
  rel_phase :: relocation_phase
  rel_searcher :: engine_searcher_with_history
  rel_listeners :: refresh_listeners_state
  rel_primary_mode :: bool
  rel_inflight :: nat
  rel_tracker :: replication_tracker
  rel_handoff_target :: "allocation_id option"

definition relocation_initial ::
  "engine_searcher_with_history \<Rightarrow> refresh_listeners_state \<Rightarrow> seq_no \<Rightarrow>
     relocation_state"
  where
  "relocation_initial searcher listeners initial_gcp =
     \<lparr>
       rel_phase          = Relocation_idle,
       rel_searcher       = searcher,
       rel_listeners      = listeners,
       rel_primary_mode   = True,
       rel_inflight       = 0,
       rel_tracker        = replication_tracker_initial initial_gcp,
       rel_handoff_target = None
     \<rparr>"

definition relocation_begin_write :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_begin_write st =
     (if rel_phase st \<noteq> Relocation_idle \<or> \<not> rel_primary_mode st then st
      else st\<lparr>rel_inflight := Suc (rel_inflight st)\<rparr>)"

definition relocation_end_write :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_end_write st =
     (if rel_inflight st = 0 then st
      else st\<lparr>rel_inflight := rel_inflight st - 1\<rparr>)"

definition relocation_block_operations :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_block_operations st =
     (if rel_phase st \<noteq> Relocation_idle then st
      else st\<lparr>rel_phase := Relocation_blocked\<rparr>)"

definition relocation_drain :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_drain st =
     (if rel_phase st \<noteq> Relocation_blocked \<or> rel_inflight st \<noteq> 0 then st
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

definition relocation_start_handoff ::
  "allocation_id \<Rightarrow> relocation_state \<Rightarrow> relocation_state"
  where
  "relocation_start_handoff target st =
     (if rel_phase st \<noteq> Relocation_refreshed \<or> \<not> rel_primary_mode st then st
      else st\<lparr>
        rel_phase          := Relocation_handoff_started,
        rel_handoff_target := Some target
      \<rparr>)"

definition relocation_complete_handoff :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_complete_handoff st =
     (if rel_phase st \<noteq> Relocation_handoff_started then st
      else st\<lparr>
        rel_phase        := Relocation_handed_off,
        rel_primary_mode := False
      \<rparr>)"

definition relocation_abort_handoff :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_abort_handoff st =
     (if rel_phase st \<noteq> Relocation_handoff_started then st
      else st\<lparr>
        rel_phase          := Relocation_refreshed,
        rel_handoff_target := None
      \<rparr>)"

definition relocation_handoff :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_handoff st = relocation_complete_handoff st"

lemma relocation_begin_write_increases:
  assumes "rel_phase st = Relocation_idle"
    and "rel_primary_mode st"
  shows "rel_inflight (relocation_begin_write st) = Suc (rel_inflight st)"
  using assms by (simp add: relocation_begin_write_def)

lemma relocation_end_write_decreases:
  assumes "rel_inflight st = Suc n"
  shows "rel_inflight (relocation_end_write st) = n"
  using assms by (simp add: relocation_end_write_def)

lemma relocation_drain_requires_zero_inflight:
  assumes "rel_phase st = Relocation_blocked"
    and "rel_inflight st = 0"
  shows "rel_phase (relocation_drain st) = Relocation_drained"
  using assms by (simp add: relocation_drain_def)

lemma relocation_drain_blocked_while_inflight:
  assumes "rel_phase st = Relocation_blocked"
    and "rel_inflight st \<noteq> 0"
  shows "relocation_drain st = st"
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

lemma relocation_start_handoff_sets_target:
  assumes "rel_phase st = Relocation_refreshed"
    and "rel_primary_mode st"
  shows "rel_phase (relocation_start_handoff target st) = Relocation_handoff_started"
    and "rel_handoff_target (relocation_start_handoff target st) = Some target"
  using assms by (simp_all add: relocation_start_handoff_def)

lemma relocation_complete_handoff_leaves_primary:
  assumes "rel_phase st = Relocation_handoff_started"
  shows "rel_phase (relocation_complete_handoff st) = Relocation_handed_off"
    and "\<not> rel_primary_mode (relocation_complete_handoff st)"
  using assms by (simp_all add: relocation_complete_handoff_def)

lemma relocation_abort_handoff_restores_refreshed:
  assumes "rel_phase st = Relocation_handoff_started"
  shows "rel_phase (relocation_abort_handoff st) = Relocation_refreshed"
    and "rel_primary_mode (relocation_abort_handoff st) = rel_primary_mode st"
    and "rel_handoff_target (relocation_abort_handoff st) = None"
  using assms by (simp_all add: relocation_abort_handoff_def)

lemma relocation_order_block_drain_refresh_handoff:
  assumes "rel_phase st = Relocation_idle"
    and "rel_inflight st = 0"
    and "rel_primary_mode st"
  shows "rel_phase
           (relocation_complete_handoff
              (relocation_start_handoff target
                 (relocation_force_refreshes
                    (relocation_drain (relocation_block_operations st))))) =
         Relocation_handed_off"
  using assms
  by (simp add: relocation_block_operations_def relocation_drain_def
                relocation_force_refreshes_def relocation_start_handoff_def
                relocation_complete_handoff_def fire_covered_listeners_def
                engine_refresh_external_tracked_def Let_def)

subsection \<open>Faults (abort / out-of-phase)\<close>

definition relocation_fail :: "relocation_state \<Rightarrow> relocation_state" where
  "relocation_fail st =
     (if rel_phase st = Relocation_handed_off \<or> rel_phase st = Relocation_failed
      then st
      else st\<lparr>rel_phase := Relocation_failed\<rparr>)"

lemma relocation_block_out_of_phase:
  assumes "rel_phase st \<noteq> Relocation_idle"
  shows "relocation_block_operations st = st"
  using assms by (simp add: relocation_block_operations_def)

lemma relocation_drain_out_of_phase:
  assumes "rel_phase st \<noteq> Relocation_blocked"
  shows "relocation_drain st = st"
  using assms by (simp add: relocation_drain_def)

lemma relocation_force_refreshes_out_of_phase:
  assumes "rel_phase st \<noteq> Relocation_drained"
  shows "relocation_force_refreshes st = st"
  using assms by (simp add: relocation_force_refreshes_def)

lemma relocation_complete_handoff_out_of_phase:
  assumes "rel_phase st \<noteq> Relocation_handoff_started"
  shows "relocation_complete_handoff st = st"
  using assms by (simp add: relocation_complete_handoff_def)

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

lemma fail_after_block_keeps_primary:
  assumes "rel_phase st = Relocation_idle"
    and "rel_primary_mode st"
  shows "rel_primary_mode
           (relocation_fail (relocation_block_operations st))"
    and "rel_phase
           (relocation_fail (relocation_block_operations st)) = Relocation_failed"
  using assms
  by (simp_all add: relocation_block_operations_def relocation_fail_def)

lemma fail_after_refresh_keeps_external_advance:
  assumes "rel_phase st = Relocation_idle"
    and "rel_inflight st = 0"
  shows "es_external_generation
           (esh_searcher (rel_searcher
              (relocation_fail
                 (relocation_force_refreshes
                    (relocation_drain (relocation_block_operations st)))))) =
         Suc (lucene_reader_generation
                (es_store (esh_searcher (rel_searcher st))))"
    and "rel_primary_mode
           (relocation_fail
              (relocation_force_refreshes
                 (relocation_drain (relocation_block_operations st)))) =
         rel_primary_mode st"
  using assms
  by (simp_all add: relocation_block_operations_def relocation_drain_def
                    relocation_force_refreshes_def relocation_fail_def
                    engine_refresh_external_tracked_def engine_refresh_external_def
                    lucene_refresh_def fire_covered_listeners_def Let_def)

end
