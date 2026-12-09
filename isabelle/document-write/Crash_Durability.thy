theory Crash_Durability
  imports Lucene Translog Local_Checkpoint_Tracker Live_Version_Map Auto_Id
begin

section \<open>A4 crash / durability\<close>

text \<open>
  Assumption A4 (M38): a crash loses non-durable engine state. The recovery
  baseline is flushed Lucene plus the synced translog frontier; volatile
  version-map / unsynced translog ops / unflushed reader advances are dropped.
  M47: durable baseline also carries \<open>MAX_UNSAFE_AUTO_ID_TIMESTAMP_COMMIT_ID\<close>.
\<close>

record durable_baseline =
  db_lucene :: lucene_store
  db_translog :: translog
  db_lcp_persisted :: seq_no
  db_max_unsafe_auto_id :: auto_id_timestamp

record volatile_engine =
  ve_lucene :: lucene_store
  ve_translog :: translog
  ve_version_map :: live_version_map
  ve_lcp :: local_checkpoint_tracker
  ve_auto_id :: auto_id_state

definition durable_baseline_of :: "volatile_engine \<Rightarrow> durable_baseline" where
  "durable_baseline_of ve =
     \<lparr>
       db_lucene =
         lucene_flush (ve_lucene ve)
           \<lparr>lucene_reader_generation :=
              lucene_flushed_generation (lucene_flush (ve_lucene ve)),
            lucene_docs := lucene_docs (ve_lucene ve)\<rparr>,
       db_translog = ve_translog ve,
       db_lcp_persisted = lcp_persisted_checkpoint (ve_lcp ve),
       db_max_unsafe_auto_id = auto_id_commit_userdata (ve_auto_id ve)
     \<rparr>"

text \<open>
  Snapshot the durable point: Lucene as of flush (reader reset to flushed gen),
  translog as currently synced frontier (caller should sync first), persisted LCP,
  and maxUnsafe auto-id commit userData.
\<close>

definition capture_baseline :: "volatile_engine \<Rightarrow> durable_baseline" where
  "capture_baseline ve =
     \<lparr>
       db_lucene =
         (let flushed = lucene_flush (ve_lucene ve)
          in flushed\<lparr>lucene_reader_generation := lucene_flushed_generation flushed\<rparr>),
       db_translog = ve_translog ve,
       db_lcp_persisted = lcp_persisted_checkpoint (ve_lcp ve),
       db_max_unsafe_auto_id = auto_id_commit_userdata (ve_auto_id ve)
     \<rparr>"

definition restore_after_crash :: "durable_baseline \<Rightarrow> volatile_engine" where
  "restore_after_crash db =
     \<lparr>
       ve_lucene = db_lucene db,
       ve_translog = db_translog db,
       ve_version_map = lvm_initial,
       ve_lcp =
         lcp_initial\<lparr>
           lcp_max_seq_no := db_lcp_persisted db,
           lcp_processed_checkpoint := db_lcp_persisted db,
           lcp_persisted_checkpoint := db_lcp_persisted db
         \<rparr>,
       ve_auto_id = auto_id_restore_from_commit (db_max_unsafe_auto_id db)
     \<rparr>"

definition crash_step :: "durable_baseline \<Rightarrow> volatile_engine \<Rightarrow> volatile_engine" where
  "crash_step db ve = restore_after_crash db"

lemma crash_restores_flushed_lucene:
  "ve_lucene (crash_step db ve) = db_lucene db"
  by (simp add: crash_step_def restore_after_crash_def)

lemma crash_clears_version_map:
  "ve_version_map (crash_step db ve) = lvm_initial"
  by (simp add: crash_step_def restore_after_crash_def)

lemma crash_lcp_at_persisted:
  "lcp_persisted_checkpoint (ve_lcp (crash_step db ve)) = db_lcp_persisted db"
    and "lcp_processed_checkpoint (ve_lcp (crash_step db ve)) = db_lcp_persisted db"
  by (simp_all add: crash_step_def restore_after_crash_def)

lemma crash_restores_auto_id_from_commit:
  "ve_auto_id (crash_step db ve) =
     auto_id_restore_from_commit (db_max_unsafe_auto_id db)"
  by (simp add: crash_step_def restore_after_crash_def)

lemma capture_then_crash_uses_flushed_gen:
  "lucene_reader_generation
     (ve_lucene (crash_step (capture_baseline ve) ve)) =
   lucene_flushed_generation (lucene_flush (ve_lucene ve))"
  by (simp add: crash_step_def restore_after_crash_def capture_baseline_def Let_def
                lucene_flush_def)

lemma capture_then_crash_restores_max_unsafe:
  assumes "auto_id_well_formed (ve_auto_id ve)"
  shows "aid_max_unsafe (ve_auto_id (crash_step (capture_baseline ve) ve)) =
           aid_max_unsafe (ve_auto_id ve)"
  using assms
  by (simp add: crash_step_def restore_after_crash_def capture_baseline_def
                commit_then_restore_recovers_unsafe)

end
