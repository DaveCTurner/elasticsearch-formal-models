theory System
  imports
    Primary_Write Replica_Apply Replication_Tracker Replication_Operation
    Realtime_Get Refresh_Listeners Primary_Promotion Recovery Relocation
begin

section \<open>System composition\<close>

text \<open>
  Compose document-write components into a system state and discharge
  cross-component relies at the composition boundary. Headline theorems T1–T3
  are \<^emph>\<open>not\<close> proved here (M18–M20).
\<close>

record system_state =
  sys_primary :: primary_engine_state
  sys_replica :: replica_engine_state
  sys_tracker :: replication_tracker
  sys_replication :: replication_operation
  sys_realtime :: realtime_get_state
  sys_listeners :: refresh_listeners_state
  sys_promotion :: "primary_promotion_state option"
  sys_recovery :: "recovery_state option"
  sys_relocation :: "relocation_state option"

definition system_initial ::
  "nat \<Rightarrow> seq_no \<Rightarrow> primary_term \<Rightarrow> cluster_state \<Rightarrow> system_state"
  where
  "system_initial required_replicas initial_gcp term initial_cs =
     \<lparr>
       sys_primary     = primary_engine_initial,
       sys_replica     = replica_engine_initial,
       sys_tracker     = replication_tracker_initial initial_gcp,
       sys_replication = replication_operation_initial required_replicas,
       sys_realtime    = realtime_get_initial,
       sys_listeners   = refresh_listeners_initial,
       sys_promotion   = None,
       sys_recovery    = None,
       sys_relocation  = None
     \<rparr>"

definition system_listeners_allowed_after_recovery :: "system_state \<Rightarrow> bool" where
  "system_listeners_allowed_after_recovery st \<longleftrightarrow>
     (case sys_recovery st of
        Some rec \<Rightarrow>
          (rec_phase rec = Recovery_post_recovery \<longrightarrow>
             rls_allowed (sys_listeners st))
      | None \<Rightarrow> True)"

definition system_ack_ok :: "system_state \<Rightarrow> bool" where
  "system_ack_ok st \<longleftrightarrow> replication_may_ack (sys_replication st)"

definition system_gcp_well_formed :: "system_state \<Rightarrow> bool" where
  "system_gcp_well_formed st \<longleftrightarrow>
     replication_tracker_well_formed (sys_tracker st)"

definition system_guarantee_holds :: "system_state \<Rightarrow> bool" where
  "system_guarantee_holds st \<longleftrightarrow>
     system_listeners_allowed_after_recovery st
     \<and> (system_ack_ok st \<longrightarrow> rop_primary_applied (sys_replication st))
     \<and> (case min_in_sync_local_checkpoint (sys_tracker st) of
          None \<Rightarrow> True
        | Some min_cp \<Rightarrow>
            rt_global_checkpoint (sys_tracker st) \<le> min_cp
          \<or> rt_pending_in_sync (sys_tracker st) \<noteq> {})"

lemma initial_listeners_inert:
  "\<not> rls_allowed (sys_listeners
       (system_initial required initial_gcp term initial_cs))"
  by (simp add: system_initial_def refresh_listeners_initial_def)

lemma ack_ok_implies_primary_applied:
  assumes "system_ack_ok st"
  shows "rop_primary_applied (sys_replication st)"
  using assms by (simp add: system_ack_ok_def replication_may_ack_def)

lemma system_guarantee_ack_discharge:
  assumes "system_guarantee_holds st"
    and "system_ack_ok st"
  shows "rop_primary_applied (sys_replication st)"
  using assms by (simp add: system_guarantee_holds_def)

lemma system_guarantee_initial:
  "system_guarantee_holds
     (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_guarantee_holds_def system_listeners_allowed_after_recovery_def
                system_ack_ok_def system_initial_def
                replication_operation_initial_def
                replication_tracker_initial_def
                replication_may_ack_def replica_success_count_def
                min_in_sync_local_checkpoint_def in_sync_checkpoints_def)

lemma enable_listeners_after_recovery_post:
  assumes "sys_recovery st = Some rec"
    and "rec_phase rec = Recovery_translog_replayed"
    and "sys_listeners st = rec_listeners rec"
  shows "rls_allowed
           (sys_listeners
              (st\<lparr>
                sys_recovery  := Some (recovery_post_recovery rec),
                sys_listeners := rec_listeners (recovery_post_recovery rec)
              \<rparr>))"
  using assms
  by (simp add: recovery_post_recovery_def enable_refresh_listeners_def)

text \<open>
  Composition discharges the Refresh_Listeners rely that listeners become
  allowed only after recovery post, and the Replication_Operation rely that
  ack implies primary apply. T1–T3 remain for M18–M20.
\<close>

end
