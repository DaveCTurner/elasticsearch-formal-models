theory System
  imports
    Transition_System Doc_Id_Lock
    Primary_Write Replica_Apply Replication_Tracker Replication_Operation
    Realtime_Get Refresh_Listeners Refresh_API Primary_Promotion Recovery Relocation
    Shard_Failure Message_Bag Crash_Durability Stale_Cluster_State
    Write_Durability Primary_Terms Operation_Permits Max_Seq_No_Of_Updates
    Replica_Permit_Effects
begin

section \<open>System composition\<close>

text \<open>
  Compose document-write components into a system state and discharge
  cross-component relies at the composition boundary. Headline theorems T1–T3
  are proved in \<^verbatim>\<open>Safety\<close> (M18–M20); Phase G strengthens them across
  disruption. M26 adds a System LTS skeleton; M33 adds shard-failure routing.
  M70 wires Phase H alphabet fields and fine-grained concurrent steps
  (tracker modes/waits, dual terms, permits, pendingActions, durability,
  forceRefresh, MSU) while preserving \<^emph>\<open>system_guarantee_holds\<close>.
\<close>

text \<open>
  M90 (FIDELITY_GAPS A1): a write receipt names one accepted primary write.
  Java acks a request, not a state: \<^verbatim>\<open>ReplicationOperation\<close> is created
  per request and responds for that request's primary result.
  \<open>sys_accepted_writes\<close> and \<open>sys_acked_writes\<close> are history since the last
  crash; \<open>sys_replications\<close> maps each write whose primary result was handled
  to its own replication operation (several run at once, as in Java), also
  kept since the last crash. M92: a receipt also carries the primary term and version the
  primary assigned (the write response's \<^verbatim>\<open>_primary_term\<close>, \<^verbatim>\<open>_version\<close>).
  \<open>sys_restored_versions\<close> is the version each id resolved to right after the
  last crash (none initially).

  Each shard copy has its own replica engine (\<open>sys_replicas\<close>, by allocation
  id). \<open>sys_retired_allocations\<close> are the copies the master failed or marked
  stale for a replication operation; allocation ids are never reused, so such a
  copy never becomes in-sync again.

  M94: \<open>sys_primary_aid\<close> is the copy acting as primary, whose engine is
  \<open>sys_primary\<close> and whose node state is \<open>sys_tracker\<close>, \<open>sys_terms\<close>,
  \<open>sys_permits\<close> and \<open>sys_promotion\<close>. When another copy is promoted its
  replica engine becomes \<open>sys_primary\<close>; the write history above then restarts,
  so it is history since the last crash or primary change.
\<close>

record write_receipt =
  wr_id :: document_id
  wr_kind :: primary_write_kind
  wr_seq_no :: seq_no
  wr_term :: primary_term
  wr_version :: doc_version
  wr_content :: document_content

definition write_receipt_of ::
  "primary_write_request \<Rightarrow> primary_term \<Rightarrow> seq_no \<Rightarrow> doc_version \<Rightarrow> write_receipt"
  where
  "write_receipt_of req pt seq_no ver =
     \<lparr>wr_id = pwr_id req, wr_kind = pwr_kind req, wr_seq_no = seq_no,
      wr_term = pt, wr_version = ver, wr_content = pwr_content req\<rparr>"

record system_state =
  sys_primary :: primary_engine_state
  sys_primary_aid :: "allocation_id option"
  sys_replicas :: "allocation_id \<Rightarrow> replica_engine_state"
  sys_tracker :: replication_tracker
  sys_replications :: "write_receipt \<rightharpoonup> replication_operation"
  sys_realtime :: realtime_get_state
  sys_listeners :: refresh_listeners_state
  sys_promotion :: "primary_promotion_state option"
  sys_recovery :: "recovery_state option"
  sys_relocation :: "relocation_state option"
  sys_held_doc_ids :: "document_id set"
  sys_routing :: shard_routing_view
  sys_messages :: message_bag
  sys_baseline :: durable_baseline
  sys_cs_view :: cluster_state
  sys_terms :: primary_terms_state
  sys_permits :: operation_permits
  sys_msu :: max_seq_no_of_updates
  sys_durability :: translog_durability
  sys_after_write :: "after_write_action option"
  sys_accepted_writes :: "write_receipt set"
  sys_acked_writes :: "write_receipt set"
  sys_refreshed_writes :: "write_receipt set"
  sys_restored_versions :: "document_id \<Rightarrow> live_version_value option"
  sys_retired_allocations :: "allocation_id set"

definition system_initial ::
  "nat \<Rightarrow> seq_no \<Rightarrow> primary_term \<Rightarrow> cluster_state \<Rightarrow> system_state"
  where
  "system_initial required_replicas initial_gcp term initial_cs =
     \<lparr>
       sys_primary      = primary_engine_initial,
       sys_primary_aid  = None,
       sys_replicas     = (\<lambda>allocation_id. replica_engine_initial),
       sys_tracker      = replication_tracker_initial initial_gcp,
       sys_replications = Map.empty,
       sys_realtime     = realtime_get_initial,
       sys_listeners    = refresh_listeners_initial,
       sys_promotion    = None,
       sys_recovery     = None,
       sys_relocation   = None,
       sys_held_doc_ids = {},
       sys_routing      = shard_routing_initial initial_gcp initial_cs term,
       sys_messages     = message_bag_empty,
       sys_baseline     = \<lparr>
         db_lucene             = lucene_initial,
         db_translog           = translog_initial,
         db_lcp_persisted      = no_ops_performed,
         db_max_unsafe_auto_id = unset_auto_generated_timestamp
       \<rparr>,
       sys_cs_view      = initial_cs,
       sys_terms        = primary_terms_initial term,
       sys_permits      = operation_permits_initial,
       sys_msu          = msu_initial,
       sys_durability   = Durability_async,
       sys_after_write  = None,
       sys_accepted_writes = {},
       sys_acked_writes = {},
       sys_refreshed_writes = {},
       sys_restored_versions = Map.empty,
       sys_retired_allocations = {}
     \<rparr>"

definition system_cs_observer :: "system_state \<Rightarrow> cluster_state_observer" where
  "system_cs_observer st =
     \<lparr>cso_register = srv_cluster (sys_routing st), cso_view = sys_cs_view st\<rparr>"

definition system_set_cs_observer ::
  "system_state \<Rightarrow> cluster_state_observer \<Rightarrow> system_state"
  where
  "system_set_cs_observer st obs =
     st\<lparr>
       sys_routing := (sys_routing st)\<lparr>srv_cluster := cso_register obs\<rparr>,
       sys_cs_view := cso_view obs
     \<rparr>"

definition system_listeners_allowed_after_recovery :: "system_state \<Rightarrow> bool" where
  "system_listeners_allowed_after_recovery st \<longleftrightarrow>
     (case sys_recovery st of
        Some rec \<Rightarrow>
          (rec_phase rec = Recovery_post_recovery \<longrightarrow>
             rls_allowed (sys_listeners st))
      | None \<Rightarrow> True)"

text \<open>
  The ack of write \<open>w\<close> reads \<open>w\<close>'s own replication operation. The
  after-write gate is still one action for the whole shard (FIDELITY_GAPS A7).
\<close>

definition system_ack_ok :: "system_state \<Rightarrow> write_receipt \<Rightarrow> bool" where
  "system_ack_ok st w \<longleftrightarrow>
     (case sys_replications st w of
        None \<Rightarrow> False
      | Some rop \<Rightarrow> replication_may_ack rop) \<and>
     (case sys_after_write st of
        None \<Rightarrow> sys_durability st \<noteq> Durability_request
      | Some awa \<Rightarrow> after_write_may_respond awa)"

lemma system_ack_ok_operation:
  assumes "system_ack_ok st w"
  shows "\<exists>rop. sys_replications st w = Some rop \<and> replication_may_ack rop"
  using assms by (auto simp: system_ack_ok_def split: option.splits)

definition system_gcp_well_formed :: "system_state \<Rightarrow> bool" where
  "system_gcp_well_formed st \<longleftrightarrow>
     replication_tracker_well_formed (sys_tracker st)"

definition system_gcp_ok :: "system_state \<Rightarrow> bool" where
  "system_gcp_ok st \<longleftrightarrow> tracker_gcp_ok (sys_tracker st)"

definition system_guarantee_holds :: "system_state \<Rightarrow> bool" where
  "system_guarantee_holds st \<longleftrightarrow>
     system_listeners_allowed_after_recovery st
     \<and> system_gcp_ok st
     \<and> primary_terms_well_formed (sys_terms st)"

lemma initial_listeners_inert:
  "\<not> rls_allowed (sys_listeners
       (system_initial required initial_gcp term initial_cs))"
  by (simp add: system_initial_def refresh_listeners_initial_def)

lemma system_guarantee_initial:
  "system_guarantee_holds
     (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_guarantee_holds_def system_listeners_allowed_after_recovery_def
                system_initial_def system_gcp_ok_def
                initial_tracker_gcp_ok
                primary_terms_initial_def primary_terms_well_formed_def
                operation_permits_initial_def msu_initial_def)

lemma enable_listeners_after_recovery_post:
  "rls_allowed
     (sys_listeners
        (st\<lparr>
          sys_recovery  := Some (recovery_post_recovery rec),
          sys_listeners := enable_refresh_listeners (sys_listeners st)
        \<rparr>))"
  by (simp add: enable_refresh_listeners_def)

lemma recovery_post_keeps_listener_searcher:
  "rls_searcher
     (sys_listeners
        (st\<lparr>
          sys_recovery  := Some (recovery_post_recovery rec),
          sys_listeners := enable_refresh_listeners (sys_listeners st)
        \<rparr>)) =
   rls_searcher (sys_listeners st)"
  by (simp add: enable_refresh_listeners_def)

text \<open>
  Composition discharges the Refresh_Listeners rely that listeners become
  allowed only after recovery post. What an ack implies about the replication
  group is the reachable invariant \<open>system_replication_ok\<close> below.
\<close>

subsection \<open>Fault composition (M24)\<close>

lemma system_recovery_fail_keeps_listeners:
  assumes "sys_recovery st = Some rec"
    and "sys_listeners st = rec_listeners rec"
    and "\<not> rls_allowed (rec_listeners rec)"
    and "rec_phase rec \<noteq> Recovery_post_recovery"
    and "rec_phase rec \<noteq> Recovery_failed"
  shows "\<not> rls_allowed
           (sys_listeners
              (st\<lparr>
                sys_recovery  := Some (recovery_fail rec),
                sys_listeners := rec_listeners (recovery_fail rec)
              \<rparr>))"
  using assms by (simp add: recovery_fail_def)

lemma system_recovery_fail_preserves_replication_tracker:
  assumes "sys_recovery st = Some rec"
    and "rec_phase rec \<noteq> Recovery_post_recovery"
    and "rec_phase rec \<noteq> Recovery_failed"
  shows "sys_tracker (st\<lparr>sys_recovery := Some (recovery_fail rec)\<rparr>) =
           sys_tracker st"
    and "sys_replications (st\<lparr>sys_recovery := Some (recovery_fail rec)\<rparr>) =
           sys_replications st"
    and "system_listeners_allowed_after_recovery
           (st\<lparr>sys_recovery := Some (recovery_fail rec)\<rparr>) =
         system_listeners_allowed_after_recovery st"
  using assms
  by (simp_all add: recovery_fail_def system_listeners_allowed_after_recovery_def)

subsection \<open>System LTS skeleton (M26)\<close>

text \<open>
  One shared-object effect per step over existing component alphabets. Message
  bag, crash, and failure routing come in later Phase-G milestones.
\<close>

lemma sys_tracker_of_replication_update [simp]:
  "sys_tracker (st\<lparr>sys_replications := r\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_recovery_update [simp]:
  "sys_tracker (st\<lparr>sys_recovery := r\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_promotion_update [simp]:
  "sys_tracker (st\<lparr>sys_promotion := p\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_relocation_update [simp]:
  "sys_tracker (st\<lparr>sys_relocation := r\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_recovery_listeners_update [simp]:
  "sys_tracker (st\<lparr>sys_recovery := r, sys_listeners := l\<rparr>) = sys_tracker st"
  by simp

lemma sys_replication_of_recovery_update [simp]:
  "sys_replications (st\<lparr>sys_recovery := r\<rparr>) = sys_replications st"
  by simp

lemma sys_replication_of_promotion_update [simp]:
  "sys_replications (st\<lparr>sys_promotion := p\<rparr>) = sys_replications st"
  by simp

lemma sys_replication_of_relocation_update [simp]:
  "sys_replications (st\<lparr>sys_relocation := r\<rparr>) = sys_replications st"
  by simp

lemma sys_replication_of_recovery_listeners_update [simp]:
  "sys_replications (st\<lparr>sys_recovery := r, sys_listeners := l\<rparr>) = sys_replications st"
  by simp

lemma sys_listeners_of_replication_update [simp]:
  "sys_listeners (st\<lparr>sys_replications := r\<rparr>) = sys_listeners st"
  by simp

lemma sys_listeners_of_recovery_only_update [simp]:
  "sys_listeners (st\<lparr>sys_recovery := r\<rparr>) = sys_listeners st"
  by simp

lemma sys_listeners_of_promotion_update [simp]:
  "sys_listeners (st\<lparr>sys_promotion := p\<rparr>) = sys_listeners st"
  by simp

lemma sys_listeners_of_relocation_update [simp]:
  "sys_listeners (st\<lparr>sys_relocation := r\<rparr>) = sys_listeners st"
  by simp

lemma sys_recovery_of_replication_update [simp]:
  "sys_recovery (st\<lparr>sys_replications := r\<rparr>) = sys_recovery st"
  by simp

lemma sys_recovery_of_promotion_update [simp]:
  "sys_recovery (st\<lparr>sys_promotion := p\<rparr>) = sys_recovery st"
  by simp

lemma sys_recovery_of_relocation_update [simp]:
  "sys_recovery (st\<lparr>sys_relocation := r\<rparr>) = sys_recovery st"
  by simp

lemma sys_tracker_of_held_update [simp]:
  "sys_tracker (st\<lparr>sys_held_doc_ids := h\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_primary_update [simp]:
  "sys_tracker (st\<lparr>sys_primary := p\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_routing_update [simp]:
  "sys_tracker (st\<lparr>sys_routing := r\<rparr>) = sys_tracker st"
  by simp

lemma sys_recovery_of_routing_update [simp]:
  "sys_recovery (st\<lparr>sys_routing := r\<rparr>) = sys_recovery st"
  by simp

lemma sys_listeners_of_routing_update [simp]:
  "sys_listeners (st\<lparr>sys_routing := r\<rparr>) = sys_listeners st"
  by simp

lemma sys_replication_of_routing_update [simp]:
  "sys_replications (st\<lparr>sys_routing := r\<rparr>) = sys_replications st"
  by simp

lemma sys_tracker_of_messages_update [simp]:
  "sys_tracker (st\<lparr>sys_messages := b\<rparr>) = sys_tracker st"
  by simp

lemma sys_recovery_of_messages_update [simp]:
  "sys_recovery (st\<lparr>sys_messages := b\<rparr>) = sys_recovery st"
  by simp

lemma sys_listeners_of_messages_update [simp]:
  "sys_listeners (st\<lparr>sys_messages := b\<rparr>) = sys_listeners st"
  by simp

lemma sys_replication_of_messages_update [simp]:
  "sys_replications (st\<lparr>sys_messages := b\<rparr>) = sys_replications st"
  by simp

lemma sys_durability_of_messages_update [simp]:
  "sys_durability (st\<lparr>sys_messages := b\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_messages_update [simp]:
  "sys_after_write (st\<lparr>sys_messages := b\<rparr>) = sys_after_write st"
  by simp


lemma sys_durability_of_replication_update [simp]:
  "sys_durability (st\<lparr>sys_replications := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_replication_update [simp]:
  "sys_after_write (st\<lparr>sys_replications := r\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_recovery_update [simp]:
  "sys_durability (st\<lparr>sys_recovery := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_recovery_update [simp]:
  "sys_after_write (st\<lparr>sys_recovery := r\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_promotion_update [simp]:
  "sys_durability (st\<lparr>sys_promotion := p\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_promotion_update [simp]:
  "sys_after_write (st\<lparr>sys_promotion := p\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_relocation_update [simp]:
  "sys_durability (st\<lparr>sys_relocation := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_relocation_update [simp]:
  "sys_after_write (st\<lparr>sys_relocation := r\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_listeners_update [simp]:
  "sys_durability (st\<lparr>sys_listeners := l\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_listeners_update [simp]:
  "sys_after_write (st\<lparr>sys_listeners := l\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_held_update [simp]:
  "sys_durability (st\<lparr>sys_held_doc_ids := h\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_held_update [simp]:
  "sys_after_write (st\<lparr>sys_held_doc_ids := h\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_primary_update [simp]:
  "sys_durability (st\<lparr>sys_primary := p\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_primary_update [simp]:
  "sys_after_write (st\<lparr>sys_primary := p\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_replica_update [simp]:
  "sys_durability (st\<lparr>sys_replicas := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_replica_update [simp]:
  "sys_after_write (st\<lparr>sys_replicas := r\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_routing_update [simp]:
  "sys_durability (st\<lparr>sys_routing := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_routing_update [simp]:
  "sys_after_write (st\<lparr>sys_routing := r\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_baseline_update [simp]:
  "sys_durability (st\<lparr>sys_baseline := b\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_baseline_update [simp]:
  "sys_after_write (st\<lparr>sys_baseline := b\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_realtime_update [simp]:
  "sys_durability (st\<lparr>sys_realtime := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_realtime_update [simp]:
  "sys_after_write (st\<lparr>sys_realtime := r\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_tracker_update [simp]:
  "sys_durability (st\<lparr>sys_tracker := t\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_tracker_update [simp]:
  "sys_after_write (st\<lparr>sys_tracker := t\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_terms_update [simp]:
  "sys_durability (st\<lparr>sys_terms := t\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_terms_update [simp]:
  "sys_after_write (st\<lparr>sys_terms := t\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_permits_update [simp]:
  "sys_durability (st\<lparr>sys_permits := p\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_permits_update [simp]:
  "sys_after_write (st\<lparr>sys_permits := p\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_msu_update [simp]:
  "sys_durability (st\<lparr>sys_msu := m\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_msu_update [simp]:
  "sys_after_write (st\<lparr>sys_msu := m\<rparr>) = sys_after_write st"
  by simp

lemma sys_durability_of_cs_observer_set [simp]:
  "sys_durability (system_set_cs_observer st v) = sys_durability st"
  by (simp add: system_set_cs_observer_def)

lemma sys_after_write_of_cs_observer_set [simp]:
  "sys_after_write (system_set_cs_observer st v) = sys_after_write st"
  by (simp add: system_set_cs_observer_def)

lemma sys_tracker_of_baseline_update [simp]:
  "sys_tracker (st\<lparr>sys_baseline := b\<rparr>) = sys_tracker st"
  by simp

lemma sys_recovery_of_baseline_update [simp]:
  "sys_recovery (st\<lparr>sys_baseline := b\<rparr>) = sys_recovery st"
  by simp

lemma sys_listeners_of_baseline_update [simp]:
  "sys_listeners (st\<lparr>sys_baseline := b\<rparr>) = sys_listeners st"
  by simp

lemma sys_replication_of_baseline_update [simp]:
  "sys_replications (st\<lparr>sys_baseline := b\<rparr>) = sys_replications st"
  by simp

lemma sys_tracker_of_crash_update [simp]:
  "sys_tracker (st\<lparr>
    sys_primary      := p,
    sys_realtime     := r,
    sys_held_doc_ids := h
  \<rparr>) =
     sys_tracker st"
  by simp

lemma sys_recovery_of_crash_update [simp]:
  "sys_recovery (st\<lparr>
    sys_primary      := p,
    sys_realtime     := r,
    sys_held_doc_ids := h
  \<rparr>) =
     sys_recovery st"
  by simp

lemma sys_listeners_of_crash_update [simp]:
  "sys_listeners (st\<lparr>
    sys_primary      := p,
    sys_realtime     := r,
    sys_held_doc_ids := h
  \<rparr>) =
     sys_listeners st"
  by simp

lemma sys_replication_of_crash_update [simp]:
  "sys_replications (st\<lparr>
    sys_primary      := p,
    sys_realtime     := r,
    sys_held_doc_ids := h
  \<rparr>) =
     sys_replications st"
  by simp

lemma sys_tracker_of_cs_observer_set [simp]:
  "sys_tracker (system_set_cs_observer st obs) = sys_tracker st"
  by (simp add: system_set_cs_observer_def)

lemma sys_tracker_of_terms_update [simp]:
  "sys_tracker (st\<lparr>sys_terms := t\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_permits_update [simp]:
  "sys_tracker (st\<lparr>sys_permits := p\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_msu_update [simp]:
  "sys_tracker (st\<lparr>sys_msu := m\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_durability_update [simp]:
  "sys_tracker (st\<lparr>sys_durability := d\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_after_write_update [simp]:
  "sys_tracker (st\<lparr>sys_after_write := a\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_terms_permits_update [simp]:
  "sys_tracker (st\<lparr>sys_terms := t, sys_permits := p\<rparr>) = sys_tracker st"
  by simp

lemma sys_terms_of_non_terms_updates [simp]:
  "sys_terms (st\<lparr>sys_permits := p\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_msu := m\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_durability := d\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_after_write := a\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_tracker := tr\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_replications := r\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_listeners := l\<rparr>) = sys_terms st"
  by simp_all

lemma sys_recovery_of_cs_observer_set [simp]:
  "sys_recovery (system_set_cs_observer st obs) = sys_recovery st"
  by (simp add: system_set_cs_observer_def)

lemma sys_listeners_of_cs_observer_set [simp]:
  "sys_listeners (system_set_cs_observer st obs) = sys_listeners st"
  by (simp add: system_set_cs_observer_def)

lemma sys_replication_of_cs_observer_set [simp]:
  "sys_replications (system_set_cs_observer st obs) = sys_replications st"
  by (simp add: system_set_cs_observer_def)

lemma sys_replication_of_held_update [simp]:
  "sys_replications (st\<lparr>sys_held_doc_ids := h\<rparr>) = sys_replications st"
  by simp

lemma sys_replication_of_primary_update [simp]:
  "sys_replications (st\<lparr>sys_primary := p\<rparr>) = sys_replications st"
  by simp

lemma sys_listeners_of_held_update [simp]:
  "sys_listeners (st\<lparr>sys_held_doc_ids := h\<rparr>) = sys_listeners st"
  by simp

lemma sys_listeners_of_primary_update [simp]:
  "sys_listeners (st\<lparr>sys_primary := p\<rparr>) = sys_listeners st"
  by simp

lemma sys_recovery_of_held_update [simp]:
  "sys_recovery (st\<lparr>sys_held_doc_ids := h\<rparr>) = sys_recovery st"
  by simp

lemma sys_recovery_of_primary_update [simp]:
  "sys_recovery (st\<lparr>sys_primary := p\<rparr>) = sys_recovery st"
  by simp

text \<open>
  Skeleton alphabet (M26) plus Doc_Id_Lock (M27), fillSeqNoGaps (M28),
  PrimaryReplicaSyncer (M29), peer-recovery files/translog (M30–M31),
  deepened Relocation (M32), shard/node failure (M33–M34), unassign (M35),
  reassign (M36), A3 message bag (M37), A4 crash/durability (M38),
  and A13 stale Cluster_State views (M39).
\<close>

text \<open>
  M80 (FIDELITY_GAPS A1): Java realtime get / searcher indexing share the
  primary engine’s map and Lucene. After a locked primary write, sync the
  realtime map+translog from the primary; on an accepted index, also track the
  id into the listener and realtime searchers (refresh later makes EXTERNAL).
\<close>

definition system_apply_primary_write ::
  "primary_write_request \<Rightarrow> primary_term \<Rightarrow> system_state \<Rightarrow> system_state"
  where
  "system_apply_primary_write req pt st =
     (let (outcome, seq_opt, pes') = primary_write_step req pt (sys_primary st);
          rt0 = (sys_realtime st)\<lparr>
                  rgs_version_map := pes_version_map pes',
                  rgs_translog    := pes_translog pes'
                \<rparr>;
          (listeners', rt') =
            (if outcome \<noteq> Primary_accept then (sys_listeners st, rt0)
             else (case pwr_kind req of
                     Primary_index \<Rightarrow>
                       ((sys_listeners st)\<lparr>
                          rls_searcher :=
                            engine_index_tracked (pwr_id req) (pwr_content req)
                              (rls_searcher (sys_listeners st))
                        \<rparr>,
                        rt0\<lparr>
                          rgs_searcher :=
                            engine_index_tracked (pwr_id req) (pwr_content req)
                              (rgs_searcher rt0)
                        \<rparr>)
                   | Primary_delete \<Rightarrow>
                       ((sys_listeners st)\<lparr>
                          rls_searcher :=
                            engine_delete_tracked (pwr_id req)
                              (rls_searcher (sys_listeners st))
                        \<rparr>,
                        rt0\<lparr>
                          rgs_searcher :=
                            engine_delete_tracked (pwr_id req)
                              (rgs_searcher rt0)
                        \<rparr>)))
      in st\<lparr>
           sys_primary   := pes',
           sys_realtime  := rt',
           sys_listeners := listeners',
           sys_accepted_writes :=
             (case seq_opt of
                None \<Rightarrow> sys_accepted_writes st
              | Some seq_no \<Rightarrow>
                  insert
                    (write_receipt_of req pt seq_no
                       (primary_assigned_version req (sys_primary st)))
                    (sys_accepted_writes st))
         \<rparr>)"

lemma system_apply_primary_write_preserves_tracker:
  "sys_tracker (system_apply_primary_write req pt st) = sys_tracker st"
  by (simp add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_apply_primary_write_preserves_recovery:
  "sys_recovery (system_apply_primary_write req pt st) = sys_recovery st"
  by (simp add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_apply_primary_write_preserves_replication:
  "sys_replications (system_apply_primary_write req pt st) = sys_replications st"
  by (simp add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_apply_primary_write_preserves_allowed:
  "rls_allowed (sys_listeners (system_apply_primary_write req pt st)) =
     rls_allowed (sys_listeners st)"
  by (simp add: system_apply_primary_write_def engine_index_tracked_def
                engine_delete_tracked_def Let_def
                split: prod.splits primary_write_kind.splits if_splits)

lemma system_apply_primary_write_preserves_terms:
  "sys_terms (system_apply_primary_write req pt st) = sys_terms st"
  by (simp add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_apply_primary_write_syncs_version_map:
  "rgs_version_map (sys_realtime (system_apply_primary_write req pt st)) =
     pes_version_map (sys_primary (system_apply_primary_write req pt st))"
  by (simp add: system_apply_primary_write_def Let_def
                split: prod.splits primary_write_kind.splits if_splits)

lemma system_apply_primary_accept_live_entry:
  assumes "primary_write_ok (sys_primary st) req"
    and "pwr_kind req = Primary_delete
         \<or> fst (primary_auto_id_step req (pes_auto_id (sys_primary st)))
              \<noteq> Some Lucene_add_document"
  shows "\<exists>v. lvm_get
               (pes_version_map (sys_primary (system_apply_primary_write req pt st)))
               (pwr_id req) = Some v"
proof (cases "pwr_kind req")
  case Primary_delete
  with assms(1) show ?thesis
    by (simp add: system_apply_primary_write_def primary_write_step_def
                  plan_as_primary_def primary_write_ok_def apply_primary_accept_def
                  lcp_generate_seq_no_def lvm_put_delete_def lvm_get_def
                  lvm_get_for_write_def Let_def split: prod.splits)
next
  case Primary_index
  with assms obtain mode aid' where
    step: "primary_auto_id_step req (pes_auto_id (sys_primary st)) = (mode, aid')"
    and mode: "mode \<noteq> Some Lucene_add_document"
    by (cases "primary_auto_id_step req (pes_auto_id (sys_primary st))") auto
  from assms(1) Primary_index step mode show ?thesis
    by (simp add: system_apply_primary_write_def primary_write_step_def
                  plan_as_primary_def primary_write_ok_def apply_primary_accept_def
                  lcp_generate_seq_no_def lvm_put_index_def lvm_get_def
                  lvm_get_for_write_def Let_def split: prod.splits)
qed

lemma system_index_write_then_refresh_external_visible:
  assumes "primary_write_ok (sys_primary st) req"
    and "pwr_kind req = Primary_index"
    and "rls_allowed (sys_listeners st)"
  shows "engine_visible_in_scope
           (rls_searcher
              (public_shard_refresh
                 (sys_listeners (system_apply_primary_write req pt st))))
           Searcher_external (pwr_id req) =
         Some (pwr_content req)"
  using assms
  by (simp add: system_apply_primary_write_def primary_write_step_def
                plan_as_primary_def primary_write_ok_def public_shard_refresh_def
                fire_covered_listeners_def engine_index_tracked_def
                engine_index_def engine_refresh_external_tracked_def
                engine_refresh_external_def engine_visible_in_scope_def
                scope_generation_def lucene_index_def lucene_refresh_def
                lucene_visible_at_reader_def Let_def split: prod.splits)

text \<open>
  M90 rely (Java \<^verbatim>\<open>assertDocDoesNotExist\<close>, \<^verbatim>\<open>InternalEngine\<close> ~2234,
  ~2417–2435): an \<^verbatim>\<open>addDocument\<close> write (auto-generated id, not possibly
  indexed before) finds no version-map entry, tombstones included, and no
  Lucene doc for its id. Java gets this from unique auto-generated ids; retries
  take the update path.
\<close>

definition primary_append_only_fresh ::
  "primary_write_request \<Rightarrow> primary_engine_state \<Rightarrow> bool"
  where
  "primary_append_only_fresh req pes \<longleftrightarrow>
     (fst (primary_auto_id_step req (pes_auto_id pes)) = Some Lucene_add_document \<longrightarrow>
        lvm_get (pes_version_map pes) (pwr_id req) = None
        \<and> lucene_docs (pes_lucene pes) (pwr_id req) = None)"

text \<open>
  M90 (FIDELITY_GAPS A1): realtime get on the primary engine
  (\<^verbatim>\<open>InternalEngine.get\<close>, \<^verbatim>\<open>realtimeGetUnderLock\<close> ~931–1083,
  \<^verbatim>\<open>getVersionForRead\<close> ~1189–1228). A version-map delete is
  \<^verbatim>\<open>NOT_EXISTS\<close>; otherwise the doc is read from the INTERNAL searcher, which
  the get first refreshes when the map is unsafe or the map entry is newer than
  the reader. \<open>pes_lucene\<close> stands for that refreshed INTERNAL view.
\<close>

definition internal_searcher_get ::
  "lucene_store \<Rightarrow> document_id \<Rightarrow> realtime_get_result"
  where
  "internal_searcher_get lucene document_id =
     (case lucene_docs lucene document_id of
        Some content \<Rightarrow> Realtime_from_internal content
      | None \<Rightarrow> Realtime_not_found)"

definition primary_realtime_get ::
  "primary_engine_state \<Rightarrow> document_id \<Rightarrow> realtime_get_result"
  where
  "primary_realtime_get pes document_id =
     (case lvm_get (pes_version_map pes) document_id of
        Some v \<Rightarrow>
          (if is_delete_version v then Realtime_not_found
           else internal_searcher_get (pes_lucene pes) document_id)
      | None \<Rightarrow> internal_searcher_get (pes_lucene pes) document_id)"

definition system_realtime_get :: "system_state \<Rightarrow> document_id \<Rightarrow> realtime_get_result" where
  "system_realtime_get st document_id = primary_realtime_get (sys_primary st) document_id"

definition write_get_result :: "write_receipt \<Rightarrow> realtime_get_result" where
  "write_get_result w =
     (case wr_kind w of
        Primary_index \<Rightarrow> Realtime_from_internal (wr_content w)
      | Primary_delete \<Rightarrow> Realtime_not_found)"

lemma primary_realtime_get_lcp_update [simp]:
  "primary_realtime_get (pes\<lparr>pes_lcp := lcp\<rparr>) document_id =
     primary_realtime_get pes document_id"
  by (simp add: primary_realtime_get_def split: option.splits)

lemma lcp_mark_processed_max_seq_no:
  "lcp_max_seq_no (lcp_mark_processed seq_no tracker) =
     max (lcp_max_seq_no tracker) seq_no"
  by (simp add: lcp_mark_processed_def Let_def split: prod.splits)

lemma lcp_mark_persisted_max_seq_no [simp]:
  "lcp_max_seq_no (lcp_mark_persisted seq_no tracker) = lcp_max_seq_no tracker"
  by (simp add: lcp_mark_persisted_def)

lemma apply_primary_accept_max_seq_no:
  "lcp_max_seq_no (pes_lcp (snd (apply_primary_accept req pt pes))) =
     lcp_max_seq_no (pes_lcp pes) + 1"
  by (simp add: apply_primary_accept_def lcp_generate_seq_no_def
                lcp_mark_processed_max_seq_no Let_def split: prod.splits)

lemma lvm_get_other_updates:
  assumes "document_id \<noteq> document_id'"
  shows "lvm_get (lvm_put_index document_id' v m) document_id = lvm_get m document_id"
    and "lvm_get (lvm_put_delete document_id' v m) document_id = lvm_get m document_id"
    and "lvm_get (lvm_maybe_put_index document_id' v m) document_id =
           lvm_get m document_id"
  using assms
  by (simp_all add: lvm_get_def lvm_get_for_write_def lvm_put_index_def
                    lvm_put_delete_def lvm_maybe_put_index_def split: option.splits)

lemma lvm_get_put_same:
  "lvm_get (lvm_put_index document_id v m) document_id = Some v"
  "lvm_get (lvm_put_delete document_id v m) document_id = Some v"
  by (simp_all add: lvm_get_def lvm_get_for_write_def lvm_put_index_def
                    lvm_put_delete_def)

lemma lvm_get_maybe_put_index_fresh:
  assumes "lvm_get m document_id = None"
  shows "lvm_get (lvm_maybe_put_index document_id v m) document_id =
           (if lvm_is_safe_access_mode m then Some v else None)"
  using assms
  by (simp add: lvm_get_def lvm_get_for_write_def lvm_put_index_def
                lvm_maybe_put_index_def split: option.splits)

lemma lucene_docs_other_updates:
  assumes "document_id \<noteq> document_id'"
  shows "lucene_docs (lucene_index document_id' content l) document_id =
           lucene_docs l document_id"
    and "lucene_docs (lucene_index_doc document_id' content meta l) document_id =
           lucene_docs l document_id"
    and "lucene_docs (lucene_delete document_id' l) document_id =
           lucene_docs l document_id"
  using assms by (simp_all add: lucene_index_def lucene_index_doc_def lucene_delete_def)

lemma primary_realtime_get_cong:
  assumes "lvm_get (pes_version_map pes') document_id =
             lvm_get (pes_version_map pes) document_id"
    and "lucene_docs (pes_lucene pes') document_id =
           lucene_docs (pes_lucene pes) document_id"
  shows "primary_realtime_get pes' document_id = primary_realtime_get pes document_id"
  using assms
  by (simp add: primary_realtime_get_def internal_searcher_get_def split: option.splits)

lemma apply_primary_accept_other_doc:
  assumes "document_id \<noteq> pwr_id req"
  shows "lvm_get (pes_version_map (snd (apply_primary_accept req pt pes))) document_id =
           lvm_get (pes_version_map pes) document_id"
    and "lucene_docs (pes_lucene (snd (apply_primary_accept req pt pes))) document_id =
           lucene_docs (pes_lucene pes) document_id"
  using assms
  by (simp_all add: apply_primary_accept_def lvm_get_other_updates
                    lucene_docs_other_updates Let_def
               split: prod.splits primary_write_kind.splits)

lemma apply_primary_accept_realtime_get_other:
  assumes "document_id \<noteq> pwr_id req"
  shows "primary_realtime_get (snd (apply_primary_accept req pt pes)) document_id =
         primary_realtime_get pes document_id"
  by (rule primary_realtime_get_cong) (rule apply_primary_accept_other_doc[OF assms])+

lemma apply_primary_accept_realtime_get_self:
  assumes fresh: "primary_append_only_fresh req pes"
  shows "primary_realtime_get (snd (apply_primary_accept req pt pes)) (pwr_id req) =
         (case pwr_kind req of
            Primary_index \<Rightarrow> Realtime_from_internal (pwr_content req)
          | Primary_delete \<Rightarrow> Realtime_not_found)"
proof (cases "pwr_kind req")
  case Primary_delete
  then show ?thesis
    by (simp add: apply_primary_accept_def primary_realtime_get_def lvm_get_put_same
                  is_delete_version_def Let_def split: prod.splits)
next
  case Primary_index
  obtain mode aid' where step: "primary_auto_id_step req (pes_auto_id pes) = (mode, aid')"
    by (cases "primary_auto_id_step req (pes_auto_id pes)") auto
  show ?thesis
  proof (cases "mode = Some Lucene_add_document")
    case True
    with fresh step have none: "lvm_get (pes_version_map pes) (pwr_id req) = None"
      by (simp add: primary_append_only_fresh_def)
    from True Primary_index step show ?thesis
      by (simp add: apply_primary_accept_def primary_realtime_get_def
                    internal_searcher_get_def lvm_get_maybe_put_index_fresh[OF none]
                    lucene_index_doc_def lucene_index_def is_delete_version_def Let_def
               split: prod.splits)
  next
    case False
    with Primary_index step show ?thesis
      by (simp add: apply_primary_accept_def primary_realtime_get_def
                    internal_searcher_get_def lvm_get_put_same lucene_index_doc_def
                    lucene_index_def is_delete_version_def Let_def
               split: prod.splits)
  qed
qed

lemma system_apply_primary_write_reject:
  assumes "\<not> primary_write_ok (sys_primary st) req"
  shows "sys_primary (system_apply_primary_write req pt st) = sys_primary st"
    and "sys_accepted_writes (system_apply_primary_write req pt st) =
           sys_accepted_writes st"
    and "sys_listeners (system_apply_primary_write req pt st) = sys_listeners st"
  using assms
  by (simp_all add: system_apply_primary_write_def primary_write_step_def
                    plan_as_primary_def primary_write_ok_def Let_def)

lemma system_apply_primary_write_accept:
  assumes "primary_write_ok (sys_primary st) req"
  shows "sys_primary (system_apply_primary_write req pt st) =
           snd (apply_primary_accept req pt (sys_primary st))"
    and "sys_accepted_writes (system_apply_primary_write req pt st) =
           insert (write_receipt_of req pt (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
                     (primary_assigned_version req (sys_primary st)))
             (sys_accepted_writes st)"
    and "rls_searcher (sys_listeners (system_apply_primary_write req pt st)) =
           (case pwr_kind req of
              Primary_index \<Rightarrow>
                engine_index_tracked (pwr_id req) (pwr_content req)
                  (rls_searcher (sys_listeners st))
            | Primary_delete \<Rightarrow>
                engine_delete_tracked (pwr_id req) (rls_searcher (sys_listeners st)))"
proof -
  obtain s pes' where acc: "apply_primary_accept req pt (sys_primary st) = (s, pes')"
    by (cases "apply_primary_accept req pt (sys_primary st)") auto
  have s: "s = lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
    using apply_primary_accept_seq_no[of req pt "sys_primary st"] acc by simp
  have step: "primary_write_step req pt (sys_primary st) = (Primary_accept, Some s, pes')"
    using primary_accept_step[OF assms, of pt] acc by simp
  show "sys_primary (system_apply_primary_write req pt st) =
          snd (apply_primary_accept req pt (sys_primary st))"
    using step acc
    by (simp add: system_apply_primary_write_def Let_def
             split: prod.splits primary_write_kind.splits)
  show "sys_accepted_writes (system_apply_primary_write req pt st) =
          insert (write_receipt_of req pt (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
                    (primary_assigned_version req (sys_primary st)))
            (sys_accepted_writes st)"
    using step s
    by (simp add: system_apply_primary_write_def Let_def
             split: prod.splits primary_write_kind.splits)
  show "rls_searcher (sys_listeners (system_apply_primary_write req pt st)) =
          (case pwr_kind req of
             Primary_index \<Rightarrow>
               engine_index_tracked (pwr_id req) (pwr_content req)
                 (rls_searcher (sys_listeners st))
           | Primary_delete \<Rightarrow>
               engine_delete_tracked (pwr_id req) (rls_searcher (sys_listeners st)))"
    using step
    by (simp add: system_apply_primary_write_def Let_def
             split: prod.splits primary_write_kind.splits)
qed

lemma system_apply_primary_write_preserves_receipt_fields:
  "sys_acked_writes (system_apply_primary_write req pt st) = sys_acked_writes st"
  "sys_refreshed_writes (system_apply_primary_write req pt st) = sys_refreshed_writes st"
  "sys_restored_versions (system_apply_primary_write req pt st) = sys_restored_versions st"
  "sys_replicas (system_apply_primary_write req pt st) = sys_replicas st"
  "sys_retired_allocations (system_apply_primary_write req pt st) =
     sys_retired_allocations st"
  "sys_routing (system_apply_primary_write req pt st) = sys_routing st"
  by (simp_all add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_apply_primary_write_preserves_after_write:
  "sys_after_write (system_apply_primary_write req pt st) = sys_after_write st"
  by (simp add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_apply_primary_write_preserves_durability:
  "sys_durability (system_apply_primary_write req pt st) = sys_durability st"
  by (simp add: system_apply_primary_write_def Let_def split: prod.splits)

text \<open>
  M88 (FIDELITY_GAPS A5): replica permit acquire runs term check then GCP/MSU
  side effects before engine apply (\<^verbatim>\<open>innerAcquireReplicaOperationPermit\<close>).
\<close>

definition system_replica_permit_view ::
  "allocation_id \<Rightarrow> system_state \<Rightarrow> replica_permit_state"
  where
  "system_replica_permit_view aid st =
     \<lparr>
       rps_terms             = sys_terms st,
       rps_permits           = sys_permits st,
       rps_global_checkpoint = res_global_checkpoint (sys_replicas st aid),
       rps_msu               = res_msu (sys_replicas st aid)
     \<rparr>"

definition system_apply_replica_permit ::
  "allocation_id \<Rightarrow> primary_term \<Rightarrow> seq_no \<Rightarrow> seq_no \<Rightarrow> system_state \<Rightarrow>
     replica_permit_outcome \<times> system_state"
  where
  "system_apply_replica_permit aid op_term gcp msu_marker st =
     (let (outcome, rps') =
            acquire_replica_permit_with_effects op_term gcp msu_marker
              (system_replica_permit_view aid st)
      in (outcome,
          st\<lparr>
            sys_permits := rps_permits rps',
            sys_replicas := (sys_replicas st)(aid := (sys_replicas st aid)\<lparr>
              res_msu               := rps_msu rps',
              res_global_checkpoint := rps_global_checkpoint rps'
            \<rparr>)
          \<rparr>))"

lemma system_apply_replica_permit_preserves_tracker:
  "sys_tracker (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_tracker st"
  by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_apply_replica_permit_preserves_recovery:
  "sys_recovery (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_recovery st"
  by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_apply_replica_permit_preserves_listeners:
  "sys_listeners (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_listeners st"
  by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_apply_replica_permit_preserves_replication:
  "sys_replications (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_replications st"
  by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_apply_replica_permit_preserves_terms:
  "sys_terms (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_terms st"
  by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_apply_replica_permit_preserves_receipts:
  "sys_primary (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_primary st"
  "sys_accepted_writes (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_accepted_writes st"
  "sys_acked_writes (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_acked_writes st"
  "sys_refreshed_writes (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_refreshed_writes st"
  "sys_restored_versions (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_restored_versions st"
  "sys_retired_allocations (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_retired_allocations st"
  "sys_routing (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_routing st"
  by (simp_all add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_apply_replica_permit_keeps_replica_lcp:
  "res_lcp (sys_replicas (snd (system_apply_replica_permit aid op_term gcp msu_marker st))
              aid') =
     res_lcp (sys_replicas st aid')"
  by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)

text \<open>
  The replication group sampled after a primary op
  (\<^verbatim>\<open>ReplicationGroup\<close>, \<^verbatim>\<open>ReplicationOperation.handlePrimaryResult\<close>):
  in-sync copies with a routing entry are replication targets, in-sync copies
  without one are unavailable and get marked stale; the copy running the
  operation is skipped (\<^verbatim>\<open>performOnReplicas\<close> compares with
  \<^verbatim>\<open>primary.routingEntry()\<close>). The tracker has no \<^verbatim>\<open>tracked\<close> flag, so
  copies still recovering are not targets (FIDELITY_GAPS B11/B12).
\<close>

definition system_replication_targets :: "system_state \<Rightarrow> allocation_id set" where
  "system_replication_targets st =
     rt_in_sync (sys_tracker st) \<inter> srv_assigned (sys_routing st)
     - set_option (sys_primary_aid st)"

definition system_unavailable_in_sync :: "system_state \<Rightarrow> allocation_id set" where
  "system_unavailable_in_sync st =
     rt_in_sync (sys_tracker st) - srv_assigned (sys_routing st)
     - set_option (sys_primary_aid st)"

text \<open>
  The replica request for a write carries the seqno, term and version the
  primary assigned (\<^verbatim>\<open>TransportShardBulkAction\<close> replica requests,
  \<^verbatim>\<open>Engine.Operation.Origin.REPLICA\<close>).
\<close>

definition replica_op_of_receipt :: "write_receipt \<Rightarrow> replica_operation" where
  "replica_op_of_receipt w =
     \<lparr>
       ro_id           = wr_id w,
       ro_kind         = (case wr_kind w of
                            Primary_index \<Rightarrow> Replica_index
                          | Primary_delete \<Rightarrow> Replica_delete),
       ro_seq_no       = wr_seq_no w,
       ro_primary_term = wr_term w,
       ro_origin       = Origin_replica,
       ro_doc_version  = wr_version w,
       ro_content      = wr_content w
     \<rparr>"

text \<open>
  M94: the engine a promoted copy brings to the primary role. In Java it is
  the same \<^verbatim>\<open>InternalEngine\<close>: its live version map, checkpoint tracker,
  Lucene store and max-seqno-of-updates carry over. Replica engines have no
  translog, auto-id clock or translog location yet (FIDELITY_GAPS A5, B2).
\<close>

definition engine_of_replica :: "replica_engine_state \<Rightarrow> primary_engine_state" where
  "engine_of_replica res =
     \<lparr>
       pes_version_map       = res_version_map res,
       pes_lcp               = res_lcp res,
       pes_auto_id           = auto_id_initial,
       pes_lucene            = res_lucene res,
       pes_translog          = translog_initial,
       pes_msu               = res_msu res,
       pes_last_translog_loc = None
     \<rparr>"

text \<open>
  M94: a copy takes the primary role when it applies a routing table that
  makes it primary with a newer term (\<^verbatim>\<open>IndexShard.updateShardState\<close>). Its
  replica engine becomes the primary engine and its tracker is its own
  replica-mode tracker. The old primary's operation permits, uid locks,
  after-write action and relocation go with the old primary, and the write
  history restarts: accepted, acked and refreshed writes and their
  replication operations are history since the last crash or primary change.
  Which acked writes survive a failover is FIDELITY_GAPS A9. The shard's
  operation term rises only in the promoted copy's blocked section
  (\<open>sys_promotion_activate\<close>): Java asserts that a copy's term is only
  increased as part of its promotion (\<^verbatim>\<open>IndexShard.java:690\<close>).
\<close>

definition system_hand_over_primary ::
  "allocation_id \<Rightarrow> system_state \<Rightarrow> system_state"
  where
  "system_hand_over_primary aid st =
     st\<lparr>
       sys_primary := engine_of_replica (sys_replicas st aid),
       sys_primary_aid := Some aid,
       sys_tracker :=
         tracker_as_replica (res_global_checkpoint (sys_replicas st aid)) (sys_tracker st),
       sys_permits := operation_permits_initial,
       sys_promotion := Some (primary_promotion_initial (srv_primary_term (sys_routing st))),
       sys_relocation := None,
       sys_held_doc_ids := {},
       sys_realtime := realtime_get_initial,
       sys_after_write := None,
       sys_replications := Map.empty,
       sys_accepted_writes := {},
       sys_acked_writes := {},
       sys_refreshed_writes := {},
       sys_restored_versions := primary_current_version (engine_of_replica (sys_replicas st aid))
     \<rparr>"

text \<open>
  M95: a primary relocation (\<^verbatim>\<open>IndexShard.relocated\<close>,
  \<^verbatim>\<open>IndexShard.java:874-968\<close>) starts once the target's recovery has marked it
  in-sync (\<^verbatim>\<open>RecoverySourceHandler.finalizeRecovery\<close>,
  \<^verbatim>\<open>RecoverySourceHandler.java:1182-1232\<close>). It blocks the shard's operation
  permits and waits for them to drain. A primary write holds its permit until its
  replication operation and after-write actions are done, so the drain also waits
  for those. The handoff then checks the routing and that no primary-replica
  resync runs (\<^verbatim>\<open>verifyRelocatingState\<close>, \<^verbatim>\<open>IndexShard.java:970-999\<close>), and
  that the tracker still knows the target
  (\<^verbatim>\<open>ReplicationTracker.startRelocationHandoff\<close>).
\<close>

definition system_writes_finished :: "system_state \<Rightarrow> bool" where
  "system_writes_finished st \<longleftrightarrow>
     sys_after_write st = None
     \<and> (\<forall>w \<in> sys_accepted_writes st.
          \<exists>rop. sys_replications st w = Some rop \<and> rop_finished rop)"

definition system_resync_in_progress :: "system_state \<Rightarrow> bool" where
  "system_resync_in_progress st \<longleftrightarrow>
     (\<exists>pps. sys_promotion st = Some pps \<and> pps_phase pps = Promotion_resyncing)"

text \<open>
  M95: the end of the handoff. The target activates with the source's primary
  context (\<^verbatim>\<open>IndexShard.activateWithPrimaryContext\<close>) and is now the copy
  acting as primary. The source's tracker goes to replica mode
  (\<^verbatim>\<open>completeRelocationHandoff\<close>), and its engine serves as a replica of the
  target until the master removes it. The target's engine is taken to be the
  source's engine at the handoff (doc/decisions.md D26): the model does not
  replay the recovery that brought the target up to date (FIDELITY_GAPS B11),
  so the primary engine, its realtime map and listeners, the write history and
  the operation term carry over. A relocation does not change the primary term.
  The target has its own operation permits, uid locks and no promotion state.
\<close>

definition replica_engine_of_primary ::
  "primary_engine_state \<Rightarrow> seq_no \<Rightarrow> replica_engine_state"
  where
  "replica_engine_of_primary pes gcp =
     \<lparr>
       res_version_map       = pes_version_map pes,
       res_lcp               = pes_lcp pes,
       res_msu               = pes_msu pes,
       res_global_checkpoint = gcp,
       res_lucene            = pes_lucene pes
     \<rparr>"

definition system_complete_relocation_handoff ::
  "allocation_id \<Rightarrow> allocation_id \<Rightarrow> system_state \<Rightarrow> system_state"
  where
  "system_complete_relocation_handoff source target st =
     st\<lparr>
       sys_primary_aid := Some target,
       sys_tracker := activate_with_primary_context (sys_tracker st),
       sys_replicas := (sys_replicas st)(source :=
         replica_engine_of_primary (sys_primary st) (rt_global_checkpoint (sys_tracker st))),
       sys_permits := operation_permits_initial,
       sys_promotion := None,
       sys_relocation := None,
       sys_held_doc_ids := {}
     \<rparr>"

inductive system_step :: "system_state \<Rightarrow> system_state \<Rightarrow> bool" where
  sys_mark_primary_applied:
    "w \<in> sys_accepted_writes st \<Longrightarrow>
     sys_replications st w = None \<Longrightarrow>
     system_step st
       (st\<lparr>sys_replications :=
             (sys_replications st)(w \<mapsto>
               mark_primary_applied (system_replication_targets st)
                 (system_unavailable_in_sync st) replication_operation_initial)\<rparr>)"
| sys_public_shard_refresh:
    "system_step st
       (st\<lparr>sys_listeners := public_shard_refresh (sys_listeners st),
           sys_refreshed_writes :=
             (if rls_allowed (sys_listeners st) then sys_accepted_writes st
              else sys_refreshed_writes st)\<rparr>)"
| sys_recovery_fail_step:
    "sys_recovery st = Some rec \<Longrightarrow>
     rec_phase rec \<noteq> Recovery_post_recovery \<Longrightarrow>
     rec_phase rec \<noteq> Recovery_failed \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recovery := Some (recovery_fail rec)\<rparr>)"
| sys_recovery_prepare_files:
    "sys_recovery st = Some rec \<Longrightarrow>
     rec_phase rec = Recovery_idle \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recovery := Some (recovery_prepare_files files rec)\<rparr>)"
| sys_recovery_send_file:
    "sys_recovery st = Some rec \<Longrightarrow>
     rec_phase rec = Recovery_prepared
     \<or> rec_phase rec = Recovery_transferring \<Longrightarrow>
     rec_files_remaining rec \<noteq> [] \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recovery := Some (recovery_send_file rec)\<rparr>)"
| sys_recovery_ack_file:
    "sys_recovery st = Some rec \<Longrightarrow>
     rec_phase rec = Recovery_transferring \<Longrightarrow>
     f \<in> rec_files_in_flight rec \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recovery := Some (recovery_ack_file f rec)\<rparr>)"
| sys_recovery_complete_file_phase:
    "sys_recovery st = Some rec \<Longrightarrow>
     rec_phase rec = Recovery_prepared
     \<or> rec_phase rec = Recovery_transferring \<Longrightarrow>
     rec_files_remaining rec = [] \<Longrightarrow>
     rec_files_in_flight rec = {} \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recovery := Some (recovery_complete_file_phase rec)\<rparr>)"
| sys_recovery_bind_starting_seq_no:
    "sys_recovery st = Some rec \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recovery :=
             Some (recovery_bind_starting_seq_no commits gcp rec)\<rparr>)"
| sys_recovery_prepare_translog:
    "sys_recovery st = Some rec \<Longrightarrow>
     rec_phase rec = Recovery_files_copied \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recovery := Some (recovery_prepare_translog ops rec)\<rparr>)"
| sys_recovery_index_translog_op:
    "sys_recovery st = Some rec \<Longrightarrow>
     rec_phase rec = Recovery_translog_ready \<Longrightarrow>
     rec_ops_remaining rec \<noteq> [] \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recovery := Some (recovery_index_translog_op rec)\<rparr>)"
| sys_recovery_finalize:
    "sys_recovery st = Some rec \<Longrightarrow>
     rec_phase rec = Recovery_translog_ready \<Longrightarrow>
     rec_ops_remaining rec = [] \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recovery := Some (recovery_finalize rec)\<rparr>)"
| sys_recovery_post_recovery:
    "sys_recovery st = Some rec \<Longrightarrow>
     rec_phase rec = Recovery_translog_replayed \<Longrightarrow>
     system_step st
       (st\<lparr>
         sys_recovery  := Some (recovery_post_recovery rec),
         sys_listeners := enable_refresh_listeners (sys_listeners st)
       \<rparr>)"
| sys_primary_post_recovery:
    "\<not> rls_allowed (sys_listeners st) \<Longrightarrow>
     system_step st
       (st\<lparr>
         sys_listeners :=
           public_shard_refresh (enable_refresh_listeners (sys_listeners st)),
         sys_refreshed_writes := sys_accepted_writes st
       \<rparr>)"
| sys_start_promotion:
    "srv_primary (sys_routing st) = Some aid \<Longrightarrow>
     pts_pending (sys_terms st) < srv_primary_term (sys_routing st) \<Longrightarrow>
     sys_primary_aid st \<noteq> Some aid \<Longrightarrow>
     system_step st (system_hand_over_primary aid st)"
| sys_promotion_activate:
    "sys_promotion st = Some pps \<Longrightarrow>
     pps_phase pps = Promotion_idle \<Longrightarrow>
     sys_primary_aid st = Some aid \<Longrightarrow>
     aid \<notin> sys_retired_allocations st \<Longrightarrow>
     bump_terms_under_block (pps_primary_term pps) (sys_terms st) (sys_permits st) =
       Some (terms', permits') \<Longrightarrow>
     activate_primary_mode aid (lcp_processed_checkpoint (pes_lcp (sys_primary st)))
       (sys_tracker st) = Some tracker1 \<Longrightarrow>
     update_local_checkpoint_may_notify aid
       (lcp_processed_checkpoint (fill_seq_no_gaps_lcp (pes_lcp (sys_primary st))))
       tracker1 = Some tracker' \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_terms := terms',
          sys_permits := permits',
          sys_tracker := tracker',
          sys_primary := (sys_primary st)\<lparr>
            pes_lcp := fill_seq_no_gaps_lcp (pes_lcp (sys_primary st))\<rparr>,
          sys_promotion :=
            Some (start_primary_replica_sync (rt_global_checkpoint tracker' + 1)
                    (lcp_max_seq_no (pes_lcp (sys_primary st))) pps)
        \<rparr>)"
| sys_master_start_relocation:
    "srv_primary (sys_routing st) = Some source \<Longrightarrow>
     source \<in> srv_serving (sys_routing st) \<Longrightarrow>
     source \<notin> srv_failed (sys_routing st) \<Longrightarrow>
     srv_relocation_target (sys_routing st) = None \<Longrightarrow>
     target \<notin> srv_assigned (sys_routing st) \<Longrightarrow>
     target \<notin> srv_failed (sys_routing st) \<Longrightarrow>
     target \<notin> sys_retired_allocations st \<Longrightarrow>
     system_step st
       (st\<lparr>sys_routing := start_primary_relocation target (sys_routing st)\<rparr>)"
| sys_relocation_block_operations:
    "sys_relocation st = None \<Longrightarrow>
     sys_primary_aid st = Some source \<Longrightarrow>
     srv_primary (sys_routing st) = Some source \<Longrightarrow>
     srv_relocation_target (sys_routing st) = Some target \<Longrightarrow>
     target \<in> rt_in_sync (sys_tracker st) \<Longrightarrow>
     rt_primary_mode (sys_tracker st) \<Longrightarrow>
     begin_block_operations (sys_permits st) = Some permits' \<Longrightarrow>
     system_step st
       (st\<lparr>sys_permits := permits', sys_relocation := Some (relocation_initial target)\<rparr>)"
| sys_relocation_drain:
    "sys_relocation st = Some rel \<Longrightarrow>
     rel_phase rel = Relocation_blocked \<Longrightarrow>
     acquire_block_when_drained (sys_permits st) = Some permits' \<Longrightarrow>
     system_writes_finished st \<Longrightarrow>
     system_step st
       (st\<lparr>sys_permits := permits',
           sys_relocation := Some (rel\<lparr>rel_phase := Relocation_drained\<rparr>)\<rparr>)"
| sys_relocation_start_handoff:
    "sys_relocation st = Some rel \<Longrightarrow>
     rel_phase rel = Relocation_drained \<Longrightarrow>
     sys_primary_aid st = Some source \<Longrightarrow>
     srv_primary (sys_routing st) = Some source \<Longrightarrow>
     source \<in> srv_serving (sys_routing st) \<Longrightarrow>
     srv_relocation_target (sys_routing st) = Some (rel_target rel) \<Longrightarrow>
     \<not> system_resync_in_progress st \<Longrightarrow>
     rt_local_checkpoints (sys_tracker st) (rel_target rel) \<noteq> None \<Longrightarrow>
     start_relocation_handoff (sys_tracker st) = Some tracker' \<Longrightarrow>
     system_step st
       (st\<lparr>sys_tracker := tracker',
           sys_relocation := Some (rel\<lparr>rel_phase := Relocation_handoff_started\<rparr>)\<rparr>)"
| sys_relocation_complete_handoff:
    "sys_relocation st = Some rel \<Longrightarrow>
     rel_phase rel = Relocation_handoff_started \<Longrightarrow>
     sys_primary_aid st = Some source \<Longrightarrow>
     system_step st (system_complete_relocation_handoff source (rel_target rel) st)"
| sys_relocation_abort_handoff:
    "sys_relocation st = Some rel \<Longrightarrow>
     rel_phase rel = Relocation_handoff_started \<Longrightarrow>
     abort_relocation_handoff (sys_tracker st) = Some tracker' \<Longrightarrow>
     release_block_operations (sys_permits st) = Some permits' \<Longrightarrow>
     system_step st
       (st\<lparr>sys_tracker := tracker', sys_permits := permits', sys_relocation := None\<rparr>)"
| sys_relocation_fail_blocked:
    "sys_relocation st = Some rel \<Longrightarrow>
     rel_phase rel = Relocation_blocked \<Longrightarrow>
     abandon_block_operations (sys_permits st) = Some permits' \<Longrightarrow>
     system_step st (st\<lparr>sys_permits := permits', sys_relocation := None\<rparr>)"
| sys_relocation_fail_drained:
    "sys_relocation st = Some rel \<Longrightarrow>
     rel_phase rel = Relocation_drained \<Longrightarrow>
     release_block_operations (sys_permits st) = Some permits' \<Longrightarrow>
     system_step st (st\<lparr>sys_permits := permits', sys_relocation := None\<rparr>)"
| sys_master_complete_relocation:
    "srv_relocation_target (sys_routing st) = Some target \<Longrightarrow>
     srv_primary (sys_routing st) \<noteq> None \<Longrightarrow>
     sys_primary_aid st = Some target \<Longrightarrow>
     system_step st
       (st\<lparr>sys_routing := complete_primary_relocation (sys_routing st)\<rparr>)"
| sys_resync_send_one:
    "sys_promotion st = Some pps \<Longrightarrow>
     pps_phase pps = Promotion_resyncing \<Longrightarrow>
     pps_resync_remaining pps \<noteq> [] \<Longrightarrow>
     system_step st
       (st\<lparr>sys_promotion := Some (resync_send_one pps)\<rparr>)"
| sys_resync_ack_one:
    "sys_promotion st = Some pps \<Longrightarrow>
     pps_phase pps = Promotion_resyncing \<Longrightarrow>
     sn \<in> pps_resync_in_flight pps \<Longrightarrow>
     system_step st
       (st\<lparr>sys_promotion := Some (resync_ack_one sn pps)\<rparr>)"
| sys_complete_primary_replica_sync:
    "sys_promotion st = Some pps \<Longrightarrow>
     pps_phase pps = Promotion_resyncing \<Longrightarrow>
     pps_resync_remaining pps = [] \<Longrightarrow>
     pps_resync_in_flight pps = {} \<Longrightarrow>
     system_step st
       (st\<lparr>sys_promotion := Some (complete_primary_replica_sync pps)\<rparr>)"
| sys_assign_shard_copy:
    "aid \<notin> srv_failed (sys_routing st) \<Longrightarrow>
     system_step st
       (st\<lparr>sys_routing :=
             (let r = sys_routing st
              in r\<lparr>
                srv_assigned := insert aid (srv_assigned r),
                srv_serving  := insert aid (srv_serving r),
                srv_tracker  := add_in_sync aid
                                  (update_local_checkpoint aid cp (srv_tracker r)),
                srv_primary  := (case srv_primary r of
                                   None \<Rightarrow> Some aid
                                 | Some _ \<Rightarrow> srv_primary r)
              \<rparr>)\<rparr>)"
| sys_master_promote_replica:
    "srv_primary (sys_routing st) = None \<Longrightarrow>
     aid \<in> srv_serving (sys_routing st) \<Longrightarrow>
     aid \<notin> srv_failed (sys_routing st) \<Longrightarrow>
     aid \<in> rt_in_sync (srv_tracker (sys_routing st)) \<Longrightarrow>
     aid \<notin> sys_retired_allocations st \<Longrightarrow>
     system_step st
       (st\<lparr>sys_routing := promote_replica_to_primary aid (sys_routing st)\<rparr>)"
| sys_fail_shard_copy:
    "system_step st
       (st\<lparr>sys_routing :=
             fail_shard_copy aid modify_step outcome (sys_routing st)\<rparr>)"
| sys_fail_node_copies:
    "system_step st
       (st\<lparr>sys_routing :=
             fail_node_copies aids modify_step outcome (sys_routing st)\<rparr>)"
| sys_unassign_shard_copy:
    "system_step st
       (st\<lparr>sys_routing :=
             unassign_shard_copy aid modify_step outcome (sys_routing st)\<rparr>)"
| sys_reassign_shard_start_recovery:
    "sys_recovery st = None \<Longrightarrow>
     aid \<notin> srv_assigned (sys_routing st) \<Longrightarrow>
     aid \<notin> srv_failed (sys_routing st) \<Longrightarrow>
     system_step st
       (st\<lparr>
         sys_routing  := reassign_shard_copy aid cp modify_step outcome (sys_routing st),
         sys_recovery := Some (recovery_initial source_lucene tr)
       \<rparr>)"
| sys_send_message:
    "system_step st
       (st\<lparr>sys_messages := send_message m (sys_messages st)\<rparr>)"
| sys_deliver_message:
    "bag_has (sys_messages st) m \<Longrightarrow>
     system_step st
       (st\<lparr>sys_messages := deliver_message m (sys_messages st)\<rparr>)"
| sys_drop_message:
    "bag_has (sys_messages st) m \<Longrightarrow>
     system_step st
       (st\<lparr>sys_messages := drop_message m (sys_messages st)\<rparr>)"
| sys_duplicate_message:
    "bag_has (sys_messages st) m \<Longrightarrow>
     system_step st
       (st\<lparr>sys_messages := duplicate_message m (sys_messages st)\<rparr>)"
| sys_capture_baseline:
    "system_step st
       (st\<lparr>sys_baseline :=
             capture_baseline
               \<lparr>
                 ve_lucene      = pes_lucene (sys_primary st),
                 ve_translog    = pes_translog (sys_primary st),
                 ve_version_map = pes_version_map (sys_primary st),
                 ve_lcp         = pes_lcp (sys_primary st),
                 ve_auto_id     = pes_auto_id (sys_primary st)
               \<rparr>\<rparr>)"
| sys_crash:
    "system_step st
       (st\<lparr>
         sys_primary      := \<lparr>
           pes_version_map       = ve_version_map (restore_after_crash (sys_baseline st)),
           pes_lcp               = ve_lcp (restore_after_crash (sys_baseline st)),
           pes_auto_id           = ve_auto_id (restore_after_crash (sys_baseline st)),
           pes_lucene            = ve_lucene (restore_after_crash (sys_baseline st)),
           pes_translog          = ve_translog (restore_after_crash (sys_baseline st)),
           pes_msu               = msu_initial,
           pes_last_translog_loc = None
         \<rparr>,
         sys_held_doc_ids := {},
         sys_realtime     := realtime_get_initial,
         sys_replications := Map.empty,
         sys_accepted_writes := {},
         sys_acked_writes := {},
         sys_refreshed_writes := {},
         sys_restored_versions :=
           resolve_doc_version (ve_version_map (restore_after_crash (sys_baseline st)))
             (ve_lucene (restore_after_crash (sys_baseline st)))
       \<rparr>)"
| sys_refresh_cs_view:
    "system_step st
       (system_set_cs_observer st
          (refresh_cluster_state_view (system_cs_observer st)))"
| sys_adversary_cs_rmw:
    "system_step st
       (system_set_cs_observer st
          (adversary_cluster_state_rmw modify_step outcome (system_cs_observer st)))"
| sys_cs_rmw_from_view:
    "system_step st
       (system_set_cs_observer st
          (rmw_from_view modify_step outcome (system_cs_observer st)))"
| sys_acquire_doc_lock:
    "\<not> holds_doc_id_lock (sys_held_doc_ids st) doc \<Longrightarrow>
     system_step st
       (st\<lparr>sys_held_doc_ids := insert doc (sys_held_doc_ids st)\<rparr>)"
| sys_release_doc_lock:
    "system_step st
       (st\<lparr>sys_held_doc_ids := sys_held_doc_ids st - {doc}\<rparr>)"
| sys_primary_write_locked:
    "holds_doc_id_lock (sys_held_doc_ids st) (pwr_id req) \<Longrightarrow>
     op_active (sys_permits st) > 0 \<Longrightarrow>
     pt = pts_operation (sys_terms st) \<Longrightarrow>
     primary_append_only_fresh req (sys_primary st) \<Longrightarrow>
     system_step st (system_apply_primary_write req pt st)"
| sys_force_refresh_wait_until:
    "system_step st
       (st\<lparr>sys_listeners :=
             force_refresh_for_wait_until max_listeners (sys_listeners st),
           sys_refreshed_writes :=
             (if rls_allowed (sys_listeners st)
                 \<and> \<not> length (rls_listeners (sys_listeners st)) < max_listeners
              then sys_accepted_writes st else sys_refreshed_writes st)\<rparr>)"
| sys_advance_msu:
    "system_step st
       (st\<lparr>sys_msu := advance_max_seq_no_of_updates seq_no (sys_msu st)\<rparr>)"
| sys_set_durability:
    "system_step st (st\<lparr>sys_durability := durability\<rparr>)"
| sys_after_write_start:
    "sys_after_write st = None \<Longrightarrow>
     system_step st
       (st\<lparr>sys_after_write :=
             Some (after_write_initial (sys_durability st) loc needs_refresh tr)\<rparr>)"
| sys_after_write_finish_core:
    "sys_after_write st = Some awa \<Longrightarrow>
     system_step st
       (st\<lparr>sys_after_write := Some (after_write_finish_core awa)\<rparr>)"
| sys_after_write_sync:
    "sys_after_write st = Some awa \<Longrightarrow>
     awa_sync_pending awa \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_after_write := Some (sync_after_write awa),
          sys_primary := (sys_primary st)\<lparr>
            pes_lcp :=
              lcp_mark_persisted
                (lcp_processed_checkpoint (pes_lcp (sys_primary st)))
                (pes_lcp (sys_primary st))
          \<rparr>
        \<rparr>)"
| sys_after_write_finish_refresh:
    "sys_after_write st = Some awa \<Longrightarrow>
     awa_refresh_pending awa \<Longrightarrow>
     awa_location awa = Some loc \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_after_write := Some (after_write_finish_refresh awa),
          sys_listeners := post_write_refresh policy loc (sys_listeners st),
          sys_refreshed_writes :=
            (if rls_allowed (sys_listeners st) \<and> policy = Refresh_immediate
             then sys_accepted_writes st else sys_refreshed_writes st)
        \<rparr>)"
| sys_after_write_clear:
    "sys_after_write st = Some awa \<Longrightarrow>
     after_write_may_respond awa \<Longrightarrow>
     system_step st (st\<lparr>sys_after_write := None\<rparr>)"
| sys_ack_write:
    "system_ack_ok st w \<Longrightarrow>
     system_step st (st\<lparr>sys_acked_writes := insert w (sys_acked_writes st)\<rparr>)"
| sys_permits_try_acquire:
    "try_acquire_permit (sys_permits st) = Some (permits', acquired) \<Longrightarrow>
     system_step st (st\<lparr>sys_permits := permits'\<rparr>)"
| sys_permits_release:
    "release_permit (sys_permits st) = Some permits' \<Longrightarrow>
     system_step st (st\<lparr>sys_permits := permits'\<rparr>)"
| sys_replica_permit_acquire:
    "system_apply_replica_permit aid op_term gcp msu_marker st = (outcome, st') \<Longrightarrow>
     system_step st st'"
| sys_replica_apply:
    "op_active (sys_permits st) > 0 \<Longrightarrow>
     system_step st
       (st\<lparr>sys_replicas :=
             (sys_replicas st)(aid := snd (replica_apply_step op (sys_replicas st aid)))\<rparr>)"
| sys_replica_apply_success:
    "op_active (sys_permits st) > 0 \<Longrightarrow>
     sys_replications st w = Some rop \<Longrightarrow>
     record_replica_response aid Replica_success rop = Some rop' \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_replicas :=
            (sys_replicas st)(aid :=
               snd (replica_apply_step (replica_op_of_receipt w) (sys_replicas st aid))),
          sys_replications := (sys_replications st)(w \<mapsto> rop')
        \<rparr>)"
| sys_replication_record_failure:
    "sys_replications st w = Some rop \<Longrightarrow>
     record_replica_response aid Replica_failure rop = Some rop' \<Longrightarrow>
     system_step st (st\<lparr>sys_replications := (sys_replications st)(w \<mapsto> rop')\<rparr>)"
| sys_replication_no_longer_primary:
    "sys_replications st w = Some rop \<Longrightarrow>
     fail_no_longer_primary aid rop = Some rop' \<Longrightarrow>
     system_step st (st\<lparr>sys_replications := (sys_replications st)(w \<mapsto> rop')\<rparr>)"
| sys_replication_complete_mark_stale:
    "sys_replications st w = Some rop \<Longrightarrow>
     complete_mark_stale aid rop = Some rop' \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_replications := (sys_replications st)(w \<mapsto> rop'),
          sys_tracker := remove_in_sync aid (sys_tracker st),
          sys_retired_allocations := insert aid (sys_retired_allocations st)
        \<rparr>)"
| sys_replication_complete_fail_shard:
    "sys_replications st w = Some rop \<Longrightarrow>
     complete_fail_shard aid rop = Some rop' \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_replications := (sys_replications st)(w \<mapsto> rop'),
          sys_tracker := remove_in_sync aid (sys_tracker st),
          sys_retired_allocations := insert aid (sys_retired_allocations st)
        \<rparr>)"
| sys_tracker_activate_primary:
    "activate_primary_mode primary_aid local_checkpoint (sys_tracker st) =
       Some tracker' \<Longrightarrow>
     primary_aid \<notin> sys_retired_allocations st \<Longrightarrow>
     local_checkpoint = lcp_processed_checkpoint (pes_lcp (sys_primary st)) \<Longrightarrow>
     srv_primary (sys_routing st) = Some primary_aid \<Longrightarrow>
     sys_primary_aid st = None \<or> sys_primary_aid st = Some primary_aid \<Longrightarrow>
     sys_promotion st = None \<Longrightarrow>
     system_step st (st\<lparr>sys_tracker := tracker', sys_primary_aid := Some primary_aid\<rparr>)"
| sys_tracker_begin_mark_in_sync:
    "begin_mark_allocation_in_sync allocation_id local_checkpoint (sys_tracker st) =
       Some (tracker', waiting) \<Longrightarrow>
     allocation_id \<notin> sys_retired_allocations st \<Longrightarrow>
     system_step st (st\<lparr>sys_tracker := tracker'\<rparr>)"
| sys_tracker_lcp_may_notify:
    "update_local_checkpoint_may_notify allocation_id local_checkpoint
       (sys_tracker st) = Some tracker' \<Longrightarrow>
     allocation_id \<notin> sys_retired_allocations st \<Longrightarrow>
     system_step st (st\<lparr>sys_tracker := tracker'\<rparr>)"
| sys_tracker_interrupt_pending:
    "system_step st
       (st\<lparr>sys_tracker :=
             interrupt_pending_in_sync_wait allocation_id (sys_tracker st)\<rparr>)"
| sys_tracker_update_from_master:
    "update_from_master version in_sync_ids initializing_ids (sys_tracker st) =
       Some tracker' \<Longrightarrow>
     in_sync_ids \<inter> sys_retired_allocations st = {} \<Longrightarrow>
     system_step st (st\<lparr>sys_tracker := tracker'\<rparr>)"

definition system_is_initial :: "system_state \<Rightarrow> bool" where
  "system_is_initial st \<longleftrightarrow>
     (\<exists>required initial_gcp term initial_cs.
        st = system_initial required initial_gcp term initial_cs)"

interpretation document_write_system:
  transition_system system_is_initial system_step
  .

abbreviation system_reachable :: "system_state \<Rightarrow> bool" where
  "system_reachable \<equiv> document_write_system.reachable"

lemma force_refresh_preserves_allowed:
  "rls_allowed (force_refresh_for_wait_until max_listeners st) = rls_allowed st"
  by (simp add: force_refresh_for_wait_until_def refresh_with_source_def
                public_shard_refresh_preserves_allowed)

lemma bump_terms_under_block_well_formed:
  assumes "primary_terms_well_formed terms"
    and "bump_terms_under_block new_term terms permits = Some (terms', permits')"
  shows "primary_terms_well_formed terms'"
  using assms
  by (auto simp: bump_terms_under_block_def begin_primary_term_bump_def
                 apply_operation_primary_term_def primary_terms_well_formed_def
                 begin_block_operations_def acquire_block_when_drained_def
                 release_block_operations_def Let_def
          split: option.splits if_splits)

lemma system_step_tracker_unchanged_or_gcp_ok:
  assumes step: "system_step st st'"
    and g: "system_guarantee_holds st"
  shows "system_gcp_ok st'"
proof -
  from g have gcp0: "system_gcp_ok st"
    by (simp add: system_guarantee_holds_def)
  show ?thesis
    using step
  proof (cases)
    case (sys_tracker_activate_primary primary_aid local_checkpoint tracker')
    then have act: "activate_primary_mode primary_aid local_checkpoint (sys_tracker st) =
                      Some tracker'"
      and "sys_tracker st' = tracker'" by simp_all
    from gcp0 have "tracker_gcp_ok (sys_tracker st)" by (simp add: system_gcp_ok_def)
    then have "tracker_gcp_ok tracker'"
      using act by (rule activate_primary_preserves_tracker_gcp_ok)
    then show ?thesis using \<open>sys_tracker st' = tracker'\<close>
      by (simp add: system_gcp_ok_def)
  next
    case (sys_start_promotion aid)
    from gcp0 have "tracker_gcp_ok (sys_tracker st)" by (simp add: system_gcp_ok_def)
    then show ?thesis
      using sys_start_promotion
      by (simp add: system_gcp_ok_def system_hand_over_primary_def tracker_as_replica_gcp_ok)
  next
    case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
    then have act: "activate_primary_mode aid
                      (lcp_processed_checkpoint (pes_lcp (sys_primary st)))
                      (sys_tracker st) = Some tracker1"
      and nt: "update_local_checkpoint_may_notify aid
                 (lcp_processed_checkpoint (fill_seq_no_gaps_lcp (pes_lcp (sys_primary st))))
                 tracker1 = Some tracker'"
      and tr': "sys_tracker st' = tracker'" by simp_all
    from gcp0 have "tracker_gcp_ok (sys_tracker st)" by (simp add: system_gcp_ok_def)
    then have "tracker_gcp_ok tracker1"
      using act by (rule activate_primary_preserves_tracker_gcp_ok)
    then have "tracker_gcp_ok tracker'"
      using nt by (rule notify_preserves_tracker_gcp_ok)
    then show ?thesis using tr' by (simp add: system_gcp_ok_def)
  next
    case (sys_master_promote_replica aid)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_relocation_start_handoff rel source tracker')
    then have ho: "start_relocation_handoff (sys_tracker st) = Some tracker'"
      and tr': "sys_tracker st' = tracker'" by simp_all
    from gcp0 have "tracker_gcp_ok (sys_tracker st)" by (simp add: system_gcp_ok_def)
    then have "tracker_gcp_ok tracker'"
      using ho by (rule start_handoff_preserves_tracker_gcp_ok)
    then show ?thesis using tr' by (simp add: system_gcp_ok_def)
  next
    case (sys_relocation_abort_handoff rel tracker' permits')
    then have ho: "abort_relocation_handoff (sys_tracker st) = Some tracker'"
      and tr': "sys_tracker st' = tracker'" by simp_all
    from gcp0 have "tracker_gcp_ok (sys_tracker st)" by (simp add: system_gcp_ok_def)
    then have "tracker_gcp_ok tracker'"
      using ho by (rule abort_handoff_preserves_tracker_gcp_ok)
    then show ?thesis using tr' by (simp add: system_gcp_ok_def)
  next
    case (sys_relocation_complete_handoff rel source)
    then have tr': "sys_tracker st' = activate_with_primary_context (sys_tracker st)"
      by (simp add: system_complete_relocation_handoff_def)
    from gcp0 have "tracker_gcp_ok (sys_tracker st)" by (simp add: system_gcp_ok_def)
    then have "tracker_gcp_ok (activate_with_primary_context (sys_tracker st))"
      by (rule activate_with_primary_context_preserves_tracker_gcp_ok)
    then show ?thesis using tr' by (simp add: system_gcp_ok_def)
  next
    case (sys_tracker_begin_mark_in_sync allocation_id local_checkpoint tracker' waiting)
    then have bm: "begin_mark_allocation_in_sync allocation_id local_checkpoint
                     (sys_tracker st) = Some (tracker', waiting)"
      and "st' = st\<lparr>sys_tracker := tracker'\<rparr>" by simp_all
    from gcp0 have "tracker_gcp_ok (sys_tracker st)" by (simp add: system_gcp_ok_def)
    then have "tracker_gcp_ok tracker'"
      using bm by (rule begin_mark_preserves_tracker_gcp_ok)
    then show ?thesis using \<open>st' = st\<lparr>sys_tracker := tracker'\<rparr>\<close>
      by (simp add: system_gcp_ok_def)
  next
    case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
    then have nt: "update_local_checkpoint_may_notify allocation_id local_checkpoint
                     (sys_tracker st) = Some tracker'"
      and "st' = st\<lparr>sys_tracker := tracker'\<rparr>" by simp_all
    from gcp0 have "tracker_gcp_ok (sys_tracker st)" by (simp add: system_gcp_ok_def)
    then have "tracker_gcp_ok tracker'"
      using nt by (rule notify_preserves_tracker_gcp_ok)
    then show ?thesis using \<open>st' = st\<lparr>sys_tracker := tracker'\<rparr>\<close>
      by (simp add: system_gcp_ok_def)
  next
    case (sys_tracker_interrupt_pending allocation_id)
    then have "st' = st\<lparr>sys_tracker :=
                          interrupt_pending_in_sync_wait allocation_id
                            (sys_tracker st)\<rparr>" by simp
    from gcp0 have "tracker_gcp_ok (sys_tracker st)" by (simp add: system_gcp_ok_def)
    then have "tracker_gcp_ok
                 (interrupt_pending_in_sync_wait allocation_id (sys_tracker st))"
      by (rule interrupt_preserves_tracker_gcp_ok)
    then show ?thesis using \<open>st' = st\<lparr>sys_tracker :=
                          interrupt_pending_in_sync_wait allocation_id
                            (sys_tracker st)\<rparr>\<close>
      by (simp add: system_gcp_ok_def)
  next
    case (sys_tracker_update_from_master version in_sync_ids initializing_ids tracker')
    then have uf: "update_from_master version in_sync_ids initializing_ids
                     (sys_tracker st) = Some tracker'"
      and "st' = st\<lparr>sys_tracker := tracker'\<rparr>" by simp_all
    from gcp0 have "tracker_gcp_ok (sys_tracker st)" by (simp add: system_gcp_ok_def)
    then have "tracker_gcp_ok tracker'"
      using uf by (rule update_from_master_preserves_tracker_gcp_ok)
    then show ?thesis using \<open>st' = st\<lparr>sys_tracker := tracker'\<rparr>\<close>
      by (simp add: system_gcp_ok_def)
  next
    case sys_mark_primary_applied
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case sys_public_shard_refresh
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_recovery_fail_step rec)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_recovery_prepare_files rec files)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_recovery_send_file rec)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_recovery_ack_file rec f)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_recovery_complete_file_phase rec)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_recovery_bind_starting_seq_no rec commits gcp)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_recovery_prepare_translog rec ops)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_recovery_index_translog_op rec)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_recovery_finalize rec)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_recovery_post_recovery rec)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case sys_primary_post_recovery
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_master_start_relocation source target)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_relocation_block_operations source target permits')
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_relocation_drain rel permits')
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_relocation_fail_blocked rel permits')
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_relocation_fail_drained rel permits')
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_master_complete_relocation target)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_resync_send_one pps)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_resync_ack_one pps sn)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_complete_primary_replica_sync pps)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_assign_shard_copy aid cp)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_fail_shard_copy aid modify_step outcome)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_fail_node_copies aids modify_step outcome)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_unassign_shard_copy aid modify_step outcome)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_reassign_shard_start_recovery aid cp modify_step outcome source_lucene tr)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_send_message m)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_deliver_message m)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_drop_message m)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_duplicate_message m)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case sys_capture_baseline
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case sys_crash
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case sys_refresh_cs_view
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_adversary_cs_rmw modify_step outcome)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_cs_rmw_from_view modify_step outcome)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_acquire_doc_lock doc)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_release_doc_lock doc)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_primary_write_locked req pt)
    then have "sys_tracker st' = sys_tracker st"
      by (simp add: system_apply_primary_write_preserves_tracker)
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_force_refresh_wait_until max_listeners)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_advance_msu seq_no)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_set_durability durability)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_after_write_start loc needs_refresh tr)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_after_write_finish_core awa)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_after_write_sync awa)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_after_write_finish_refresh awa loc policy)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_after_write_clear awa)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_ack_write w)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_permits_try_acquire permits' acquired)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_permits_release permits')
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    then have "sys_tracker st' = sys_tracker st"
      by (simp add: system_apply_replica_permit_preserves_tracker)
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_replica_apply aid op)
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_replica_apply_success w rop aid rop')
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_replication_record_failure w rop aid rop')
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_replication_no_longer_primary w rop aid rop')
    then have "sys_tracker st' = sys_tracker st" by simp
    then show ?thesis using gcp0 by (simp add: system_gcp_ok_def)
  next
    case (sys_replication_complete_mark_stale w rop aid rop')
    then have "sys_tracker st' = remove_in_sync aid (sys_tracker st)" by simp
    moreover from gcp0 have "tracker_gcp_ok (sys_tracker st)"
      by (simp add: system_gcp_ok_def)
    then have "tracker_gcp_ok (remove_in_sync aid (sys_tracker st))"
      by (rule remove_in_sync_preserves_tracker_gcp_ok)
    ultimately show ?thesis by (simp add: system_gcp_ok_def)
  next
    case (sys_replication_complete_fail_shard w rop aid rop')
    then have "sys_tracker st' = remove_in_sync aid (sys_tracker st)" by simp
    moreover from gcp0 have "tracker_gcp_ok (sys_tracker st)"
      by (simp add: system_gcp_ok_def)
    then have "tracker_gcp_ok (remove_in_sync aid (sys_tracker st))"
      by (rule remove_in_sync_preserves_tracker_gcp_ok)
    ultimately show ?thesis by (simp add: system_gcp_ok_def)
  qed
qed

lemma system_listeners_allowed_cong:
  assumes "sys_recovery a = sys_recovery b"
    and "sys_listeners a = sys_listeners b"
  shows "system_listeners_allowed_after_recovery a =
         system_listeners_allowed_after_recovery b"
  unfolding system_listeners_allowed_after_recovery_def
  using assms by (auto split: option.split)

lemma system_step_preserves_listeners_allowed:
  assumes "system_listeners_allowed_after_recovery st"
    and "system_step st st'"
  shows "system_listeners_allowed_after_recovery st'"
  using assms(2)
proof (cases)
  case sys_mark_primary_applied
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case sys_public_shard_refresh
  then have rec_eq: "sys_recovery st' = sys_recovery st" by simp
  from sys_public_shard_refresh
  have allowed_eq:
    "rls_allowed (sys_listeners st') = rls_allowed (sys_listeners st)"
    by (simp add: public_shard_refresh_preserves_allowed)
  show ?thesis
    using assms(1) rec_eq allowed_eq
    by (auto simp: system_listeners_allowed_after_recovery_def split: option.split)
next
  case (sys_recovery_fail_step rec)
  then show ?thesis
    by (simp add: system_listeners_allowed_after_recovery_def recovery_fail_def)
next
  case (sys_recovery_prepare_files rec files)
  then have eqs: "sys_listeners st' = sys_listeners st" by simp
  from sys_recovery_prepare_files eqs assms(1) show ?thesis
    by (simp add: system_listeners_allowed_after_recovery_def recovery_prepare_files_def)
next
  case (sys_recovery_send_file rec)
  then obtain f rest where rem: "rec_files_remaining rec = f # rest"
    by (cases "rec_files_remaining rec") auto
  from sys_recovery_send_file rem assms(1) show ?thesis
    by (simp add: system_listeners_allowed_after_recovery_def recovery_send_file_def)
next
  case (sys_recovery_ack_file rec f)
  then show ?thesis
    using assms(1)
    by (simp add: system_listeners_allowed_after_recovery_def recovery_ack_file_def)
next
  case (sys_recovery_complete_file_phase rec)
  then show ?thesis
    using assms(1)
    by (simp add: system_listeners_allowed_after_recovery_def
                  recovery_complete_file_phase_def)
next
  case (sys_recovery_bind_starting_seq_no rec commits gcp)
  then show ?thesis
    using assms(1)
    by (simp add: system_listeners_allowed_after_recovery_def
                  recovery_bind_starting_seq_no_def)
next
  case (sys_recovery_prepare_translog rec ops)
  then show ?thesis
    using assms(1)
    by (simp add: system_listeners_allowed_after_recovery_def
                  recovery_prepare_translog_def)
next
  case (sys_recovery_index_translog_op rec)
  then obtain op rest where rem: "rec_ops_remaining rec = op # rest"
    by (cases "rec_ops_remaining rec") auto
  from sys_recovery_index_translog_op rem assms(1)
  show ?thesis
    by (simp add: system_listeners_allowed_after_recovery_def
                  recovery_index_translog_op_def Let_def)
next
  case (sys_recovery_finalize rec)
  then show ?thesis
    using assms(1)
    by (simp add: system_listeners_allowed_after_recovery_def recovery_finalize_def)
next
  case (sys_recovery_post_recovery rec)
  then show ?thesis
    by (simp add: system_listeners_allowed_after_recovery_def
                  recovery_post_recovery_def enable_refresh_listeners_def)
next
  case sys_primary_post_recovery
  then show ?thesis
    by (simp add: system_listeners_allowed_after_recovery_def
                  public_shard_refresh_preserves_allowed enable_refresh_listeners_def
             split: option.splits)
next
  case (sys_start_promotion aid)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st"
    by (simp_all add: system_hand_over_primary_def)
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_master_start_relocation source target)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_relocation_block_operations source target permits')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_relocation_drain rel permits')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_relocation_start_handoff rel source tracker')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_relocation_complete_handoff rel source)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st"
    by (simp_all add: system_complete_relocation_handoff_def)
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_relocation_abort_handoff rel tracker' permits')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_relocation_fail_blocked rel permits')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_relocation_fail_drained rel permits')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_master_complete_relocation target)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_resync_send_one pps)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_resync_ack_one pps sn)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_complete_primary_replica_sync pps)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_assign_shard_copy aid cp)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_master_promote_replica aid)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_fail_shard_copy aid modify_step outcome)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_fail_node_copies aids modify_step outcome)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_unassign_shard_copy aid modify_step outcome)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_reassign_shard_start_recovery aid cp modify_step outcome
                                          source_lucene tr)
  then show ?thesis
    using assms(1)
    by (simp add: system_listeners_allowed_after_recovery_def
                  recovery_initial_def)
next
  case (sys_send_message m)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_deliver_message m)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_drop_message m)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_duplicate_message m)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case sys_capture_baseline
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case sys_crash
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case sys_refresh_cs_view
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_adversary_cs_rmw modify_step outcome)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_cs_rmw_from_view modify_step outcome)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_acquire_doc_lock doc)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_release_doc_lock doc)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_primary_write_locked req pt)
  then have rec_eq: "sys_recovery st' = sys_recovery st"
    by (simp add: system_apply_primary_write_preserves_recovery)
  from sys_primary_write_locked
  have allowed_eq:
    "rls_allowed (sys_listeners st') = rls_allowed (sys_listeners st)"
    by (simp add: system_apply_primary_write_preserves_allowed)
  show ?thesis
    using assms(1) rec_eq allowed_eq
    by (auto simp: system_listeners_allowed_after_recovery_def split: option.split)
next
  case (sys_force_refresh_wait_until max_listeners)
  then have rec_eq: "sys_recovery st' = sys_recovery st" by simp
  from sys_force_refresh_wait_until
  have allowed_eq:
    "rls_allowed (sys_listeners st') = rls_allowed (sys_listeners st)"
    by (simp add: force_refresh_preserves_allowed)
  show ?thesis
    using assms(1) rec_eq allowed_eq
    by (auto simp: system_listeners_allowed_after_recovery_def split: option.split)
next
  case (sys_advance_msu seq_no)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_set_durability durability)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_after_write_start loc needs_refresh tr)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_after_write_finish_core awa)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_after_write_sync awa)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_after_write_finish_refresh awa loc policy)
  then have "sys_recovery st' = sys_recovery st"
    and "rls_allowed (sys_listeners st') = rls_allowed (sys_listeners st)"
    by (simp_all add: post_write_refresh_def fire_covered_listeners_def
                      add_refresh_listener_def engine_refresh_external_tracked_def
                      engine_refresh_external_def lucene_refresh_def Let_def
                 split: refresh_policy.splits)
  with assms(1) show ?thesis
    by (simp add: system_listeners_allowed_after_recovery_def split: option.splits)
next
  case (sys_after_write_clear awa)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_ack_write w)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_permits_try_acquire permits' acquired)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_permits_release permits')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st"
    by (simp_all add: system_apply_replica_permit_preserves_recovery
                      system_apply_replica_permit_preserves_listeners)
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_replica_apply aid op)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_replica_apply_success w rop aid rop')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_replication_record_failure w rop aid rop')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_replication_no_longer_primary w rop aid rop')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_replication_complete_mark_stale w rop aid rop')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_replication_complete_fail_shard w rop aid rop')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_tracker_activate_primary primary_aid local_checkpoint tracker')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_tracker_begin_mark_in_sync allocation_id local_checkpoint tracker' waiting)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_tracker_interrupt_pending allocation_id)
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
next
  case (sys_tracker_update_from_master version in_sync_ids initializing_ids tracker')
  then have eqs: "sys_recovery st' = sys_recovery st"
                   "sys_listeners st' = sys_listeners st" by simp_all
  from eqs have "system_listeners_allowed_after_recovery st' =
                 system_listeners_allowed_after_recovery st"
    by (rule system_listeners_allowed_cong)
  with assms(1) show ?thesis by simp
qed

lemma crash_clears_primary_version_map:
  "pes_version_map
     (sys_primary
        (st\<lparr>
          sys_primary      := \<lparr>pes_version_map = ve_version_map (restore_after_crash (sys_baseline st)),
                   pes_lcp = ve_lcp (restore_after_crash (sys_baseline st)),
                   pes_auto_id = ve_auto_id (restore_after_crash (sys_baseline st)),
                   pes_lucene = ve_lucene (restore_after_crash (sys_baseline st)),
                   pes_translog = ve_translog (restore_after_crash (sys_baseline st)),
                   pes_msu = msu_initial,
                   pes_last_translog_loc = None\<rparr>,
          sys_held_doc_ids := {},
          sys_realtime     := realtime_get_initial
        \<rparr>)) =
   lvm_initial"
  by (simp add: restore_after_crash_def)

lemma crash_lcp_at_baseline_persisted:
  "lcp_persisted_checkpoint
     (pes_lcp
        (sys_primary
           (st\<lparr>
             sys_primary      := \<lparr>pes_version_map = ve_version_map (restore_after_crash (sys_baseline st)),
                   pes_lcp = ve_lcp (restore_after_crash (sys_baseline st)),
                   pes_auto_id = ve_auto_id (restore_after_crash (sys_baseline st)),
                   pes_lucene = ve_lucene (restore_after_crash (sys_baseline st)),
                   pes_translog = ve_translog (restore_after_crash (sys_baseline st)),
                   pes_msu = msu_initial,
                   pes_last_translog_loc = None\<rparr>,
             sys_held_doc_ids := {},
             sys_realtime     := realtime_get_initial
           \<rparr>))) =
   db_lcp_persisted (sys_baseline st)"
  by (simp add: restore_after_crash_def)


lemma system_ack_ok_ignores_relocation [simp]:
  "system_ack_ok (st\<lparr>sys_relocation := r\<rparr>) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (st\<lparr>sys_relocation := r\<rparr>) = sys_durability st"
    by (rule sys_durability_of_relocation_update)
  have a: "sys_after_write (st\<lparr>sys_relocation := r\<rparr>) = sys_after_write st"
    by (rule sys_after_write_of_relocation_update)
  have rep: "sys_replications (st\<lparr>sys_relocation := r\<rparr>) = sys_replications st"
    by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma system_ack_ok_ignores_recovery [simp]:
  "system_ack_ok (st\<lparr>sys_recovery := r\<rparr>) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (st\<lparr>sys_recovery := r\<rparr>) = sys_durability st"
    by (rule sys_durability_of_recovery_update)
  have a: "sys_after_write (st\<lparr>sys_recovery := r\<rparr>) = sys_after_write st"
    by (rule sys_after_write_of_recovery_update)
  have rep: "sys_replications (st\<lparr>sys_recovery := r\<rparr>) = sys_replications st"
    by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma system_ack_ok_ignores_promotion [simp]:
  "system_ack_ok (st\<lparr>sys_promotion := p\<rparr>) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (st\<lparr>sys_promotion := p\<rparr>) = sys_durability st"
    by (rule sys_durability_of_promotion_update)
  have a: "sys_after_write (st\<lparr>sys_promotion := p\<rparr>) = sys_after_write st"
    by (rule sys_after_write_of_promotion_update)
  have rep: "sys_replications (st\<lparr>sys_promotion := p\<rparr>) = sys_replications st"
    by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma system_ack_ok_ignores_messages [simp]:
  "system_ack_ok (st\<lparr>sys_messages := b\<rparr>) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (st\<lparr>sys_messages := b\<rparr>) = sys_durability st"
    by (rule sys_durability_of_messages_update)
  have a: "sys_after_write (st\<lparr>sys_messages := b\<rparr>) = sys_after_write st"
    by (rule sys_after_write_of_messages_update)
  have rep: "sys_replications (st\<lparr>sys_messages := b\<rparr>) = sys_replications st"
    by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma system_ack_ok_ignores_baseline [simp]:
  "system_ack_ok (st\<lparr>sys_baseline := b\<rparr>) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (st\<lparr>sys_baseline := b\<rparr>) = sys_durability st"
    by (rule sys_durability_of_baseline_update)
  have a: "sys_after_write (st\<lparr>sys_baseline := b\<rparr>) = sys_after_write st"
    by (rule sys_after_write_of_baseline_update)
  have rep: "sys_replications (st\<lparr>sys_baseline := b\<rparr>) = sys_replications st"
    by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma system_ack_ok_ignores_routing [simp]:
  "system_ack_ok (st\<lparr>sys_routing := r\<rparr>) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (st\<lparr>sys_routing := r\<rparr>) = sys_durability st"
    by (rule sys_durability_of_routing_update)
  have a: "sys_after_write (st\<lparr>sys_routing := r\<rparr>) = sys_after_write st"
    by (rule sys_after_write_of_routing_update)
  have rep: "sys_replications (st\<lparr>sys_routing := r\<rparr>) = sys_replications st"
    by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma system_ack_ok_ignores_cs_observer [simp]:
  "system_ack_ok (system_set_cs_observer st v) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (system_set_cs_observer st v) = sys_durability st"
    by (rule sys_durability_of_cs_observer_set)
  have a: "sys_after_write (system_set_cs_observer st v) = sys_after_write st"
    by (rule sys_after_write_of_cs_observer_set)
  have rep: "sys_replications (system_set_cs_observer st v) = sys_replications st"
    by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma system_ack_ok_ignores_crash_fields [simp]:
  "system_ack_ok
     (st\<lparr>sys_primary := p, sys_realtime := r, sys_held_doc_ids := h\<rparr>) w \<longleftrightarrow>
   system_ack_ok st w"
proof -
  let ?st' = "st\<lparr>sys_primary := p, sys_realtime := r, sys_held_doc_ids := h\<rparr>"
  have d: "sys_durability ?st' = sys_durability st" by simp
  have a: "sys_after_write ?st' = sys_after_write st" by simp
  have rep: "sys_replications ?st' = sys_replications st" by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma message_steps_preserve_ack_state:
  shows "system_ack_ok (st\<lparr>sys_messages := send_message m (sys_messages st)\<rparr>) w =
           system_ack_ok st w"
    and "system_ack_ok (st\<lparr>sys_messages := deliver_message m (sys_messages st)\<rparr>) w =
           system_ack_ok st w"
    and "sys_replications (st\<lparr>sys_messages := drop_message m (sys_messages st)\<rparr>) =
         sys_replications st"
  by (simp_all add: system_ack_ok_def split: option.splits)

lemma refresh_cs_view_makes_fresh:
  "view_is_fresh
     (system_cs_observer
        (system_set_cs_observer st
           (refresh_cluster_state_view (system_cs_observer st))))"
  by (simp add: system_cs_observer_def system_set_cs_observer_def
                refresh_cluster_state_view_def view_is_fresh_def)

lemma stale_cs_rmw_from_view_preserves_register:
  assumes "\<not> view_is_fresh (system_cs_observer st)"
  shows "srv_cluster
           (sys_routing
              (system_set_cs_observer st
                 (rmw_from_view modify_step outcome (system_cs_observer st)))) =
         srv_cluster (sys_routing st)"
    and "sys_cs_view
           (system_set_cs_observer st
              (rmw_from_view modify_step outcome (system_cs_observer st))) =
         sys_cs_view st"
  using assms
  by (simp_all add: system_set_cs_observer_def system_cs_observer_def
                    stale_rmw_from_view_noop)

lemma fail_shard_copy_not_serving:
  assumes "aid \<in> srv_assigned (sys_routing st)"
    and "aid \<notin> srv_failed (sys_routing st)"
    and "cluster_state_rmw_allowed
             (cluster_state_value (srv_cluster (sys_routing st)))
             modify_step
             (Cluster_state_success new_state)"
  shows "\<not> shard_copy_may_serve
           (sys_routing
              (st\<lparr>sys_routing :=
                    fail_shard_copy
                        aid
                        modify_step
                        (Cluster_state_success new_state)
                        (sys_routing st)\<rparr>))
           aid"
  using assms by (simp add: fail_implies_not_serving)

subsection \<open>Doc_Id_Lock discipline (M27)\<close>

lemma acquire_doc_lock_holds:
  assumes "\<not> holds_doc_id_lock (sys_held_doc_ids st) doc"
  shows "holds_doc_id_lock
           (sys_held_doc_ids
              (st\<lparr>sys_held_doc_ids := insert doc (sys_held_doc_ids st)\<rparr>))
           doc"
  using assms by (simp add: holds_doc_id_lock_def)

lemma acquire_doc_lock_step_holds:
  assumes "\<not> holds_doc_id_lock (sys_held_doc_ids st) doc"
  shows "holds_doc_id_lock
           (sys_held_doc_ids
              (st\<lparr>sys_held_doc_ids := insert doc (sys_held_doc_ids st)\<rparr>))
           doc"
    and "system_step st
           (st\<lparr>sys_held_doc_ids := insert doc (sys_held_doc_ids st)\<rparr>)"
proof -
  show "holds_doc_id_lock
          (sys_held_doc_ids
             (st\<lparr>sys_held_doc_ids := insert doc (sys_held_doc_ids st)\<rparr>))
          doc"
    using assms by (simp add: holds_doc_id_lock_def)
  show "system_step st
          (st\<lparr>sys_held_doc_ids := insert doc (sys_held_doc_ids st)\<rparr>)"
    by (rule sys_acquire_doc_lock[OF assms])
qed

lemma primary_write_locked_intro:
  assumes "holds_doc_id_lock (sys_held_doc_ids st) (pwr_id req)"
    and "op_active (sys_permits st) > 0"
    and "pt = pts_operation (sys_terms st)"
    and "primary_append_only_fresh req (sys_primary st)"
  shows "system_step st (system_apply_primary_write req pt st)"
  using assms by (rule sys_primary_write_locked)





lemma system_step_preserves_guarantee:
  assumes g: "system_guarantee_holds st"
    and step: "system_step st st'"
  shows "system_guarantee_holds st'"
proof -
  from g have listeners0: "system_listeners_allowed_after_recovery st"
    and gcp0: "system_gcp_ok st"
    and terms0: "primary_terms_well_formed (sys_terms st)"
    by (simp_all add: system_guarantee_holds_def)
  have listeners: "system_listeners_allowed_after_recovery st'"
    using listeners0 step by (rule system_step_preserves_listeners_allowed)
  have gcp: "system_gcp_ok st'"
    using step g by (rule system_step_tracker_unchanged_or_gcp_ok)
  have terms: "primary_terms_well_formed (sys_terms st')"
    using step terms0
  proof (cases rule: system_step.cases)
    case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
    then show ?thesis
      using terms0 bump_terms_under_block_well_formed by auto
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then show ?thesis
      using terms0 system_apply_replica_permit_preserves_terms
      by (metis snd_conv)
  qed (simp_all add: system_set_cs_observer_def system_hand_over_primary_def
                     system_complete_relocation_handoff_def
                     system_apply_primary_write_preserves_terms)
  from listeners gcp terms show ?thesis
    by (simp add: system_guarantee_holds_def)
qed


lemma system_reachable_guarantee:
  "system_reachable st \<Longrightarrow> system_guarantee_holds st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_guarantee_initial)
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_guarantee by blast
qed

subsection \<open>Accepted and acked writes (M90, FIDELITY_GAPS A1)\<close>

text \<open>
  Every write accepted since the last crash is reflected by the primary's
  realtime get: it returns that write's result, or the result of a later
  accepted write to the same id. Acks only name accepted writes, and an
  operation whose primary part is done is bound to an accepted write.
\<close>

definition system_write_receipts_ok :: "system_state \<Rightarrow> bool" where
  "system_write_receipts_ok st \<longleftrightarrow>
     (\<forall>w \<in> sys_accepted_writes st.
        wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary st))
        \<and> (\<exists>w' \<in> sys_accepted_writes st.
             wr_id w' = wr_id w
             \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
             \<and> system_realtime_get st (wr_id w) = write_get_result w'))
     \<and> sys_acked_writes st \<subseteq> sys_accepted_writes st
     \<and> dom (sys_replications st) \<subseteq> sys_accepted_writes st"

lemma system_write_receipts_initial:
  "system_write_receipts_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_write_receipts_ok_def system_initial_def)

lemma system_apply_primary_write_preserves_write_receipts:
  assumes inv: "system_write_receipts_ok st"
    and fresh: "primary_append_only_fresh req (sys_primary st)"
  shows "system_write_receipts_ok (system_apply_primary_write req pt st)"
proof (cases "primary_write_ok (sys_primary st) req")
  case False
  then show ?thesis
    using inv
    by (simp add: system_write_receipts_ok_def system_realtime_get_def
                  system_apply_primary_write_reject
                  system_apply_primary_write_preserves_receipt_fields
                  system_apply_primary_write_preserves_replication)
next
  case True
  let ?st' = "system_apply_primary_write req pt st"
  let ?n = "lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
  let ?wn = "write_receipt_of req pt ?n (primary_assigned_version req (sys_primary st))"
  have prim: "sys_primary ?st' = snd (apply_primary_accept req pt (sys_primary st))"
    and acc: "sys_accepted_writes ?st' = insert ?wn (sys_accepted_writes st)"
    using True by (rule system_apply_primary_write_accept)+
  have max': "lcp_max_seq_no (pes_lcp (sys_primary ?st')) = ?n"
    using prim apply_primary_accept_max_seq_no by simp
  have get_self: "system_realtime_get ?st' (wr_id ?wn) = write_get_result ?wn"
    using prim apply_primary_accept_realtime_get_self[OF fresh, of pt]
    by (simp add: system_realtime_get_def write_get_result_def write_receipt_of_def
             split: primary_write_kind.splits)
  have get_other: "system_realtime_get ?st' d = system_realtime_get st d"
    if "d \<noteq> pwr_id req" for d
    using prim apply_primary_accept_realtime_get_other[OF that, of pt "sys_primary st"]
    by (simp add: system_realtime_get_def)
  have id_wn: "wr_id ?wn = pwr_id req" and seq_wn: "wr_seq_no ?wn = ?n"
    by (simp_all add: write_receipt_of_def)
  have old: "\<forall>w \<in> sys_accepted_writes st.
               wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary st))
               \<and> (\<exists>w' \<in> sys_accepted_writes st.
                    wr_id w' = wr_id w
                    \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
                    \<and> system_realtime_get st (wr_id w) = write_get_result w')"
    using inv by (simp add: system_write_receipts_ok_def)
  have accepted_ok:
    "\<forall>w \<in> sys_accepted_writes ?st'.
       wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary ?st'))
       \<and> (\<exists>w' \<in> sys_accepted_writes ?st'.
            wr_id w' = wr_id w
            \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
            \<and> system_realtime_get ?st' (wr_id w) = write_get_result w')"
  proof
    fix w
    assume "w \<in> sys_accepted_writes ?st'"
    then have "w = ?wn \<or> w \<in> sys_accepted_writes st" using acc by simp
    then show "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary ?st'))
               \<and> (\<exists>w' \<in> sys_accepted_writes ?st'.
                    wr_id w' = wr_id w
                    \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
                    \<and> system_realtime_get ?st' (wr_id w) = write_get_result w')"
    proof
      assume w: "w = ?wn"
      have "?wn \<in> sys_accepted_writes ?st'" using acc by simp
      with w get_self seq_wn max' show ?thesis by auto
    next
      assume w_in: "w \<in> sys_accepted_writes st"
      with old have le: "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
        and ex: "\<exists>w' \<in> sys_accepted_writes st.
                   wr_id w' = wr_id w
                   \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
                   \<and> system_realtime_get st (wr_id w) = write_get_result w'"
        by auto
      have le': "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary ?st'))"
        using le max' by simp
      show ?thesis
      proof (cases "wr_id w = pwr_id req")
        case True
        have "?wn \<in> sys_accepted_writes ?st'" using acc by simp
        moreover have "wr_seq_no w < wr_seq_no ?wn" using le seq_wn by simp
        moreover have "system_realtime_get ?st' (wr_id w) = write_get_result ?wn"
          using True id_wn get_self by simp
        ultimately show ?thesis using le' True id_wn by auto
      next
        case False
        from ex obtain w' where w': "w' \<in> sys_accepted_writes st"
          "wr_id w' = wr_id w" "w' = w \<or> wr_seq_no w < wr_seq_no w'"
          "system_realtime_get st (wr_id w) = write_get_result w'"
          by blast
        have "w' \<in> sys_accepted_writes ?st'" using acc w'(1) by simp
        moreover have "system_realtime_get ?st' (wr_id w) = write_get_result w'"
          using get_other[OF False] w'(4) by simp
        ultimately show ?thesis using le' w'(2,3) by auto
      qed
    qed
  qed
  have rest: "sys_acked_writes st \<subseteq> sys_accepted_writes st"
    "dom (sys_replications st) \<subseteq> sys_accepted_writes st"
    using inv by (simp_all add: system_write_receipts_ok_def)
  show ?thesis
    using accepted_ok rest acc
    by (auto simp: system_write_receipts_ok_def
                   system_apply_primary_write_preserves_receipt_fields
                   system_apply_primary_write_preserves_replication)
qed

lemma system_step_preserves_write_receipts:
  assumes inv: "system_write_receipts_ok st"
    and step: "system_step st st'"
  shows "system_write_receipts_ok st'"
  using step inv
proof (cases rule: system_step.cases)
  case (sys_primary_write_locked req pt)
  then show ?thesis
    using inv by (simp add: system_apply_primary_write_preserves_write_receipts)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using inv
    by (simp add: system_write_receipts_ok_def system_realtime_get_def
                  system_apply_replica_permit_preserves_receipts
                  system_apply_replica_permit_preserves_replication)
next
  case (sys_ack_write w)
  then obtain rop where "sys_replications st w = Some rop"
    using system_ack_ok_operation by blast
  then have "w \<in> dom (sys_replications st)" by (rule domI)
  with inv have "w \<in> sys_accepted_writes st"
    by (auto simp: system_write_receipts_ok_def)
  then show ?thesis
    using sys_ack_write inv
    by (auto simp: system_write_receipts_ok_def system_realtime_get_def)
next
  case (sys_replica_apply_success w rop aid rop')
  then have "w \<in> dom (sys_replications st)" by auto
  then show ?thesis
    using sys_replica_apply_success inv
    by (auto simp: system_write_receipts_ok_def system_realtime_get_def)
next
  case (sys_replication_record_failure w rop aid rop')
  then have "w \<in> dom (sys_replications st)" by auto
  then show ?thesis
    using sys_replication_record_failure inv
    by (auto simp: system_write_receipts_ok_def system_realtime_get_def)
next
  case (sys_replication_no_longer_primary w rop aid rop')
  then have "w \<in> dom (sys_replications st)" by auto
  then show ?thesis
    using sys_replication_no_longer_primary inv
    by (auto simp: system_write_receipts_ok_def system_realtime_get_def)
next
  case (sys_replication_complete_mark_stale w rop aid rop')
  then have "w \<in> dom (sys_replications st)" by auto
  then show ?thesis
    using sys_replication_complete_mark_stale inv
    by (auto simp: system_write_receipts_ok_def system_realtime_get_def)
next
  case (sys_replication_complete_fail_shard w rop aid rop')
  then have "w \<in> dom (sys_replications st)" by auto
  then show ?thesis
    using sys_replication_complete_fail_shard inv
    by (auto simp: system_write_receipts_ok_def system_realtime_get_def)
qed (simp_all add: system_write_receipts_ok_def system_realtime_get_def
                   system_set_cs_observer_def system_hand_over_primary_def
                   system_complete_relocation_handoff_def)

lemma system_reachable_write_receipts_ok:
  "system_reachable st \<Longrightarrow> system_write_receipts_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_write_receipts_initial)
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_write_receipts by blast
qed

subsection \<open>Refreshed writes and the EXTERNAL searcher (M91, FIDELITY_GAPS A1)\<close>

text \<open>
  An EXTERNAL refresh of the primary's listener searcher covers every write
  accepted before it. Each refreshed write stays EXTERNAL-visible with its own
  result until a later write to the same id is accepted. The searcher keeps
  only the latest Lucene doc per id, so the stale version that Java's EXTERNAL
  reader still shows between a superseding write and the next refresh is not
  represented; for a superseded write nothing is claimed.
\<close>

definition write_search_result :: "write_receipt \<Rightarrow> document_content option" where
  "write_search_result w =
     (case wr_kind w of
        Primary_index \<Rightarrow> Some (wr_content w)
      | Primary_delete \<Rightarrow> None)"

definition receipt_superseded :: "write_receipt set \<Rightarrow> write_receipt \<Rightarrow> bool" where
  "receipt_superseded ws w \<longleftrightarrow>
     (\<exists>w' \<in> ws. wr_id w' = wr_id w \<and> wr_seq_no w < wr_seq_no w')"

definition system_search_get :: "system_state \<Rightarrow> document_id \<Rightarrow> document_content option" where
  "system_search_get st d =
     engine_visible_in_scope (rls_searcher (sys_listeners st)) Searcher_external d"

definition search_receipts_ok ::
  "engine_searcher_with_history \<Rightarrow> write_receipt set \<Rightarrow> write_receipt set \<Rightarrow> bool"
  where
  "search_receipts_ok esh accepted refreshed \<longleftrightarrow>
     es_external_generation (esh_searcher esh)
       \<le> lucene_reader_generation (es_store (esh_searcher esh))
     \<and> (\<forall>w \<in> accepted.
          receipt_superseded accepted w
          \<or> (lucene_docs (es_store (esh_searcher esh)) (wr_id w) = write_search_result w
             \<and> (\<exists>g. esh_last_change_gen esh (wr_id w) = Some g
                    \<and> g \<le> lucene_reader_generation (es_store (esh_searcher esh)))))
     \<and> refreshed \<subseteq> accepted
     \<and> (\<forall>w \<in> refreshed.
          receipt_superseded accepted w
          \<or> engine_visible_in_scope esh Searcher_external (wr_id w) = write_search_result w)"

definition system_search_receipts_ok :: "system_state \<Rightarrow> bool" where
  "system_search_receipts_ok st \<longleftrightarrow>
     search_receipts_ok (rls_searcher (sys_listeners st))
       (sys_accepted_writes st) (sys_refreshed_writes st)"

lemma receipt_superseded_insert:
  "receipt_superseded ws w \<Longrightarrow> receipt_superseded (insert w' ws) w"
  by (auto simp: receipt_superseded_def)

lemma rls_searcher_public_shard_refresh:
  "rls_searcher (public_shard_refresh l) =
     (if rls_allowed l then engine_refresh_external_tracked (rls_searcher l)
      else rls_searcher l)"
  by (simp add: public_shard_refresh_def fire_covered_listeners_def)

lemma rls_searcher_force_refresh_for_wait_until:
  "rls_searcher (force_refresh_for_wait_until max_listeners l) =
     (if rls_allowed l \<and> \<not> length (rls_listeners l) < max_listeners
      then engine_refresh_external_tracked (rls_searcher l)
      else rls_searcher l)"
  by (simp add: force_refresh_for_wait_until_def refresh_with_source_def
                rls_searcher_public_shard_refresh)

lemma rls_searcher_post_write_refresh:
  "rls_searcher (post_write_refresh policy loc l) =
     (if rls_allowed l \<and> policy = Refresh_immediate
      then engine_refresh_external_tracked (rls_searcher l)
      else rls_searcher l)"
  by (simp add: post_write_refresh_def fire_covered_listeners_def
                add_refresh_listener_def
           split: refresh_policy.splits)

lemma rls_enable_refresh_listeners [simp]:
  "rls_searcher (enable_refresh_listeners l) = rls_searcher l"
  "rls_allowed (enable_refresh_listeners l)"
  by (simp_all add: enable_refresh_listeners_def)

lemma search_receipts_initial:
  "search_receipts_ok engine_searcher_with_history_initial {} {}"
  by (simp add: search_receipts_ok_def engine_searcher_with_history_initial_def
                engine_searcher_initial_def lucene_initial_def)

lemma search_receipts_refresh:
  assumes inv: "search_receipts_ok esh accepted refreshed"
  shows "search_receipts_ok (engine_refresh_external_tracked esh) accepted accepted"
proof -
  let ?es = "esh_searcher esh"
  let ?r = "lucene_reader_generation (es_store ?es)"
  let ?esh' = "engine_refresh_external_tracked esh"
  have docs: "lucene_docs (es_store (esh_searcher ?esh')) = lucene_docs (es_store ?es)"
    and gen: "lucene_reader_generation (es_store (esh_searcher ?esh')) = Suc ?r"
    and ext: "es_external_generation (esh_searcher ?esh') = Suc ?r"
    and hist: "esh_last_change_gen ?esh' = esh_last_change_gen esh"
    by (simp_all add: engine_refresh_external_tracked_def engine_refresh_external_def
                      lucene_refresh_def Let_def)
  have acc: "\<forall>w \<in> accepted.
               receipt_superseded accepted w
               \<or> (lucene_docs (es_store ?es) (wr_id w) = write_search_result w
                  \<and> (\<exists>g. esh_last_change_gen esh (wr_id w) = Some g \<and> g \<le> ?r))"
    using inv by (simp add: search_receipts_ok_def)
  have acc': "\<forall>w \<in> accepted.
                receipt_superseded accepted w
                \<or> (lucene_docs (es_store (esh_searcher ?esh')) (wr_id w) = write_search_result w
                   \<and> (\<exists>g. esh_last_change_gen ?esh' (wr_id w) = Some g
                          \<and> g \<le> lucene_reader_generation (es_store (esh_searcher ?esh'))))"
  proof
    fix w
    assume "w \<in> accepted"
    with acc have "receipt_superseded accepted w
                   \<or> (lucene_docs (es_store ?es) (wr_id w) = write_search_result w
                      \<and> (\<exists>g. esh_last_change_gen esh (wr_id w) = Some g \<and> g \<le> ?r))"
      by blast
    then show "receipt_superseded accepted w
               \<or> (lucene_docs (es_store (esh_searcher ?esh')) (wr_id w) = write_search_result w
                  \<and> (\<exists>g. esh_last_change_gen ?esh' (wr_id w) = Some g
                         \<and> g \<le> lucene_reader_generation (es_store (esh_searcher ?esh'))))"
      using docs gen hist le_SucI by auto
  qed
  have vis: "\<forall>w \<in> accepted.
               receipt_superseded accepted w
               \<or> engine_visible_in_scope ?esh' Searcher_external (wr_id w) = write_search_result w"
  proof
    fix w
    assume "w \<in> accepted"
    with acc have "receipt_superseded accepted w
                   \<or> (lucene_docs (es_store ?es) (wr_id w) = write_search_result w
                      \<and> (\<exists>g. esh_last_change_gen esh (wr_id w) = Some g \<and> g \<le> ?r))"
      by blast
    then show "receipt_superseded accepted w
               \<or> engine_visible_in_scope ?esh' Searcher_external (wr_id w) = write_search_result w"
    proof
      assume "receipt_superseded accepted w"
      then show ?thesis by blast
    next
      assume "lucene_docs (es_store ?es) (wr_id w) = write_search_result w
              \<and> (\<exists>g. esh_last_change_gen esh (wr_id w) = Some g \<and> g \<le> ?r)"
      then obtain g where d: "lucene_docs (es_store ?es) (wr_id w) = write_search_result w"
        and g: "esh_last_change_gen esh (wr_id w) = Some g" "g \<le> ?r"
        by blast
      have "engine_visible_in_scope ?esh' Searcher_external (wr_id w) = write_search_result w"
        using d g docs ext hist
        by (simp add: engine_visible_in_scope_def scope_generation_def
                      lucene_visible_at_reader_def)
      then show ?thesis by blast
    qed
  qed
  show ?thesis
    using acc' vis gen ext by (simp add: search_receipts_ok_def)
qed

lemma search_receipts_write:
  assumes inv: "search_receipts_ok esh accepted refreshed"
    and fresh: "\<forall>w \<in> accepted. wr_seq_no w < wr_seq_no wn"
    and docs_self: "lucene_docs (es_store (esh_searcher esh')) (wr_id wn) = write_search_result wn"
    and docs_other: "\<And>d. d \<noteq> wr_id wn \<Longrightarrow>
       lucene_docs (es_store (esh_searcher esh')) d = lucene_docs (es_store (esh_searcher esh)) d"
    and hist: "esh_last_change_gen esh' =
       (esh_last_change_gen esh)(wr_id wn \<mapsto> lucene_reader_generation (es_store (esh_searcher esh)))"
    and gen: "lucene_reader_generation (es_store (esh_searcher esh')) =
       lucene_reader_generation (es_store (esh_searcher esh))"
    and ext: "es_external_generation (esh_searcher esh') = es_external_generation (esh_searcher esh)"
  shows "search_receipts_ok esh' (insert wn accepted) refreshed"
proof -
  let ?r = "lucene_reader_generation (es_store (esh_searcher esh))"
  have acc: "\<forall>w \<in> accepted.
               receipt_superseded accepted w
               \<or> (lucene_docs (es_store (esh_searcher esh)) (wr_id w) = write_search_result w
                  \<and> (\<exists>g. esh_last_change_gen esh (wr_id w) = Some g \<and> g \<le> ?r))"
    and wf: "es_external_generation (esh_searcher esh) \<le> ?r"
    and sub: "refreshed \<subseteq> accepted"
    and refr: "\<forall>w \<in> refreshed.
                 receipt_superseded accepted w
                 \<or> engine_visible_in_scope esh Searcher_external (wr_id w) = write_search_result w"
    using inv by (simp_all add: search_receipts_ok_def)
  have sup_new: "receipt_superseded (insert wn accepted) w"
    if "w \<in> accepted" "wr_id w = wr_id wn" for w
    using that fresh by (auto simp: receipt_superseded_def)
  have vis_other: "engine_visible_in_scope esh' Searcher_external d =
                     engine_visible_in_scope esh Searcher_external d"
    if "d \<noteq> wr_id wn" for d
    using that docs_other[OF that] hist ext
    by (simp add: engine_visible_in_scope_def scope_generation_def
                  lucene_visible_at_reader_def
             split: option.splits)
  have acc': "\<forall>w \<in> insert wn accepted.
                receipt_superseded (insert wn accepted) w
                \<or> (lucene_docs (es_store (esh_searcher esh')) (wr_id w) = write_search_result w
                   \<and> (\<exists>g. esh_last_change_gen esh' (wr_id w) = Some g
                          \<and> g \<le> lucene_reader_generation (es_store (esh_searcher esh'))))"
  proof
    fix w
    assume "w \<in> insert wn accepted"
    then consider (new) "w = wn" | (old) "w \<in> accepted" by blast
    then show "receipt_superseded (insert wn accepted) w
               \<or> (lucene_docs (es_store (esh_searcher esh')) (wr_id w) = write_search_result w
                  \<and> (\<exists>g. esh_last_change_gen esh' (wr_id w) = Some g
                         \<and> g \<le> lucene_reader_generation (es_store (esh_searcher esh'))))"
    proof cases
      case new
      then show ?thesis using docs_self hist gen by simp
    next
      case old
      show ?thesis
      proof (cases "wr_id w = wr_id wn")
        case True
        then show ?thesis using sup_new[OF old] by blast
      next
        case False
        from old acc have
          "receipt_superseded accepted w
           \<or> (lucene_docs (es_store (esh_searcher esh)) (wr_id w) = write_search_result w
              \<and> (\<exists>g. esh_last_change_gen esh (wr_id w) = Some g \<and> g \<le> ?r))"
          by blast
        then show ?thesis
          using False docs_other[OF False] hist gen receipt_superseded_insert
          by auto
      qed
    qed
  qed
  have refr': "\<forall>w \<in> refreshed.
                 receipt_superseded (insert wn accepted) w
                 \<or> engine_visible_in_scope esh' Searcher_external (wr_id w) = write_search_result w"
  proof
    fix w
    assume w: "w \<in> refreshed"
    show "receipt_superseded (insert wn accepted) w
          \<or> engine_visible_in_scope esh' Searcher_external (wr_id w) = write_search_result w"
    proof (cases "wr_id w = wr_id wn")
      case True
      then show ?thesis using sup_new w sub by blast
    next
      case False
      from w refr have
        "receipt_superseded accepted w
         \<or> engine_visible_in_scope esh Searcher_external (wr_id w) = write_search_result w"
        by blast
      then show ?thesis
        using vis_other[OF False] receipt_superseded_insert by auto
    qed
  qed
  show ?thesis
    using acc' refr' wf sub gen ext by (auto simp: search_receipts_ok_def)
qed

lemma engine_index_tracked_fields:
  "lucene_docs (es_store (esh_searcher (engine_index_tracked d c esh))) =
     (lucene_docs (es_store (esh_searcher esh)))(d \<mapsto> c)"
  "lucene_reader_generation (es_store (esh_searcher (engine_index_tracked d c esh))) =
     lucene_reader_generation (es_store (esh_searcher esh))"
  "es_external_generation (esh_searcher (engine_index_tracked d c esh)) =
     es_external_generation (esh_searcher esh)"
  "esh_last_change_gen (engine_index_tracked d c esh) =
     (esh_last_change_gen esh)(d \<mapsto> lucene_reader_generation (es_store (esh_searcher esh)))"
  by (simp_all add: engine_index_tracked_def engine_index_def lucene_index_def Let_def)

lemma engine_delete_tracked_fields:
  "lucene_docs (es_store (esh_searcher (engine_delete_tracked d esh))) =
     (lucene_docs (es_store (esh_searcher esh)))(d := None)"
  "lucene_reader_generation (es_store (esh_searcher (engine_delete_tracked d esh))) =
     lucene_reader_generation (es_store (esh_searcher esh))"
  "es_external_generation (esh_searcher (engine_delete_tracked d esh)) =
     es_external_generation (esh_searcher esh)"
  "esh_last_change_gen (engine_delete_tracked d esh) =
     (esh_last_change_gen esh)(d \<mapsto> lucene_reader_generation (es_store (esh_searcher esh)))"
  by (simp_all add: engine_delete_tracked_def lucene_delete_def Let_def)

lemma system_search_receipts_initial:
  "system_search_receipts_ok (system_initial required initial_gcp term initial_cs)"
  using search_receipts_initial
  by (simp add: system_search_receipts_ok_def system_initial_def
                refresh_listeners_initial_def)

lemma system_search_receipts_same:
  assumes "system_search_receipts_ok st"
    and "rls_searcher (sys_listeners st') = rls_searcher (sys_listeners st)"
    and "sys_accepted_writes st' = sys_accepted_writes st"
    and "sys_refreshed_writes st' = sys_refreshed_writes st"
  shows "system_search_receipts_ok st'"
  using assms by (simp add: system_search_receipts_ok_def)

lemma system_search_receipts_refreshed:
  assumes "system_search_receipts_ok st"
    and "rls_searcher (sys_listeners st') =
           engine_refresh_external_tracked (rls_searcher (sys_listeners st))"
    and "sys_accepted_writes st' = sys_accepted_writes st"
    and "sys_refreshed_writes st' = sys_accepted_writes st"
  shows "system_search_receipts_ok st'"
  using assms
    search_receipts_refresh[of "rls_searcher (sys_listeners st)"
      "sys_accepted_writes st" "sys_refreshed_writes st"]
  by (simp add: system_search_receipts_ok_def)

lemma system_apply_primary_write_preserves_search_receipts:
  assumes inv: "system_search_receipts_ok st"
    and wr: "system_write_receipts_ok st"
  shows "system_search_receipts_ok (system_apply_primary_write req pt st)"
proof (cases "primary_write_ok (sys_primary st) req")
  case False
  then show ?thesis
    using inv
    by (simp add: system_search_receipts_ok_def system_apply_primary_write_reject
                  system_apply_primary_write_preserves_receipt_fields)
next
  case True
  let ?st' = "system_apply_primary_write req pt st"
  let ?n = "lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
  let ?wn = "write_receipt_of req pt ?n (primary_assigned_version req (sys_primary st))"
  let ?esh = "rls_searcher (sys_listeners st)"
  have acc: "sys_accepted_writes ?st' = insert ?wn (sys_accepted_writes st)"
    and srch: "rls_searcher (sys_listeners ?st') =
                 (case pwr_kind req of
                    Primary_index \<Rightarrow> engine_index_tracked (pwr_id req) (pwr_content req) ?esh
                  | Primary_delete \<Rightarrow> engine_delete_tracked (pwr_id req) ?esh)"
    using True by (rule system_apply_primary_write_accept)+
  have fresh: "\<forall>w \<in> sys_accepted_writes st. wr_seq_no w < wr_seq_no ?wn"
    using wr by (auto simp: system_write_receipts_ok_def write_receipt_of_def)
  have base: "search_receipts_ok ?esh (sys_accepted_writes st) (sys_refreshed_writes st)"
    using inv by (simp add: system_search_receipts_ok_def)
  have "search_receipts_ok (rls_searcher (sys_listeners ?st'))
          (insert ?wn (sys_accepted_writes st)) (sys_refreshed_writes st)"
  proof (cases "pwr_kind req")
    case Primary_index
    show ?thesis
      unfolding srch Primary_index primary_write_kind.case
      by (rule search_receipts_write[OF base fresh])
         (simp_all add: engine_index_tracked_fields write_search_result_def
                        write_receipt_of_def Primary_index)
  next
    case Primary_delete
    show ?thesis
      unfolding srch Primary_delete primary_write_kind.case
      by (rule search_receipts_write[OF base fresh])
         (simp_all add: engine_delete_tracked_fields write_search_result_def
                        write_receipt_of_def Primary_delete)
  qed
  then show ?thesis
    using acc
    by (simp add: system_search_receipts_ok_def
                  system_apply_primary_write_preserves_receipt_fields)
qed

lemma system_step_preserves_search_receipts:
  assumes inv: "system_search_receipts_ok st"
    and wr: "system_write_receipts_ok st"
    and step: "system_step st st'"
  shows "system_search_receipts_ok st'"
  using step inv
proof (cases rule: system_step.cases)
  case sys_public_shard_refresh
  show ?thesis
  proof (cases "rls_allowed (sys_listeners st)")
    case True
    show ?thesis
      by (rule system_search_receipts_refreshed[OF inv])
         (use sys_public_shard_refresh True in
            \<open>simp_all add: rls_searcher_public_shard_refresh\<close>)
  next
    case False
    show ?thesis
      by (rule system_search_receipts_same[OF inv])
         (use sys_public_shard_refresh False in
            \<open>auto simp: rls_searcher_public_shard_refresh\<close>)
  qed
next
  case sys_primary_post_recovery
  show ?thesis
    by (rule system_search_receipts_refreshed[OF inv])
       (use sys_primary_post_recovery in
          \<open>simp_all add: rls_searcher_public_shard_refresh\<close>)
next
  case (sys_force_refresh_wait_until max_listeners)
  show ?thesis
  proof (cases "rls_allowed (sys_listeners st)
                \<and> \<not> length (rls_listeners (sys_listeners st)) < max_listeners")
    case True
    show ?thesis
      by (rule system_search_receipts_refreshed[OF inv])
         (use sys_force_refresh_wait_until True in
            \<open>simp_all add: rls_searcher_force_refresh_for_wait_until\<close>)
  next
    case False
    show ?thesis
      by (rule system_search_receipts_same[OF inv])
         (use sys_force_refresh_wait_until False in
            \<open>auto simp: rls_searcher_force_refresh_for_wait_until\<close>)
  qed
next
  case (sys_after_write_finish_refresh awa loc policy)
  show ?thesis
  proof (cases "rls_allowed (sys_listeners st) \<and> policy = Refresh_immediate")
    case True
    show ?thesis
      by (rule system_search_receipts_refreshed[OF inv])
         (use sys_after_write_finish_refresh True in
            \<open>simp_all add: rls_searcher_post_write_refresh\<close>)
  next
    case False
    show ?thesis
      by (rule system_search_receipts_same[OF inv])
         (use sys_after_write_finish_refresh False in
            \<open>auto simp: rls_searcher_post_write_refresh\<close>)
  qed
next
  case (sys_primary_write_locked req pt)
  then show ?thesis
    using inv wr by (simp add: system_apply_primary_write_preserves_search_receipts)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using inv
    by (simp add: system_search_receipts_ok_def
                  system_apply_replica_permit_preserves_receipts
                  system_apply_replica_permit_preserves_listeners)
next
  case sys_crash
  then show ?thesis
    using inv by (simp add: system_search_receipts_ok_def search_receipts_ok_def)
next
  case (sys_start_promotion aid)
  then show ?thesis
    using inv
    by (simp add: system_search_receipts_ok_def search_receipts_ok_def
                  system_hand_over_primary_def)
qed (simp_all add: system_search_receipts_ok_def system_set_cs_observer_def
                   system_complete_relocation_handoff_def)

lemma system_reachable_search_receipts_ok:
  "system_reachable st \<Longrightarrow> system_search_receipts_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_search_receipts_initial)
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_search_receipts system_reachable_write_receipts_ok
    by blast
qed

text \<open>
  A refresh only runs on read-allowed listeners, and nothing disables them, so
  once some write has been refreshed the primary's search is allowed.
\<close>

definition system_refreshed_allowed :: "system_state \<Rightarrow> bool" where
  "system_refreshed_allowed st \<longleftrightarrow>
     (sys_refreshed_writes st \<noteq> {} \<longrightarrow> rls_allowed (sys_listeners st))"

lemma rls_allowed_post_write_refresh:
  "rls_allowed (post_write_refresh policy loc l) = rls_allowed l"
  by (simp add: post_write_refresh_def fire_covered_listeners_def
                add_refresh_listener_def
           split: refresh_policy.splits)

lemma system_step_preserves_refreshed_allowed:
  assumes inv: "system_refreshed_allowed st"
    and step: "system_step st st'"
  shows "system_refreshed_allowed st'"
  using step inv
proof (cases rule: system_step.cases)
  case (sys_primary_write_locked req pt)
  then show ?thesis
    using inv
    by (simp add: system_refreshed_allowed_def system_apply_primary_write_preserves_allowed
                  system_apply_primary_write_preserves_receipt_fields)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using inv
    by (simp add: system_refreshed_allowed_def
                  system_apply_replica_permit_preserves_receipts
                  system_apply_replica_permit_preserves_listeners)
qed (auto simp: system_refreshed_allowed_def system_set_cs_observer_def
                public_shard_refresh_preserves_allowed force_refresh_preserves_allowed
                rls_allowed_post_write_refresh system_hand_over_primary_def
                system_complete_relocation_handoff_def)

lemma system_reachable_refreshed_allowed:
  "system_reachable st \<Longrightarrow> system_refreshed_allowed st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def
    by (auto simp: system_refreshed_allowed_def system_initial_def)
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_refreshed_allowed by blast
qed

subsection \<open>Accepted-write history and OCC (M92, FIDELITY_GAPS A2)\<close>

text \<open>
  The primary writes with its operation primary term, which never decreases.
  Since the last crash, accepted seqnos are unique, a higher seqno never
  carries a lower term, and each id resolves (version map, else Lucene doc
  values) to its last accepted write, or, if no write to it was accepted, to
  the version the crash restored.
\<close>

definition receipt_version :: "write_receipt \<Rightarrow> live_version_value" where
  "receipt_version w =
     (case wr_kind w of
        Primary_index \<Rightarrow> Index_version (wr_seq_no w) (wr_term w) (wr_version w)
      | Primary_delete \<Rightarrow> Delete_version (wr_seq_no w) (wr_term w) (wr_version w))"

definition last_accepted_write :: "write_receipt set \<Rightarrow> write_receipt \<Rightarrow> bool" where
  "last_accepted_write ws w \<longleftrightarrow>
     w \<in> ws \<and> (\<forall>w' \<in> ws. wr_id w' = wr_id w \<longrightarrow> wr_seq_no w' \<le> wr_seq_no w)"

definition system_current_version ::
  "system_state \<Rightarrow> document_id \<Rightarrow> live_version_value option"
  where
  "system_current_version st = primary_current_version (sys_primary st)"

definition system_occ_history_ok :: "system_state \<Rightarrow> bool" where
  "system_occ_history_ok st \<longleftrightarrow>
     (\<forall>w \<in> sys_accepted_writes st. \<forall>w' \<in> sys_accepted_writes st.
        wr_seq_no w = wr_seq_no w' \<longrightarrow> w = w')
     \<and> (\<forall>w \<in> sys_accepted_writes st. wr_term w \<le> pts_operation (sys_terms st))
     \<and> (\<forall>w \<in> sys_accepted_writes st. \<forall>w' \<in> sys_accepted_writes st.
          wr_seq_no w < wr_seq_no w' \<longrightarrow> wr_term w \<le> wr_term w')
     \<and> (\<forall>w. last_accepted_write (sys_accepted_writes st) w \<longrightarrow>
          system_current_version st (wr_id w) = Some (receipt_version w))
     \<and> (\<forall>d. (\<forall>w \<in> sys_accepted_writes st. wr_id w \<noteq> d) \<longrightarrow>
          system_current_version st d = sys_restored_versions st d)"

lemma bump_terms_under_block_operation_monotone:
  assumes "bump_terms_under_block new_term terms permits = Some (terms', permits')"
  shows "pts_operation terms \<le> pts_operation terms'"
  using assms
  by (auto simp: bump_terms_under_block_def begin_primary_term_bump_def
                 apply_operation_primary_term_def
           split: option.splits if_splits)

lemma system_step_operation_term_monotone:
  assumes "system_step st st'"
  shows "pts_operation (sys_terms st) \<le> pts_operation (sys_terms st')"
  using assms
proof (cases rule: system_step.cases)
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  then show ?thesis by (auto dest: bump_terms_under_block_operation_monotone)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis by (simp add: system_apply_replica_permit_preserves_terms)
qed (simp_all add: system_set_cs_observer_def system_apply_primary_write_preserves_terms
                   system_hand_over_primary_def system_complete_relocation_handoff_def)

lemma system_occ_history_initial:
  "system_occ_history_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_occ_history_ok_def system_initial_def system_current_version_def
                primary_current_version_def primary_engine_initial_def
                resolve_doc_version_def lucene_version_of_def lvm_get_def
                lvm_get_for_write_def lvm_initial_def version_lookup_empty_def
                lucene_initial_def last_accepted_write_def)

lemma system_apply_primary_write_preserves_occ_history:
  assumes inv: "system_occ_history_ok st"
    and wr: "system_write_receipts_ok st"
    and pt_op: "pt = pts_operation (sys_terms st)"
    and fresh: "primary_append_only_fresh req (sys_primary st)"
  shows "system_occ_history_ok (system_apply_primary_write req pt st)"
proof (cases "primary_write_ok (sys_primary st) req")
  case False
  then show ?thesis
    using inv
    by (simp add: system_occ_history_ok_def system_current_version_def
                  system_apply_primary_write_reject
                  system_apply_primary_write_preserves_terms
                  system_apply_primary_write_preserves_receipt_fields)
next
  case True
  let ?st' = "system_apply_primary_write req pt st"
  let ?pes = "sys_primary st"
  let ?n = "lcp_max_seq_no (pes_lcp ?pes) + 1"
  let ?wn = "write_receipt_of req pt ?n (primary_assigned_version req ?pes)"
  let ?A = "sys_accepted_writes st"
  have prim: "sys_primary ?st' = snd (apply_primary_accept req pt ?pes)"
    and acc: "sys_accepted_writes ?st' = insert ?wn ?A"
    using True by (rule system_apply_primary_write_accept)+
  have terms': "sys_terms ?st' = sys_terms st"
    by (rule system_apply_primary_write_preserves_terms)
  have restored': "sys_restored_versions ?st' = sys_restored_versions st"
    by (simp add: system_apply_primary_write_preserves_receipt_fields)
  have id_wn: "wr_id ?wn = pwr_id req" and seq_wn: "wr_seq_no ?wn = ?n"
    and term_wn: "wr_term ?wn = pt"
    by (simp_all add: write_receipt_of_def)
  have below: "\<forall>w \<in> ?A. wr_seq_no w < ?n"
    using wr by (auto simp: system_write_receipts_ok_def)
  have old1: "\<forall>w \<in> ?A. \<forall>w' \<in> ?A. wr_seq_no w = wr_seq_no w' \<longrightarrow> w = w'"
    and old2: "\<forall>w \<in> ?A. wr_term w \<le> pts_operation (sys_terms st)"
    and old3: "\<forall>w \<in> ?A. \<forall>w' \<in> ?A. wr_seq_no w < wr_seq_no w' \<longrightarrow> wr_term w \<le> wr_term w'"
    and old4: "\<forall>w. last_accepted_write ?A w \<longrightarrow>
                 system_current_version st (wr_id w) = Some (receipt_version w)"
    and old5: "\<forall>d. (\<forall>w \<in> ?A. wr_id w \<noteq> d) \<longrightarrow>
                 system_current_version st d = sys_restored_versions st d"
    using inv by (simp_all add: system_occ_history_ok_def)
  have fresh': "fst (primary_auto_id_step req (pes_auto_id ?pes)) = Some Lucene_add_document
                  \<longrightarrow> lvm_get (pes_version_map ?pes) (pwr_id req) = None"
    using fresh by (simp add: primary_append_only_fresh_def)
  have cur_self: "system_current_version ?st' (pwr_id req) = Some (receipt_version ?wn)"
    using primary_accept_current_version[OF fresh', of pt] prim
    by (simp add: system_current_version_def receipt_version_def write_receipt_of_def
             split: primary_write_kind.splits)
  have cur_other: "system_current_version ?st' d = system_current_version st d"
    if "d \<noteq> pwr_id req" for d
    using primary_accept_current_version_other[OF that, of pt ?pes] prim
    by (simp add: system_current_version_def)
  have term_wn': "wr_term ?wn = pts_operation (sys_terms st)"
    using term_wn pt_op by simp
  have p1: "\<forall>w \<in> insert ?wn ?A. \<forall>w' \<in> insert ?wn ?A.
              wr_seq_no w = wr_seq_no w' \<longrightarrow> w = w'"
  proof (intro ballI impI)
    fix w w'
    assume w: "w \<in> insert ?wn ?A" and w': "w' \<in> insert ?wn ?A"
      and eq: "wr_seq_no w = wr_seq_no w'"
    show "w = w'"
    proof (cases "w = ?wn")
      case True
      note wn = True
      show ?thesis
      proof (cases "w' = ?wn")
        case True
        with wn show ?thesis by simp
      next
        case False
        with w' have "w' \<in> ?A" by simp
        with below have "wr_seq_no w' < ?n" by blast
        with wn eq seq_wn show ?thesis by simp
      qed
    next
      case False
      with w have wA: "w \<in> ?A" by simp
      show ?thesis
      proof (cases "w' = ?wn")
        case True
        from wA below have "wr_seq_no w < ?n" by blast
        with True eq seq_wn show ?thesis by simp
      next
        case False
        with w' have "w' \<in> ?A" by simp
        with wA eq old1 show ?thesis by blast
      qed
    qed
  qed
  have p2: "\<forall>w \<in> insert ?wn ?A. wr_term w \<le> pts_operation (sys_terms ?st')"
  proof
    fix w
    assume "w \<in> insert ?wn ?A"
    then consider "w = ?wn" | "w \<in> ?A" by blast
    then show "wr_term w \<le> pts_operation (sys_terms ?st')"
    proof cases
      case 1
      then show ?thesis using term_wn' terms' by simp
    next
      case 2
      then show ?thesis using old2 terms' by simp
    qed
  qed
  have p3: "\<forall>w \<in> insert ?wn ?A. \<forall>w' \<in> insert ?wn ?A.
              wr_seq_no w < wr_seq_no w' \<longrightarrow> wr_term w \<le> wr_term w'"
  proof (intro ballI impI)
    fix w w'
    assume w: "w \<in> insert ?wn ?A" and w': "w' \<in> insert ?wn ?A"
      and lt: "wr_seq_no w < wr_seq_no w'"
    show "wr_term w \<le> wr_term w'"
    proof (cases "w' = ?wn")
      case True
      note wn' = True
      show ?thesis
      proof (cases "w = ?wn")
        case True
        with wn' show ?thesis by simp
      next
        case False
        with w have "w \<in> ?A" by simp
        with old2 have "wr_term w \<le> pts_operation (sys_terms st)" by blast
        with wn' term_wn' show ?thesis by simp
      qed
    next
      case False
      with w' have w'A: "w' \<in> ?A" by simp
      show ?thesis
      proof (cases "w = ?wn")
        case True
        from w'A below have "wr_seq_no w' < ?n" by blast
        with True lt seq_wn show ?thesis by simp
      next
        case False
        with w have "w \<in> ?A" by simp
        with w'A lt old3 show ?thesis by blast
      qed
    qed
  qed
  have p4: "\<forall>w. last_accepted_write (insert ?wn ?A) w \<longrightarrow>
              system_current_version ?st' (wr_id w) = Some (receipt_version w)"
  proof (intro allI impI)
    fix w
    assume last: "last_accepted_write (insert ?wn ?A) w"
    show "system_current_version ?st' (wr_id w) = Some (receipt_version w)"
    proof (cases "w = ?wn")
      case True
      then show ?thesis using cur_self id_wn by simp
    next
      case False
      with last have wA: "w \<in> ?A"
        and le: "\<forall>w' \<in> insert ?wn ?A. wr_id w' = wr_id w \<longrightarrow> wr_seq_no w' \<le> wr_seq_no w"
        by (auto simp: last_accepted_write_def)
      have other: "wr_id w \<noteq> pwr_id req"
      proof
        assume same: "wr_id w = pwr_id req"
        have "wr_id ?wn = wr_id w \<longrightarrow> wr_seq_no ?wn \<le> wr_seq_no w"
          using le by blast
        with same id_wn seq_wn have "?n \<le> wr_seq_no w" by simp
        moreover have "wr_seq_no w < ?n" using wA below by blast
        ultimately show False by simp
      qed
      have "last_accepted_write ?A w"
        using wA le by (auto simp: last_accepted_write_def)
      with old4 have "system_current_version st (wr_id w) = Some (receipt_version w)"
        by blast
      with cur_other[OF other] show ?thesis by simp
    qed
  qed
  have p5: "\<forall>d. (\<forall>w \<in> insert ?wn ?A. wr_id w \<noteq> d) \<longrightarrow>
              system_current_version ?st' d = sys_restored_versions ?st' d"
  proof (intro allI impI)
    fix d
    assume none: "\<forall>w \<in> insert ?wn ?A. wr_id w \<noteq> d"
    then have "d \<noteq> pwr_id req" and "\<forall>w \<in> ?A. wr_id w \<noteq> d"
      using id_wn by auto
    then show "system_current_version ?st' d = sys_restored_versions ?st' d"
      using cur_other old5 restored' by auto
  qed
  show ?thesis
    unfolding system_occ_history_ok_def acc
    using p1 p2 p3 p4 p5 by blast
qed

lemma system_step_preserves_occ_history:
  assumes inv: "system_occ_history_ok st"
    and wr: "system_write_receipts_ok st"
    and step: "system_step st st'"
  shows "system_occ_history_ok st'"
  using step inv
proof (cases rule: system_step.cases)
  case (sys_primary_write_locked req pt)
  then have st': "st' = system_apply_primary_write req pt st"
    and pt: "pt = pts_operation (sys_terms st)"
    and fresh: "primary_append_only_fresh req (sys_primary st)"
    by simp_all
  show ?thesis
    unfolding st' by (rule system_apply_primary_write_preserves_occ_history[OF inv wr pt fresh])
next
  case sys_crash
  then show ?thesis
    by (simp add: system_occ_history_ok_def system_current_version_def
                  primary_current_version_def last_accepted_write_def)
next
  case (sys_start_promotion aid)
  then show ?thesis
    by (simp add: system_occ_history_ok_def system_current_version_def
                  system_hand_over_primary_def last_accepted_write_def)
next
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  then have "pts_operation (sys_terms st) \<le> pts_operation terms'"
    by (auto dest: bump_terms_under_block_operation_monotone)
  with sys_promotion_activate show ?thesis
    using inv
    by (auto simp: system_occ_history_ok_def system_current_version_def
                   primary_current_version_def)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using inv
    by (simp add: system_occ_history_ok_def system_current_version_def
                  system_apply_replica_permit_preserves_receipts
                  system_apply_replica_permit_preserves_terms)
qed (simp_all add: system_occ_history_ok_def system_current_version_def
                   primary_current_version_def system_set_cs_observer_def
                   system_complete_relocation_handoff_def)

lemma system_reachable_occ_history_ok:
  "system_reachable st \<Longrightarrow> system_occ_history_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_occ_history_initial)
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_occ_history system_reachable_write_receipts_ok
    by blast
qed

text \<open>
  Only the locked primary write adds an accepted write, and it is that request's
  receipt with the operation primary term and the next seqno.
\<close>

lemma system_step_new_accepted_write:
  assumes step: "system_step st st'"
    and new: "w \<in> sys_accepted_writes st'" "w \<notin> sys_accepted_writes st"
  shows "\<exists>req. primary_write_ok (sys_primary st) req
           \<and> primary_append_only_fresh req (sys_primary st)
           \<and> w = write_receipt_of req (pts_operation (sys_terms st))
                 (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
                 (primary_assigned_version req (sys_primary st))"
  using step new
proof (cases rule: system_step.cases)
  case (sys_primary_write_locked req pt)
  then have st': "st' = system_apply_primary_write req pt st"
    and pt: "pt = pts_operation (sys_terms st)"
    and fresh: "primary_append_only_fresh req (sys_primary st)"
    by simp_all
  show ?thesis
  proof (cases "primary_write_ok (sys_primary st) req")
    case True
    then have "sys_accepted_writes st' =
                 insert (write_receipt_of req pt (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
                           (primary_assigned_version req (sys_primary st)))
                   (sys_accepted_writes st)"
      unfolding st' by (rule system_apply_primary_write_accept(2))
    with new pt have "w = write_receipt_of req (pts_operation (sys_terms st))
                            (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
                            (primary_assigned_version req (sys_primary st))"
      by auto
    with True fresh show ?thesis by blast
  next
    case False
    then have "sys_accepted_writes st' = sys_accepted_writes st"
      unfolding st' by (rule system_apply_primary_write_reject(2))
    with new show ?thesis by simp
  qed
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  with new show ?thesis
    by (simp add: system_apply_replica_permit_preserves_receipts)
qed (use new in \<open>simp_all add: system_set_cs_observer_def system_hand_over_primary_def
                                system_complete_relocation_handoff_def\<close>)

subsection \<open>The primary engine has processed every accepted write (M95)\<close>

text \<open>
  A write marks its own seqno processed, and filling gaps at promotion only
  moves the processed checkpoint up, so the primary engine has processed every
  write accepted since the last crash or primary change. When the source of a
  relocation becomes a replica of the target, its engine therefore holds every
  write that an operation recorded it as having replicated.
\<close>

definition system_primary_processed_ok :: "system_state \<Rightarrow> bool" where
  "system_primary_processed_ok st \<longleftrightarrow>
     (\<forall>w \<in> sys_accepted_writes st.
        lcp_has_processed (pes_lcp (sys_primary st)) (wr_seq_no w))"

lemma apply_primary_accept_lcp:
  "pes_lcp (snd (apply_primary_accept req pt pes)) =
     lcp_mark_processed (lcp_max_seq_no (pes_lcp pes) + 1)
       ((pes_lcp pes)\<lparr>lcp_max_seq_no := lcp_max_seq_no (pes_lcp pes) + 1\<rparr>)"
  by (simp add: apply_primary_accept_def lcp_generate_seq_no_def Let_def split: prod.splits)

lemma apply_primary_accept_processed:
  shows "lcp_has_processed (pes_lcp (snd (apply_primary_accept req pt pes)))
           (lcp_max_seq_no (pes_lcp pes) + 1)"
    and "lcp_has_processed (pes_lcp pes) s \<Longrightarrow>
           lcp_has_processed (pes_lcp (snd (apply_primary_accept req pt pes))) s"
  by (simp_all add: apply_primary_accept_lcp lcp_mark_processed_records_or_below
                    lcp_mark_processed_keeps_processed)

lemma fill_seq_no_gaps_keeps_processed:
  assumes "lcp_has_processed lcp s"
  shows "lcp_has_processed (fill_seq_no_gaps_lcp lcp) s"
  using assms
  by (auto simp: fill_seq_no_gaps_lcp_def lcp_apply_gap_noops_def
                 lcp_set_processed_checkpoint_def lcp_mark_persisted_def lcp_has_processed_def
                 Let_def)

lemma system_step_preserves_primary_processed:
  assumes inv: "system_primary_processed_ok st"
    and step: "system_step st st'"
  shows "system_primary_processed_ok st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_primary_write_locked req pt)
  then have st': "st' = system_apply_primary_write req pt st" by simp
  show ?thesis
  proof (cases "primary_write_ok (sys_primary st) req")
    case True
    have prim: "sys_primary st' = snd (apply_primary_accept req pt (sys_primary st))"
      and acc: "sys_accepted_writes st' =
                  insert (write_receipt_of req pt (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
                            (primary_assigned_version req (sys_primary st)))
                    (sys_accepted_writes st)"
      using True unfolding st' by (rule system_apply_primary_write_accept)+
    show ?thesis
      using inv
      by (auto simp: system_primary_processed_ok_def prim acc write_receipt_of_def
                     apply_primary_accept_processed)
  next
    case False
    then show ?thesis
      using inv unfolding st'
      by (simp add: system_primary_processed_ok_def system_apply_primary_write_reject)
  qed
next
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  then show ?thesis
    using inv by (simp add: system_primary_processed_ok_def fill_seq_no_gaps_keeps_processed)
next
  case (sys_after_write_sync awa)
  then show ?thesis
    using inv
    by (simp add: system_primary_processed_ok_def lcp_mark_persisted_def lcp_has_processed_def)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using inv
    by (simp add: system_primary_processed_ok_def system_apply_replica_permit_preserves_receipts)
qed (use inv in \<open>simp_all add: system_primary_processed_ok_def system_set_cs_observer_def
                               system_hand_over_primary_def
                               system_complete_relocation_handoff_def\<close>)

lemma system_reachable_primary_processed_ok:
  "system_reachable st \<Longrightarrow> system_primary_processed_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def
    by (auto simp: system_primary_processed_ok_def system_initial_def)
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_primary_processed by blast
qed

subsection \<open>Replication operations and in-sync copies (M93, FIDELITY_GAPS A3)\<close>

text \<open>
  Each write's replication operation keeps the group the primary sampled when
  the write's primary op completed (\<open>system_step_creates_replication\<close>,
  \<open>system_step_keeps_replication_group\<close>). A copy recorded as replicated has
  processed the write's seqno on its own engine; a copy recorded as removed was
  failed or marked stale at the master, is retired and is never in-sync again.
  An ack names a write whose operation finished without failure.
\<close>

definition copy_has_processed :: "system_state \<Rightarrow> allocation_id \<Rightarrow> write_receipt \<Rightarrow> bool" where
  "copy_has_processed st aid w \<longleftrightarrow>
     lcp_has_processed (res_lcp (sys_replicas st aid)) (wr_seq_no w)"

definition replication_copies_ok ::
  "system_state \<Rightarrow> write_receipt \<Rightarrow> replication_operation \<Rightarrow> bool"
  where
  "replication_copies_ok st w rop \<longleftrightarrow>
     replication_operation_well_formed rop
     \<and> rop_primary_applied rop
     \<and> (\<forall>aid. rop_copies rop aid = Some Copy_replicated \<longrightarrow> copy_has_processed st aid w)
     \<and> (\<forall>aid. rop_copies rop aid = Some Copy_removed \<longrightarrow>
            aid \<in> sys_retired_allocations st)"

definition system_replication_ok :: "system_state \<Rightarrow> bool" where
  "system_replication_ok st \<longleftrightarrow>
     (\<forall>w rop. sys_replications st w = Some rop \<longrightarrow> replication_copies_ok st w rop)
     \<and> (\<forall>w \<in> sys_acked_writes st.
          \<exists>rop. sys_replications st w = Some rop \<and> replication_may_ack rop)
     \<and> sys_retired_allocations st \<inter> rt_in_sync (sys_tracker st) = {}"

lemma replication_copies_ok_mono:
  assumes "replication_copies_ok st w rop"
    and "\<And>aid. copy_has_processed st aid w \<Longrightarrow> copy_has_processed st' aid w"
    and "sys_retired_allocations st \<subseteq> sys_retired_allocations st'"
  shows "replication_copies_ok st' w rop"
  using assms by (auto simp: replication_copies_ok_def)

lemma system_replication_ok_cong:
  assumes "sys_replications a = sys_replications b"
    and "sys_acked_writes a = sys_acked_writes b"
    and "\<And>aid. res_lcp (sys_replicas a aid) = res_lcp (sys_replicas b aid)"
    and "sys_retired_allocations a = sys_retired_allocations b"
    and "rt_in_sync (sys_tracker a) = rt_in_sync (sys_tracker b)"
  shows "system_replication_ok a = system_replication_ok b"
proof -
  have "replication_copies_ok a w rop = replication_copies_ok b w rop" for w rop
    using assms(3,4) by (simp add: replication_copies_ok_def copy_has_processed_def)
  then show ?thesis
    using assms(1,2,4,5) by (simp add: system_replication_ok_def)
qed

lemma system_replication_initial:
  "system_replication_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_replication_ok_def system_initial_def)

lemma replication_copies_ok_copy_step:
  assumes ok: "replication_copies_ok st w rop"
    and step: "record_replica_response aid response rop = Some rop'
               \<or> complete_fail_shard aid rop = Some rop'
               \<or> complete_mark_stale aid rop = Some rop'
               \<or> fail_no_longer_primary aid rop = Some rop'"
    and replicated: "rop_copies rop' aid = Some Copy_replicated \<Longrightarrow>
                       copy_has_processed st' aid w"
    and removed: "rop_copies rop' aid = Some Copy_removed \<Longrightarrow>
                    aid \<in> sys_retired_allocations st'"
    and mono: "\<And>a. copy_has_processed st a w \<Longrightarrow> copy_has_processed st' a w"
    and retired_mono: "sys_retired_allocations st \<subseteq> sys_retired_allocations st'"
  shows "replication_copies_ok st' w rop'"
proof -
  from ok have wf: "replication_operation_well_formed rop"
    and pa: "rop_primary_applied rop"
    and rep: "\<And>a. rop_copies rop a = Some Copy_replicated \<Longrightarrow> copy_has_processed st a w"
    and rem: "\<And>a. rop_copies rop a = Some Copy_removed \<Longrightarrow>
                 a \<in> sys_retired_allocations st"
    by (auto simp: replication_copies_ok_def)
  have wf': "replication_operation_well_formed rop'"
    using wf step by (rule copy_steps_preserve_well_formed)
  have pa': "rop_primary_applied rop'"
    using copy_steps_keep_group(1)[OF step] pa by simp
  have others: "rop_copies rop' a = rop_copies rop a" if "a \<noteq> aid" for a
    using copy_steps_keep_group(4)[OF step] that by blast
  have rep': "copy_has_processed st' a w"
    if a: "rop_copies rop' a = Some Copy_replicated" for a
  proof (cases "a = aid")
    case True
    with a replicated show ?thesis by simp
  next
    case False
    with a others have "rop_copies rop a = Some Copy_replicated" by simp
    then show ?thesis using rep mono by blast
  qed
  have rem': "a \<in> sys_retired_allocations st'"
    if a: "rop_copies rop' a = Some Copy_removed" for a
  proof (cases "a = aid")
    case True
    with a removed show ?thesis by simp
  next
    case False
    with a others have "rop_copies rop a = Some Copy_removed" by simp
    then show ?thesis using rem retired_mono by blast
  qed
  from wf' pa' rep' rem' show ?thesis
    by (simp add: replication_copies_ok_def)
qed

lemma system_replication_ok_update_op:
  assumes inv: "system_replication_ok st"
    and rop: "sys_replications st w = Some rop"
    and step: "record_replica_response aid response rop = Some rop'
               \<or> complete_fail_shard aid rop = Some rop'
               \<or> complete_mark_stale aid rop = Some rop'
               \<or> fail_no_longer_primary aid rop = Some rop'"
    and ops': "sys_replications st' = (sys_replications st)(w \<mapsto> rop')"
    and acked': "sys_acked_writes st' = sys_acked_writes st"
    and mono: "\<And>a w0. copy_has_processed st a w0 \<Longrightarrow> copy_has_processed st' a w0"
    and retired_mono: "sys_retired_allocations st \<subseteq> sys_retired_allocations st'"
    and replicated: "rop_copies rop' aid = Some Copy_replicated \<Longrightarrow>
                       copy_has_processed st' aid w"
    and removed: "rop_copies rop' aid = Some Copy_removed \<Longrightarrow>
                    aid \<in> sys_retired_allocations st'"
    and in_sync': "sys_retired_allocations st' \<inter> rt_in_sync (sys_tracker st') = {}"
  shows "system_replication_ok st'"
proof -
  from inv have ops: "\<And>w0 r. sys_replications st w0 = Some r \<Longrightarrow>
                              replication_copies_ok st w0 r"
    and acked: "\<And>w0. w0 \<in> sys_acked_writes st \<Longrightarrow>
                  \<exists>r. sys_replications st w0 = Some r \<and> replication_may_ack r"
    by (auto simp: system_replication_ok_def)
  have ok': "replication_copies_ok st' w0 r" if r: "sys_replications st' w0 = Some r" for w0 r
  proof (cases "w0 = w")
    case True
    with r ops' have "r = rop'" by simp
    moreover have "replication_copies_ok st' w rop'"
      using ops[OF rop] step replicated removed mono retired_mono
      by (rule replication_copies_ok_copy_step)
    ultimately show ?thesis using True by simp
  next
    case False
    with r ops' have "sys_replications st w0 = Some r" by simp
    then have "replication_copies_ok st w0 r" by (rule ops)
    then show ?thesis using mono retired_mono by (rule replication_copies_ok_mono)
  qed
  have not_acked: "w \<notin> sys_acked_writes st"
  proof
    assume "w \<in> sys_acked_writes st"
    then obtain r where "sys_replications st w = Some r" "replication_may_ack r"
      using acked by blast
    with rop have "replication_may_ack rop" by simp
    then show False
      using step may_ack_blocks_copy_steps[of rop] by simp
  qed
  have acked_ok: "\<exists>r. sys_replications st' w0 = Some r \<and> replication_may_ack r"
    if "w0 \<in> sys_acked_writes st'" for w0
  proof -
    from that acked' have w0: "w0 \<in> sys_acked_writes st" by simp
    with not_acked have "w0 \<noteq> w" by blast
    with acked[OF w0] ops' show ?thesis by simp
  qed
  from ok' acked_ok in_sync' show ?thesis
    by (auto simp: system_replication_ok_def)
qed

lemma system_replication_ok_tracker_update:
  assumes inv: "system_replication_ok st"
    and sub: "rt_in_sync tracker' \<subseteq> rt_in_sync (sys_tracker st) \<union> A"
    and fresh: "A \<inter> sys_retired_allocations st = {}"
  shows "system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
proof -
  from inv have "sys_retired_allocations st \<inter> rt_in_sync (sys_tracker st) = {}"
    by (simp add: system_replication_ok_def)
  with sub fresh have "sys_retired_allocations st \<inter> rt_in_sync tracker' = {}"
    by blast
  with inv show ?thesis
    by (simp add: system_replication_ok_def replication_copies_ok_def
                  copy_has_processed_def)
qed

lemma system_step_preserves_replication_ok:
  assumes inv: "system_replication_ok st"
    and wr: "system_write_receipts_ok st"
    and pp: "system_primary_processed_ok st"
    and step: "system_step st st'"
  shows "system_replication_ok st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_mark_primary_applied w)
  let ?rop = "mark_primary_applied (system_replication_targets st)
                (system_unavailable_in_sync st) replication_operation_initial"
  have st': "st' = st\<lparr>sys_replications := (sys_replications st)(w \<mapsto> ?rop)\<rparr>"
    and none: "sys_replications st w = None"
    using sys_mark_primary_applied by simp_all
  from inv have ops: "\<And>w0 r. sys_replications st w0 = Some r \<Longrightarrow>
                              replication_copies_ok st w0 r"
    and acked: "\<And>w0. w0 \<in> sys_acked_writes st \<Longrightarrow>
                  \<exists>r. sys_replications st w0 = Some r \<and> replication_may_ack r"
    and retired: "sys_retired_allocations st \<inter> rt_in_sync (sys_tracker st) = {}"
    by (auto simp: system_replication_ok_def)
  have new_ok: "replication_copies_ok st' w ?rop"
    using st' mark_primary_applied_well_formed
    by (simp add: replication_copies_ok_def mark_primary_applied_fields)
  have ok': "replication_copies_ok st' w0 r" if r: "sys_replications st' w0 = Some r" for w0 r
  proof (cases "w0 = w")
    case True
    with r st' new_ok show ?thesis by simp
  next
    case False
    with r st' have "sys_replications st w0 = Some r" by simp
    then have "replication_copies_ok st w0 r" by (rule ops)
    then show ?thesis
      using st' by (simp add: replication_copies_ok_def copy_has_processed_def)
  qed
  have acked_ok: "\<exists>r. sys_replications st' w0 = Some r \<and> replication_may_ack r"
    if "w0 \<in> sys_acked_writes st'" for w0
  proof -
    from that st' have w0: "w0 \<in> sys_acked_writes st" by simp
    then obtain r where "sys_replications st w0 = Some r" "replication_may_ack r"
      using acked by blast
    moreover from this(1) none have "w0 \<noteq> w" by auto
    ultimately show ?thesis using st' by simp
  qed
  from ok' acked_ok retired st' show ?thesis
    by (auto simp: system_replication_ok_def)
next
  case (sys_ack_write w)
  then have st': "st' = st\<lparr>sys_acked_writes := insert w (sys_acked_writes st)\<rparr>"
    and ack: "system_ack_ok st w" by simp_all
  from ack have "\<exists>rop. sys_replications st w = Some rop \<and> replication_may_ack rop"
    by (rule system_ack_ok_operation)
  with inv st' show ?thesis
    by (auto simp: system_replication_ok_def replication_copies_ok_def
                   copy_has_processed_def)
next
  case (sys_replica_apply aid op)
  then have st': "st' = st\<lparr>sys_replicas := (sys_replicas st)(aid :=
                          snd (replica_apply_step op (sys_replicas st aid)))\<rparr>"
    by simp
  have mono: "copy_has_processed st a w \<Longrightarrow> copy_has_processed st' a w" for a w
    using st' by (auto simp: copy_has_processed_def replica_apply_step_keeps_processed)
  from inv have ops: "\<And>w0 r. sys_replications st w0 = Some r \<Longrightarrow>
                              replication_copies_ok st w0 r"
    by (auto simp: system_replication_ok_def)
  have ok': "replication_copies_ok st' w0 r" if "sys_replications st' w0 = Some r" for w0 r
  proof -
    from that st' have "sys_replications st w0 = Some r" by simp
    then have ok: "replication_copies_ok st w0 r" by (rule ops)
    have ret: "sys_retired_allocations st \<subseteq> sys_retired_allocations st'"
      using st' by simp
    from ok mono ret show ?thesis by (rule replication_copies_ok_mono)
  qed
  from inv ok' st' show ?thesis by (auto simp: system_replication_ok_def)
next
  case (sys_replica_apply_success w rop aid rop')
  let ?e = "snd (replica_apply_step (replica_op_of_receipt w) (sys_replicas st aid))"
  have st': "st' = st\<lparr>sys_replicas := (sys_replicas st)(aid := ?e),
                      sys_replications := (sys_replications st)(w \<mapsto> rop')\<rparr>"
    and rop: "sys_replications st w = Some rop"
    and rec: "record_replica_response aid Replica_success rop = Some rop'"
    using sys_replica_apply_success by simp_all
  have mono: "copy_has_processed st a w0 \<Longrightarrow> copy_has_processed st' a w0" for a w0
    using st' by (auto simp: copy_has_processed_def replica_apply_step_keeps_processed)
  have processed: "copy_has_processed st' aid w"
    using st' replica_apply_step_processes_op[of "replica_op_of_receipt w" "sys_replicas st aid"]
    by (simp add: copy_has_processed_def replica_op_of_receipt_def)
  have not_removed: "rop_copies rop' aid \<noteq> Some Copy_removed"
    using rec by (rule copy_steps_new_states(1))
  from inv have retired: "sys_retired_allocations st \<inter> rt_in_sync (sys_tracker st) = {}"
    by (simp add: system_replication_ok_def)
  show ?thesis
    using inv rop
  proof (rule system_replication_ok_update_op)
    show "record_replica_response aid Replica_success rop = Some rop'
          \<or> complete_fail_shard aid rop = Some rop'
          \<or> complete_mark_stale aid rop = Some rop'
          \<or> fail_no_longer_primary aid rop = Some rop'"
      using rec by simp
  qed (use st' mono processed not_removed retired in simp_all)
next
  case (sys_replication_record_failure w rop aid rop')
  then have st': "st' = st\<lparr>sys_replications := (sys_replications st)(w \<mapsto> rop')\<rparr>"
    and rop: "sys_replications st w = Some rop"
    and rec: "record_replica_response aid Replica_failure rop = Some rop'"
    by simp_all
  have pending: "rop_copies rop' aid = Some Copy_fail_shard_pending"
    using rec by (rule replica_failure_keeps_operation_alive(2))
  from inv have retired: "sys_retired_allocations st \<inter> rt_in_sync (sys_tracker st) = {}"
    by (simp add: system_replication_ok_def)
  show ?thesis
    using inv rop
  proof (rule system_replication_ok_update_op)
    show "record_replica_response aid Replica_failure rop = Some rop'
          \<or> complete_fail_shard aid rop = Some rop'
          \<or> complete_mark_stale aid rop = Some rop'
          \<or> fail_no_longer_primary aid rop = Some rop'"
      using rec by simp
  qed (use st' pending retired in \<open>simp_all add: copy_has_processed_def\<close>)
next
  case (sys_replication_no_longer_primary w rop aid rop')
  then have st': "st' = st\<lparr>sys_replications := (sys_replications st)(w \<mapsto> rop')\<rparr>"
    and rop: "sys_replications st w = Some rop"
    and nlp: "fail_no_longer_primary aid rop = Some rop'"
    by simp_all
  have state: "rop_copies rop' aid = Some Copy_no_longer_primary"
    using copy_steps_new_states(5)[OF nlp] by simp
  from inv have retired: "sys_retired_allocations st \<inter> rt_in_sync (sys_tracker st) = {}"
    by (simp add: system_replication_ok_def)
  show ?thesis
    using inv rop
  proof (rule system_replication_ok_update_op)
    show "record_replica_response aid Replica_success rop = Some rop'
          \<or> complete_fail_shard aid rop = Some rop'
          \<or> complete_mark_stale aid rop = Some rop'
          \<or> fail_no_longer_primary aid rop = Some rop'"
      using nlp by simp
  qed (use st' state retired in \<open>simp_all add: copy_has_processed_def\<close>)
next
  case (sys_replication_complete_mark_stale w rop aid rop')
  then have st': "st' = st\<lparr>sys_replications := (sys_replications st)(w \<mapsto> rop'),
                          sys_tracker := remove_in_sync aid (sys_tracker st),
                          sys_retired_allocations :=
                            insert aid (sys_retired_allocations st)\<rparr>"
    and rop: "sys_replications st w = Some rop"
    and completed: "complete_mark_stale aid rop = Some rop'"
    by simp_all
  have state: "rop_copies rop' aid = Some Copy_removed"
    using completed by (rule copy_steps_new_states(4))
  from inv have retired: "sys_retired_allocations st \<inter> rt_in_sync (sys_tracker st) = {}"
    by (simp add: system_replication_ok_def)
  then have retired': "insert aid (sys_retired_allocations st)
                         \<inter> (rt_in_sync (sys_tracker st) - {aid}) = {}"
    by blast
  show ?thesis
    using inv rop
  proof (rule system_replication_ok_update_op)
    show "record_replica_response aid Replica_success rop = Some rop'
          \<or> complete_fail_shard aid rop = Some rop'
          \<or> complete_mark_stale aid rop = Some rop'
          \<or> fail_no_longer_primary aid rop = Some rop'"
      using completed by simp
  qed (use st' state retired' in \<open>auto simp: copy_has_processed_def\<close>)
next
  case (sys_replication_complete_fail_shard w rop aid rop')
  then have st': "st' = st\<lparr>sys_replications := (sys_replications st)(w \<mapsto> rop'),
                          sys_tracker := remove_in_sync aid (sys_tracker st),
                          sys_retired_allocations :=
                            insert aid (sys_retired_allocations st)\<rparr>"
    and rop: "sys_replications st w = Some rop"
    and completed: "complete_fail_shard aid rop = Some rop'"
    by simp_all
  have state: "rop_copies rop' aid = Some Copy_removed"
    using completed by (rule copy_steps_new_states(3))
  from inv have retired: "sys_retired_allocations st \<inter> rt_in_sync (sys_tracker st) = {}"
    by (simp add: system_replication_ok_def)
  then have retired': "insert aid (sys_retired_allocations st)
                         \<inter> (rt_in_sync (sys_tracker st) - {aid}) = {}"
    by blast
  show ?thesis
    using inv rop
  proof (rule system_replication_ok_update_op)
    show "record_replica_response aid Replica_success rop = Some rop'
          \<or> complete_fail_shard aid rop = Some rop'
          \<or> complete_mark_stale aid rop = Some rop'
          \<or> fail_no_longer_primary aid rop = Some rop'"
      using completed by simp
  qed (use st' state retired' in \<open>auto simp: copy_has_processed_def\<close>)
next
  case (sys_tracker_activate_primary primary_aid local_checkpoint tracker')
  then have st': "st' = st\<lparr>sys_tracker := tracker', sys_primary_aid := Some primary_aid\<rparr>"
    and "rt_in_sync tracker' = insert primary_aid (rt_in_sync (sys_tracker st))"
    and "primary_aid \<notin> sys_retired_allocations st"
    using activate_primary_in_sync by simp_all
  then have "rt_in_sync tracker' \<subseteq> rt_in_sync (sys_tracker st) \<union> {primary_aid}"
    and "{primary_aid} \<inter> sys_retired_allocations st = {}" by auto
  with inv have "system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
    by (rule system_replication_ok_tracker_update)
  moreover have "system_replication_ok st' =
                   system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
    unfolding st' by (rule system_replication_ok_cong) simp_all
  ultimately show ?thesis by simp
next
  case (sys_start_promotion aid)
  then show ?thesis
    using inv by (simp add: system_replication_ok_def system_hand_over_primary_def)
next
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  then have act: "activate_primary_mode aid
                    (lcp_processed_checkpoint (pes_lcp (sys_primary st)))
                    (sys_tracker st) = Some tracker1"
    and nt: "update_local_checkpoint_may_notify aid
               (lcp_processed_checkpoint (fill_seq_no_gaps_lcp (pes_lcp (sys_primary st))))
               tracker1 = Some tracker'"
    and fresh: "{aid} \<inter> sys_retired_allocations st = {}"
    by simp_all
  have "rt_in_sync tracker1 = insert aid (rt_in_sync (sys_tracker st))"
    using act by (rule activate_primary_in_sync)
  moreover have "rt_in_sync tracker' \<subseteq> insert aid (rt_in_sync tracker1)"
    using nt by (rule notify_in_sync_subset)
  ultimately have sub: "rt_in_sync tracker' \<subseteq> rt_in_sync (sys_tracker st) \<union> {aid}"
    by auto
  from inv sub fresh have "system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
    by (rule system_replication_ok_tracker_update)
  moreover have "system_replication_ok st' =
                   system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
    using sys_promotion_activate by (simp only:) (rule system_replication_ok_cong, simp_all)
  ultimately show ?thesis by simp
next
  case (sys_relocation_start_handoff rel source tracker')
  then have ho: "start_relocation_handoff (sys_tracker st) = Some tracker'" by simp
  then have sub: "rt_in_sync tracker' \<subseteq> rt_in_sync (sys_tracker st) \<union> {}"
    using relocation_handoff_keeps_in_sync(1) by simp
  with inv have "system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
    by (rule system_replication_ok_tracker_update) simp
  moreover have "system_replication_ok st' =
                   system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
    using sys_relocation_start_handoff
    by (simp only:) (rule system_replication_ok_cong, simp_all)
  ultimately show ?thesis by simp
next
  case (sys_relocation_abort_handoff rel tracker' permits')
  then have ho: "abort_relocation_handoff (sys_tracker st) = Some tracker'" by simp
  then have sub: "rt_in_sync tracker' \<subseteq> rt_in_sync (sys_tracker st) \<union> {}"
    using relocation_handoff_keeps_in_sync(2) by simp
  with inv have "system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
    by (rule system_replication_ok_tracker_update) simp
  moreover have "system_replication_ok st' =
                   system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
    using sys_relocation_abort_handoff
    by (simp only:) (rule system_replication_ok_cong, simp_all)
  ultimately show ?thesis by simp
next
  case (sys_relocation_complete_handoff rel source)
  then have st': "st' = system_complete_relocation_handoff source (rel_target rel) st"
    by simp
  have accepted: "w \<in> sys_accepted_writes st" if "sys_replications st w = Some rop" for w rop
    using wr that by (auto simp: system_write_receipts_ok_def)
  have processed: "lcp_has_processed (pes_lcp (sys_primary st)) (wr_seq_no w)"
    if "w \<in> sys_accepted_writes st" for w
    using pp that by (simp add: system_primary_processed_ok_def)
  have ok': "replication_copies_ok st' w rop" if r: "sys_replications st' w = Some rop" for w rop
  proof -
    from r st' have r0: "sys_replications st w = Some rop"
      by (simp add: system_complete_relocation_handoff_def)
    with inv have ok: "replication_copies_ok st w rop"
      by (simp add: system_replication_ok_def)
    have "copy_has_processed st' aid w" if "rop_copies rop aid = Some Copy_replicated" for aid
    proof (cases "aid = source")
      case True
      then show ?thesis
        using processed[OF accepted[OF r0]] st'
        by (simp add: copy_has_processed_def system_complete_relocation_handoff_def
                      replica_engine_of_primary_def)
    next
      case False
      then show ?thesis
        using ok that st'
        by (simp add: replication_copies_ok_def copy_has_processed_def
                      system_complete_relocation_handoff_def)
    qed
    with ok st' show ?thesis
      by (simp add: replication_copies_ok_def system_complete_relocation_handoff_def)
  qed
  have acked': "\<forall>w \<in> sys_acked_writes st'.
                  \<exists>rop. sys_replications st' w = Some rop \<and> replication_may_ack rop"
    using inv st' by (simp add: system_replication_ok_def system_complete_relocation_handoff_def)
  have retired': "sys_retired_allocations st' \<inter> rt_in_sync (sys_tracker st') = {}"
    using inv st' by (simp add: system_replication_ok_def system_complete_relocation_handoff_def)
  from ok' acked' retired' show ?thesis
    by (simp add: system_replication_ok_def)
next
  case (sys_tracker_begin_mark_in_sync allocation_id local_checkpoint tracker' waiting)
  then have st': "st' = st\<lparr>sys_tracker := tracker'\<rparr>"
    and "rt_in_sync tracker' \<subseteq> insert allocation_id (rt_in_sync (sys_tracker st))"
    and "allocation_id \<notin> sys_retired_allocations st"
    using begin_mark_in_sync_subset by simp_all
  then have "rt_in_sync tracker' \<subseteq> rt_in_sync (sys_tracker st) \<union> {allocation_id}"
    and "{allocation_id} \<inter> sys_retired_allocations st = {}" by auto
  with inv show ?thesis
    unfolding st' by (rule system_replication_ok_tracker_update)
next
  case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
  then have st': "st' = st\<lparr>sys_tracker := tracker'\<rparr>"
    and "rt_in_sync tracker' \<subseteq> insert allocation_id (rt_in_sync (sys_tracker st))"
    and "allocation_id \<notin> sys_retired_allocations st"
    using notify_in_sync_subset by simp_all
  then have "rt_in_sync tracker' \<subseteq> rt_in_sync (sys_tracker st) \<union> {allocation_id}"
    and "{allocation_id} \<inter> sys_retired_allocations st = {}" by auto
  with inv show ?thesis
    unfolding st' by (rule system_replication_ok_tracker_update)
next
  case (sys_tracker_interrupt_pending allocation_id)
  then have st': "st' = st\<lparr>sys_tracker :=
                          interrupt_pending_in_sync_wait allocation_id (sys_tracker st)\<rparr>"
    by simp
  have "rt_in_sync (interrupt_pending_in_sync_wait allocation_id (sys_tracker st))
          \<subseteq> rt_in_sync (sys_tracker st) \<union> {}"
    by (simp add: interrupt_keeps_in_sync)
  with inv show ?thesis
    unfolding st' by (rule system_replication_ok_tracker_update) simp
next
  case (sys_tracker_update_from_master version in_sync_ids initializing_ids tracker')
  then have st': "st' = st\<lparr>sys_tracker := tracker'\<rparr>" by simp
  from sys_tracker_update_from_master
  have "rt_in_sync tracker' \<subseteq> rt_in_sync (sys_tracker st) \<union> in_sync_ids"
    and "in_sync_ids \<inter> sys_retired_allocations st = {}"
    using update_from_master_in_sync_subset by simp_all
  with inv show ?thesis
    unfolding st' by (rule system_replication_ok_tracker_update)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then have "system_replication_ok st' = system_replication_ok st"
    by (simp only:) (rule system_replication_ok_cong,
        simp_all add: system_apply_replica_permit_preserves_replication
                      system_apply_replica_permit_preserves_receipts
                      system_apply_replica_permit_preserves_tracker
                      system_apply_replica_permit_keeps_replica_lcp)
  with inv show ?thesis by simp
next
  case (sys_primary_write_locked req pt)
  then have "st' = system_apply_primary_write req pt st" by simp
  then have "system_replication_ok st' = system_replication_ok st"
    by (simp only:) (rule system_replication_ok_cong,
        simp_all add: system_apply_primary_write_preserves_replication
                      system_apply_primary_write_preserves_receipt_fields
                      system_apply_primary_write_preserves_tracker)
  with inv show ?thesis by simp
qed (use inv in \<open>simp_all add: system_replication_ok_def replication_copies_ok_def
                               copy_has_processed_def system_set_cs_observer_def\<close>)

lemma system_reachable_replication_ok:
  "system_reachable st \<Longrightarrow> system_replication_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_replication_initial)
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_replication_ok system_reachable_write_receipts_ok
          system_reachable_primary_processed_ok
    by blast
qed

text \<open>
  The A3 invariant, under reachability alone: an acked write's operation
  finished without failure, and every copy in the group it sampled has
  processed the write's seqno on its own engine or was removed from the
  in-sync set by a completed fail-shard or mark-stale and stays out of it.
\<close>

theorem acked_write_replicated_or_removed:
  assumes "system_reachable st"
    and "w \<in> sys_acked_writes st"
  shows "\<exists>rop. sys_replications st w = Some rop \<and> replication_may_ack rop
           \<and> (\<forall>aid \<in> rop_targets rop.
                copy_has_processed st aid w
                \<or> (aid \<in> sys_retired_allocations st \<and> aid \<notin> rt_in_sync (sys_tracker st)))
           \<and> (\<forall>aid \<in> rop_unavailable rop.
                aid \<in> sys_retired_allocations st \<and> aid \<notin> rt_in_sync (sys_tracker st))"
proof -
  have inv: "system_replication_ok st"
    using assms(1) by (rule system_reachable_replication_ok)
  then obtain rop where rop: "sys_replications st w = Some rop"
    and ack: "replication_may_ack rop"
    using assms(2) by (auto simp: system_replication_ok_def)
  from inv rop have ok: "replication_copies_ok st w rop"
    by (simp add: system_replication_ok_def)
  from inv have retired: "sys_retired_allocations st \<inter> rt_in_sync (sys_tracker st) = {}"
    by (simp add: system_replication_ok_def)
  from ok have wf: "replication_operation_well_formed rop"
    by (simp add: replication_copies_ok_def)
  have removed: "aid \<in> sys_retired_allocations st \<and> aid \<notin> rt_in_sync (sys_tracker st)"
    if "rop_copies rop aid = Some Copy_removed" for aid
    using that ok retired by (auto simp: replication_copies_ok_def)
  have replicated: "copy_has_processed st aid w"
    if "rop_copies rop aid = Some Copy_replicated" for aid
    using that ok by (simp add: replication_copies_ok_def)
  have targets: "\<forall>aid \<in> rop_targets rop.
                   copy_has_processed st aid w
                   \<or> (aid \<in> sys_retired_allocations st \<and> aid \<notin> rt_in_sync (sys_tracker st))"
    using replication_may_ack_resolved(1)[OF ack wf] removed replicated by blast
  have unavailable: "\<forall>aid \<in> rop_unavailable rop.
                       aid \<in> sys_retired_allocations st \<and> aid \<notin> rt_in_sync (sys_tracker st)"
    using replication_may_ack_resolved(2)[OF ack wf] removed by blast
  from rop ack targets unavailable show ?thesis by blast
qed

text \<open>
  Only the primary-completion step creates a write's operation, and it samples
  the in-sync set without the acting primary: copies with a routing entry are
  replication targets, the others are marked stale.
\<close>

lemma system_step_creates_replication:
  assumes step: "system_step st st'"
    and none: "sys_replications st w = None"
    and some: "sys_replications st' w = Some rop"
  shows "rop = mark_primary_applied (system_replication_targets st)
                 (system_unavailable_in_sync st) replication_operation_initial"
    and "w \<in> sys_accepted_writes st"
proof -
  have "rop = mark_primary_applied (system_replication_targets st)
                (system_unavailable_in_sync st) replication_operation_initial
        \<and> w \<in> sys_accepted_writes st"
    using step
  proof (cases rule: system_step.cases)
    case (sys_mark_primary_applied w')
    then show ?thesis using none some by (auto split: if_splits)
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    with none some show ?thesis
      by (simp add: system_apply_replica_permit_preserves_replication)
  qed (use none some in \<open>auto simp: system_set_cs_observer_def
                                     system_apply_primary_write_preserves_replication
                                     system_hand_over_primary_def
                                     system_complete_relocation_handoff_def
                               split: if_splits\<close>)
  then show "rop = mark_primary_applied (system_replication_targets st)
                     (system_unavailable_in_sync st) replication_operation_initial"
    and "w \<in> sys_accepted_writes st" by simp_all
qed

corollary system_step_new_replication_group:
  assumes "system_step st st'"
    and "sys_replications st w = None"
    and "sys_replications st' w = Some rop"
  shows "rop_targets rop \<union> rop_unavailable rop =
           rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st)"
    and "rop_targets rop =
           rt_in_sync (sys_tracker st) \<inter> srv_assigned (sys_routing st)
           - set_option (sys_primary_aid st)"
    and "replication_may_ack rop \<longleftrightarrow>
           rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st) = {}"
proof -
  have rop: "rop = mark_primary_applied (system_replication_targets st)
                     (system_unavailable_in_sync st) replication_operation_initial"
    using assms by (rule system_step_creates_replication(1))
  have group: "system_replication_targets st \<union> system_unavailable_in_sync st =
                 rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st)"
    by (auto simp: system_replication_targets_def system_unavailable_in_sync_def)
  show "rop_targets rop \<union> rop_unavailable rop =
          rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st)"
    using group by (simp add: rop mark_primary_applied_group)
  show "rop_targets rop =
          rt_in_sync (sys_tracker st) \<inter> srv_assigned (sys_routing st)
          - set_option (sys_primary_aid st)"
    by (simp add: rop mark_primary_applied_fields system_replication_targets_def)
  show "replication_may_ack rop \<longleftrightarrow>
          rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st) = {}"
    using group
    by (simp add: rop mark_primary_applied_may_ack_iff replication_operation_initial_def)
qed

text \<open>
  Right after the primary op completes, a write whose group still holds any
  in-sync copy cannot be acked: no copy has been contacted yet.
\<close>

corollary no_ack_right_after_mark_primary:
  assumes "system_step st st'"
    and "sys_replications st w = None"
    and "sys_replications st' w = Some rop"
    and "rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st) \<noteq> {}"
  shows "\<not> system_ack_ok st' w"
proof
  assume "system_ack_ok st' w"
  then have "replication_may_ack rop"
    using assms(3) by (simp add: system_ack_ok_def)
  with system_step_new_replication_group(3)[OF assms(1-3)] assms(4) show False by simp
qed

lemma system_step_keeps_replication_group:
  assumes step: "system_step st st'"
    and old: "sys_replications st w = Some rop"
    and new: "sys_replications st' w = Some rop'"
  shows "rop_targets rop' = rop_targets rop \<and> rop_unavailable rop' = rop_unavailable rop"
  using step
proof (cases rule: system_step.cases)
  case (sys_replica_apply_success w0 rop0 aid rop0')
  then show ?thesis
    using old new copy_steps_keep_group(2,3)[of aid Replica_success rop0 rop0']
    by (auto split: if_splits)
next
  case (sys_replication_record_failure w0 rop0 aid rop0')
  then show ?thesis
    using old new copy_steps_keep_group(2,3)[of aid Replica_failure rop0 rop0']
    by (auto split: if_splits)
next
  case (sys_replication_no_longer_primary w0 rop0 aid rop0')
  then show ?thesis
    using old new copy_steps_keep_group(2,3)[of aid Replica_success rop0 rop0']
    by (auto split: if_splits)
next
  case (sys_replication_complete_mark_stale w0 rop0 aid rop0')
  then show ?thesis
    using old new copy_steps_keep_group(2,3)[of aid Replica_success rop0 rop0']
    by (auto split: if_splits)
next
  case (sys_replication_complete_fail_shard w0 rop0 aid rop0')
  then show ?thesis
    using old new copy_steps_keep_group(2,3)[of aid Replica_success rop0 rop0']
    by (auto split: if_splits)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  with old new show ?thesis
    by (simp add: system_apply_replica_permit_preserves_replication)
qed (use old new in \<open>auto simp: system_set_cs_observer_def
                                 system_apply_primary_write_preserves_replication
                                 system_hand_over_primary_def
                                 system_complete_relocation_handoff_def
                           split: if_splits\<close>)

text \<open>An ack event needs the write's own operation to allow it.\<close>

lemma system_step_ack_event:
  assumes step: "system_step st st'"
    and before: "w \<notin> sys_acked_writes st"
    and after: "w \<in> sys_acked_writes st'"
  shows "system_ack_ok st w"
  using step
proof (cases rule: system_step.cases)
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  with before after show ?thesis
    by (simp add: system_apply_replica_permit_preserves_receipts)
qed (use before after in \<open>auto simp: system_set_cs_observer_def
                                     system_apply_primary_write_preserves_receipt_fields
                                     system_hand_over_primary_def
                                     system_complete_relocation_handoff_def\<close>)

subsection \<open>Relocation holds the operation block (M95, FIDELITY_GAPS A4)\<close>

text \<open>
  While a relocation is under way the tracker stays in primary mode and the
  relocation's block stays queued, so every new permit is delayed
  (\<^verbatim>\<open>IndexShardOperationPermits.java:129-155\<close>). Once drained the block is
  held and no permit is active, and the tracker's handoff flag is set exactly in
  the handoff phase. Outside a relocation no handoff is in progress.
\<close>

definition system_relocation_ok :: "system_state \<Rightarrow> bool" where
  "system_relocation_ok st \<longleftrightarrow>
     (sys_relocation st = None \<longrightarrow> \<not> rt_handoff_in_progress (sys_tracker st))
     \<and> (\<forall>rel. sys_relocation st = Some rel \<longrightarrow>
          rt_primary_mode (sys_tracker st)
          \<and> 0 < op_queued_blocks (sys_permits st)
          \<and> (rel_phase rel \<noteq> Relocation_blocked \<longrightarrow>
               op_block_held (sys_permits st) \<and> op_active (sys_permits st) = 0)
          \<and> (rt_handoff_in_progress (sys_tracker st) \<longleftrightarrow>
               rel_phase rel = Relocation_handoff_started))"

lemma try_acquire_permit_while_blocked:
  assumes "try_acquire_permit p = Some (p', acquired)"
    and "0 < op_queued_blocks p"
  shows "op_queued_blocks p' = op_queued_blocks p"
    and "op_block_held p' = op_block_held p"
    and "op_active p' = op_active p"
  using assms by (auto simp: try_acquire_permit_def split: if_splits)

lemma system_apply_replica_permit_while_blocked:
  assumes "0 < op_queued_blocks (sys_permits st)"
  shows "op_queued_blocks
           (sys_permits (snd (system_apply_replica_permit aid op_term gcp msu_marker st))) =
           op_queued_blocks (sys_permits st)"
    and "op_block_held
           (sys_permits (snd (system_apply_replica_permit aid op_term gcp msu_marker st))) =
           op_block_held (sys_permits st)"
    and "op_active
           (sys_permits (snd (system_apply_replica_permit aid op_term gcp msu_marker st))) =
           op_active (sys_permits st)"
  using assms
  by (auto simp: system_apply_replica_permit_def system_replica_permit_view_def
                 acquire_replica_permit_with_effects_def try_acquire_permit_def Let_def
           split: prod.splits if_splits)

lemma system_apply_replica_permit_preserves_relocation:
  "sys_relocation (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_relocation st"
  by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_apply_primary_write_preserves_permits:
  "sys_permits (system_apply_primary_write req pt st) = sys_permits st"
  "sys_relocation (system_apply_primary_write req pt st) = sys_relocation st"
  by (simp_all add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_relocation_ok_initial:
  "system_relocation_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_relocation_ok_def system_initial_def replication_tracker_initial_def)

lemma system_step_preserves_relocation_ok:
  assumes inv: "system_relocation_ok st"
    and step: "system_step st st'"
  shows "system_relocation_ok st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_relocation_block_operations source target permits')
  then show ?thesis
    using inv
    by (auto simp: system_relocation_ok_def begin_block_operations_def split: if_splits)
next
  case (sys_relocation_drain rel permits')
  then show ?thesis
    using inv
    by (auto simp: system_relocation_ok_def acquire_block_when_drained_def split: if_splits)
next
  case (sys_relocation_start_handoff rel source tracker')
  then show ?thesis
    using inv
    by (auto simp: system_relocation_ok_def start_relocation_handoff_def split: if_splits)
next
  case (sys_relocation_complete_handoff rel source)
  then show ?thesis
    by (simp add: system_relocation_ok_def system_complete_relocation_handoff_def)
next
  case (sys_relocation_abort_handoff rel tracker' permits')
  then show ?thesis
    by (auto simp: system_relocation_ok_def abort_relocation_handoff_def split: if_splits)
next
  case (sys_relocation_fail_blocked rel permits')
  then show ?thesis
    using inv by (simp add: system_relocation_ok_def)
next
  case (sys_relocation_fail_drained rel permits')
  then show ?thesis
    using inv by (simp add: system_relocation_ok_def)
next
  case (sys_permits_try_acquire permits' acquired)
  then show ?thesis
    using inv try_acquire_permit_while_blocked[of "sys_permits st" permits' acquired]
    by (auto simp: system_relocation_ok_def split: option.splits)
next
  case (sys_permits_release permits')
  then show ?thesis
    using inv
    by (auto simp: system_relocation_ok_def release_permit_def split: option.splits if_splits)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have st': "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  show ?thesis
    using inv system_apply_replica_permit_while_blocked[of st aid op_term gcp msu_marker]
    unfolding st'
    by (auto simp: system_relocation_ok_def system_apply_replica_permit_preserves_tracker
                   system_apply_replica_permit_preserves_relocation
             split: option.splits)
next
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  have act: "\<not> rt_primary_mode (sys_tracker st)"
    "rt_handoff_in_progress tracker1 = rt_handoff_in_progress (sys_tracker st)"
    using activate_primary_flags sys_promotion_activate by blast+
  have "rt_handoff_in_progress tracker' = rt_handoff_in_progress tracker1"
    using notify_keeps_flags(2) sys_promotion_activate by blast
  with act inv sys_promotion_activate show ?thesis
    by (auto simp: system_relocation_ok_def split: option.splits)
next
  case (sys_tracker_activate_primary primary_aid local_checkpoint tracker')
  have act: "\<not> rt_primary_mode (sys_tracker st)"
    "rt_handoff_in_progress tracker' = rt_handoff_in_progress (sys_tracker st)"
    using activate_primary_flags sys_tracker_activate_primary by blast+
  with inv sys_tracker_activate_primary show ?thesis
    by (auto simp: system_relocation_ok_def split: option.splits)
next
  case (sys_tracker_begin_mark_in_sync allocation_id local_checkpoint tracker' waiting)
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    "rt_handoff_in_progress tracker' = rt_handoff_in_progress (sys_tracker st)"
    using begin_mark_keeps_flags by blast+
  with inv sys_tracker_begin_mark_in_sync show ?thesis
    by (simp add: system_relocation_ok_def)
next
  case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    "rt_handoff_in_progress tracker' = rt_handoff_in_progress (sys_tracker st)"
    using notify_keeps_flags by blast+
  with inv sys_tracker_lcp_may_notify show ?thesis
    by (simp add: system_relocation_ok_def)
next
  case (sys_tracker_update_from_master version in_sync_ids initializing_ids tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)
             \<and> rt_handoff_in_progress tracker' = rt_handoff_in_progress (sys_tracker st)"
    using update_from_master_keeps_flags by blast
  with inv sys_tracker_update_from_master show ?thesis
    by (simp add: system_relocation_ok_def)
qed (use inv in \<open>simp_all add: system_relocation_ok_def system_set_cs_observer_def
                               system_hand_over_primary_def tracker_as_replica_def
                               system_apply_primary_write_preserves_tracker
                               system_apply_primary_write_preserves_permits
                               interrupt_keeps_flags remove_in_sync_def\<close>)

lemma system_reachable_relocation_ok:
  "system_reachable st \<Longrightarrow> system_relocation_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_relocation_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_relocation_ok by blast
qed

text \<open>Every newly accepted write runs under a primary operation permit.\<close>

lemma system_step_new_accepted_needs_permit:
  assumes step: "system_step st st'"
    and new: "w \<in> sys_accepted_writes st'" "w \<notin> sys_accepted_writes st"
  shows "0 < op_active (sys_permits st)"
  using step
proof (cases rule: system_step.cases)
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  with new show ?thesis
    by (simp add: system_apply_replica_permit_preserves_receipts)
qed (use new in \<open>simp_all add: system_set_cs_observer_def system_hand_over_primary_def
                               system_complete_relocation_handoff_def\<close>)

text \<open>
  Once a relocation has drained the source's permits, the source accepts no
  write until the relocation completes or is abandoned
  (\<^verbatim>\<open>IndexShard.java:874-968\<close>): every write needs a permit, and the held
  block leaves none active.
\<close>

theorem relocation_blocks_writes:
  assumes reach: "system_reachable st"
    and rel: "sys_relocation st = Some rel"
    and phase: "rel_phase rel \<noteq> Relocation_blocked"
  shows "op_active (sys_permits st) = 0"
    and "system_step st st' \<Longrightarrow> sys_accepted_writes st' \<subseteq> sys_accepted_writes st"
proof -
  have "system_relocation_ok st" using reach by (rule system_reachable_relocation_ok)
  then show active: "op_active (sys_permits st) = 0"
    using rel phase by (simp add: system_relocation_ok_def)
  show "sys_accepted_writes st' \<subseteq> sys_accepted_writes st" if step: "system_step st st'"
  proof
    fix w
    assume new: "w \<in> sys_accepted_writes st'"
    show "w \<in> sys_accepted_writes st"
    proof (rule ccontr)
      assume "w \<notin> sys_accepted_writes st"
      with step new have "0 < op_active (sys_permits st)"
        by (rule system_step_new_accepted_needs_permit)
      with active show False by simp
    qed
  qed
qed

end










