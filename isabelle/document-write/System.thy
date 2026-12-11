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
  M107: and its request's refresh policy.
  \<open>sys_restored_versions\<close> is the version each id resolved to right after the
  last crash (none initially).

  M103: \<open>sys_history\<close> holds every write a primary accepted in the whole run
  and \<open>sys_ack_history\<close> every write a client saw acked. No step removes from
  either, so they span crashes, restarts and primary changes.

  Each shard copy has its own replica engine (\<open>sys_replicas\<close>, by allocation
  id). \<open>sys_retired_allocations\<close> are the copies the master failed or marked
  stale for a replication operation; allocation ids are never reused, so such a
  copy never becomes in-sync again. Since M111 the primary retires a copy only
  once the master's routing has it neither in-sync nor initializing.

  M94: \<open>sys_primary_aid\<close> is the copy acting as primary, whose engine is
  \<open>sys_primary\<close> and whose node state is \<open>sys_tracker\<close>, \<open>sys_terms\<close>,
  \<open>sys_permits\<close> and \<open>sys_promotion\<close>. When another copy is promoted its
  replica engine becomes \<open>sys_primary\<close>; the accepted, acked and refreshed
  writes above then restart, so they are history since the last crash or
  primary change. \<open>sys_history\<close> and \<open>sys_ack_history\<close> do not restart.

  M96: \<open>sys_recoveries\<close> holds the peer recovery of each copy that has one;
  \<open>sys_used_allocations\<close> are the allocation ids the master has ever
  assigned, so that a new copy's id is fresh (\<^verbatim>\<open>AllocationId.newInitializing\<close>),
  and \<open>sys_peer_allocations\<close> are those it assigned to a replica or a
  relocation target, which recovers from the primary. Both are ghost state.

  M97: the master allocates a new index's primary, at a higher primary term,
  and the copy's node takes over by recovering it from its empty store
  (\<open>system_recover_from_store\<close>), so a primary that is not a promoted or
  relocated copy is always a new shard.

  M103 (FIDELITY_GAPS A6): \<open>sys_history\<close> is every write the primary has
  accepted and \<open>sys_ack_history\<close> every ack a client has seen. No step
  removes from them, so they survive crashes, closes and restarts. The sets
  above stay per engine: they restart when another engine takes over.

  M104 (FIDELITY_GAPS A6): \<open>sys_own_stores\<close> are the copies whose store only
  the copy's own primary engine has written since the copy recovered from an
  empty store, through its crashes and restarts. \<open>sys_kept_writes\<close> are the
  history writes whose operations the acting engine read from such a store
  at its restart. Both are ghost state.
\<close>

record write_receipt =
  wr_id :: document_id
  wr_kind :: primary_write_kind
  wr_seq_no :: seq_no
  wr_term :: primary_term
  wr_version :: doc_version
  wr_content :: document_content
  wr_refresh_policy :: refresh_policy

definition write_receipt_of ::
  "primary_write_request \<Rightarrow> primary_term \<Rightarrow> seq_no \<Rightarrow> doc_version \<Rightarrow> write_receipt"
  where
  "write_receipt_of req pt seq_no ver =
     \<lparr>wr_id = pwr_id req, wr_kind = pwr_kind req, wr_seq_no = seq_no,
      wr_term = pt, wr_version = ver, wr_content = pwr_content req,
      wr_refresh_policy = pwr_refresh_policy req\<rparr>"

record system_state =
  sys_primary :: primary_engine_state
  sys_primary_aid :: "allocation_id option"
  sys_replicas :: "allocation_id \<Rightarrow> replica_engine_state"
  sys_tracker :: replication_tracker
  sys_replications :: "write_receipt \<rightharpoonup> replication_operation"
  sys_realtime :: realtime_get_state
  sys_listeners :: refresh_listeners_state
  sys_promotion :: "primary_promotion_state option"
  sys_recoveries :: "allocation_id \<rightharpoonup> peer_recovery"
  sys_relocation :: "relocation_state option"
  sys_held_doc_ids :: "document_id set"
  sys_routing :: shard_routing_view
  sys_messages :: message_bag
  sys_stores :: "allocation_id \<Rightarrow> durable_baseline"
  sys_cs_view :: cluster_state
  sys_terms :: primary_terms_state
  sys_permits :: operation_permits
  sys_msu :: max_seq_no_of_updates
  sys_durability :: translog_durability
  sys_primary_after_writes :: "write_receipt \<rightharpoonup> after_write_action"
  sys_replica_after_writes :: "allocation_id \<Rightarrow> write_receipt \<rightharpoonup> after_write_action"
  sys_accepted_writes :: "write_receipt set"
  sys_acked_writes :: "write_receipt set"
  sys_refreshed_writes :: "write_receipt set"
  sys_restored_versions :: "document_id \<Rightarrow> live_version_value option"
  sys_retired_allocations :: "allocation_id set"
  sys_used_allocations :: "allocation_id set"
  sys_peer_allocations :: "allocation_id set"
  sys_crashed_copies :: "allocation_id set"
  sys_history :: "write_receipt set"
  sys_ack_history :: "write_receipt set"
  sys_own_stores :: "allocation_id set"
  sys_kept_writes :: "write_receipt set"
  sys_line_copies :: "allocation_id set"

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
       sys_recoveries   = Map.empty,
       sys_relocation   = None,
       sys_held_doc_ids = {},
       sys_routing      = shard_routing_initial initial_gcp initial_cs term,
       sys_messages     = message_bag_empty,
       sys_stores       = (\<lambda>_. empty_store),
       sys_cs_view      = initial_cs,
       sys_terms        = primary_terms_initial term,
       sys_permits      = operation_permits_initial,
       sys_msu          = msu_initial,
       sys_durability   = Durability_async,
       sys_primary_after_writes = Map.empty,
       sys_replica_after_writes = (\<lambda>_. Map.empty),
       sys_accepted_writes = {},
       sys_acked_writes = {},
       sys_refreshed_writes = {},
       sys_restored_versions = Map.empty,
       sys_retired_allocations = {},
       sys_used_allocations = {},
       sys_peer_allocations = {},
       sys_crashed_copies = {},
       sys_history = {},
       sys_ack_history = {},
       sys_own_stores = {},
       sys_kept_writes = {},
       sys_line_copies = UNIV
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

text \<open>
  The ack of write \<open>w\<close> reads \<open>w\<close>'s own replication operation and the
  primary's after-write action for \<open>w\<close> (M106, FIDELITY_GAPS A7). With no
  action the ack needs ASYNC and refresh policy NONE (M107, A8): Java's action
  with neither a sync nor a refresh finishes as soon as it runs
  (\<^verbatim>\<open>TransportWriteAction.java:416-439\<close>, \<^verbatim>\<open>:459-467\<close>).
\<close>

definition system_ack_ok :: "system_state \<Rightarrow> write_receipt \<Rightarrow> bool" where
  "system_ack_ok st w \<longleftrightarrow>
     (case sys_replications st w of
        None \<Rightarrow> False
      | Some rop \<Rightarrow> replication_may_ack rop) \<and>
     (case sys_primary_after_writes st w of
        None \<Rightarrow> sys_durability st \<noteq> Durability_request
                \<and> wr_refresh_policy w = Refresh_none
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

text \<open>
  M96: the guarantee no longer includes a rely that the primary's refresh
  listeners are enabled after a recovery's post-recovery step. That rely
  conflated the target's \<^verbatim>\<open>postRecovery\<close> with the primary's listeners
  (FIDELITY_GAPS A9); the primary enables its own listeners in
  \<open>sys_primary_post_recovery\<close>.
\<close>

definition system_guarantee_holds :: "system_state \<Rightarrow> bool" where
  "system_guarantee_holds st \<longleftrightarrow>
     system_gcp_ok st
     \<and> primary_terms_well_formed (sys_terms st)"

lemma initial_listeners_inert:
  "\<not> rls_allowed (sys_listeners
       (system_initial required initial_gcp term initial_cs))"
  by (simp add: system_initial_def refresh_listeners_initial_def)

lemma system_guarantee_initial:
  "system_guarantee_holds
     (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_guarantee_holds_def
                system_initial_def system_gcp_ok_def
                initial_tracker_gcp_ok
                primary_terms_initial_def primary_terms_well_formed_def
                operation_permits_initial_def msu_initial_def)

text \<open>
  What an ack implies about the replication group is the reachable invariant
  \<open>system_replication_ok\<close> below.
\<close>

subsection \<open>System LTS skeleton (M26)\<close>

text \<open>
  One shared-object effect per step over existing component alphabets. Message
  bag, crash, and failure routing come in later Phase-G milestones.
\<close>

lemma sys_tracker_of_replication_update [simp]:
  "sys_tracker (st\<lparr>sys_replications := r\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_recovery_update [simp]:
  "sys_tracker (st\<lparr>sys_recoveries := r\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_promotion_update [simp]:
  "sys_tracker (st\<lparr>sys_promotion := p\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_relocation_update [simp]:
  "sys_tracker (st\<lparr>sys_relocation := r\<rparr>) = sys_tracker st"
  by simp

lemma sys_replication_of_recovery_update [simp]:
  "sys_replications (st\<lparr>sys_recoveries := r\<rparr>) = sys_replications st"
  by simp

lemma sys_replication_of_promotion_update [simp]:
  "sys_replications (st\<lparr>sys_promotion := p\<rparr>) = sys_replications st"
  by simp

lemma sys_replication_of_relocation_update [simp]:
  "sys_replications (st\<lparr>sys_relocation := r\<rparr>) = sys_replications st"
  by simp

lemma sys_listeners_of_replication_update [simp]:
  "sys_listeners (st\<lparr>sys_replications := r\<rparr>) = sys_listeners st"
  by simp

lemma sys_listeners_of_recovery_only_update [simp]:
  "sys_listeners (st\<lparr>sys_recoveries := r\<rparr>) = sys_listeners st"
  by simp

lemma sys_listeners_of_promotion_update [simp]:
  "sys_listeners (st\<lparr>sys_promotion := p\<rparr>) = sys_listeners st"
  by simp

lemma sys_listeners_of_relocation_update [simp]:
  "sys_listeners (st\<lparr>sys_relocation := r\<rparr>) = sys_listeners st"
  by simp

lemma sys_recoveries_of_replication_update [simp]:
  "sys_recoveries (st\<lparr>sys_replications := r\<rparr>) = sys_recoveries st"
  by simp

lemma sys_recoveries_of_promotion_update [simp]:
  "sys_recoveries (st\<lparr>sys_promotion := p\<rparr>) = sys_recoveries st"
  by simp

lemma sys_recoveries_of_relocation_update [simp]:
  "sys_recoveries (st\<lparr>sys_relocation := r\<rparr>) = sys_recoveries st"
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

lemma sys_recoveries_of_routing_update [simp]:
  "sys_recoveries (st\<lparr>sys_routing := r\<rparr>) = sys_recoveries st"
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

lemma sys_recoveries_of_messages_update [simp]:
  "sys_recoveries (st\<lparr>sys_messages := b\<rparr>) = sys_recoveries st"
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
  "sys_primary_after_writes (st\<lparr>sys_messages := b\<rparr>) = sys_primary_after_writes st"
  by simp


lemma sys_durability_of_replication_update [simp]:
  "sys_durability (st\<lparr>sys_replications := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_replication_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_replications := r\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_recovery_update [simp]:
  "sys_durability (st\<lparr>sys_recoveries := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_recovery_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_recoveries := r\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_promotion_update [simp]:
  "sys_durability (st\<lparr>sys_promotion := p\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_promotion_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_promotion := p\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_relocation_update [simp]:
  "sys_durability (st\<lparr>sys_relocation := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_relocation_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_relocation := r\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_listeners_update [simp]:
  "sys_durability (st\<lparr>sys_listeners := l\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_listeners_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_listeners := l\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_held_update [simp]:
  "sys_durability (st\<lparr>sys_held_doc_ids := h\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_held_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_held_doc_ids := h\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_primary_update [simp]:
  "sys_durability (st\<lparr>sys_primary := p\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_primary_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_primary := p\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_replica_update [simp]:
  "sys_durability (st\<lparr>sys_replicas := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_replica_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_replicas := r\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_routing_update [simp]:
  "sys_durability (st\<lparr>sys_routing := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_routing_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_routing := r\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_stores_update [simp]:
  "sys_durability (st\<lparr>sys_stores := b\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_stores_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_stores := b\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_realtime_update [simp]:
  "sys_durability (st\<lparr>sys_realtime := r\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_realtime_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_realtime := r\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_tracker_update [simp]:
  "sys_durability (st\<lparr>sys_tracker := t\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_tracker_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_tracker := t\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_terms_update [simp]:
  "sys_durability (st\<lparr>sys_terms := t\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_terms_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_terms := t\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_permits_update [simp]:
  "sys_durability (st\<lparr>sys_permits := p\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_permits_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_permits := p\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_msu_update [simp]:
  "sys_durability (st\<lparr>sys_msu := m\<rparr>) = sys_durability st"
  by simp

lemma sys_after_write_of_msu_update [simp]:
  "sys_primary_after_writes (st\<lparr>sys_msu := m\<rparr>) = sys_primary_after_writes st"
  by simp

lemma sys_durability_of_cs_observer_set [simp]:
  "sys_durability (system_set_cs_observer st v) = sys_durability st"
  by (simp add: system_set_cs_observer_def)

lemma sys_after_write_of_cs_observer_set [simp]:
  "sys_primary_after_writes (system_set_cs_observer st v) = sys_primary_after_writes st"
  by (simp add: system_set_cs_observer_def)

lemma sys_tracker_of_stores_update [simp]:
  "sys_tracker (st\<lparr>sys_stores := b\<rparr>) = sys_tracker st"
  by simp

lemma sys_recoveries_of_stores_update [simp]:
  "sys_recoveries (st\<lparr>sys_stores := b\<rparr>) = sys_recoveries st"
  by simp

lemma sys_listeners_of_stores_update [simp]:
  "sys_listeners (st\<lparr>sys_stores := b\<rparr>) = sys_listeners st"
  by simp

lemma sys_replication_of_stores_update [simp]:
  "sys_replications (st\<lparr>sys_stores := b\<rparr>) = sys_replications st"
  by simp

lemma sys_tracker_of_crash_update [simp]:
  "sys_tracker (st\<lparr>
    sys_primary      := p,
    sys_realtime     := r,
    sys_held_doc_ids := h
  \<rparr>) =
     sys_tracker st"
  by simp

lemma sys_recoveries_of_crash_update [simp]:
  "sys_recoveries (st\<lparr>
    sys_primary      := p,
    sys_realtime     := r,
    sys_held_doc_ids := h
  \<rparr>) =
     sys_recoveries st"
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
  "sys_tracker (st\<lparr>sys_primary_after_writes := a\<rparr>) = sys_tracker st"
  by simp

lemma sys_tracker_of_terms_permits_update [simp]:
  "sys_tracker (st\<lparr>sys_terms := t, sys_permits := p\<rparr>) = sys_tracker st"
  by simp

lemma sys_terms_of_non_terms_updates [simp]:
  "sys_terms (st\<lparr>sys_permits := p\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_msu := m\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_durability := d\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_primary_after_writes := a\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_tracker := tr\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_replications := r\<rparr>) = sys_terms st"
  "sys_terms (st\<lparr>sys_listeners := l\<rparr>) = sys_terms st"
  by simp_all

lemma sys_recoveries_of_cs_observer_set [simp]:
  "sys_recoveries (system_set_cs_observer st obs) = sys_recoveries st"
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

lemma sys_recoveries_of_held_update [simp]:
  "sys_recoveries (st\<lparr>sys_held_doc_ids := h\<rparr>) = sys_recoveries st"
  by simp

lemma sys_recoveries_of_primary_update [simp]:
  "sys_recoveries (st\<lparr>sys_primary := p\<rparr>) = sys_recoveries st"
  by simp

text \<open>
  Skeleton alphabet (M26) plus Doc_Id_Lock (M27), fillSeqNoGaps (M28),
  PrimaryReplicaSyncer (M29), deepened Relocation (M32), shard/node failure
  (M33–M34), unassign (M35), A3 message bag (M37), A4 crash/durability (M38),
  and A13 stale Cluster_State views (M39). M96 replaces the private
  peer-recovery copy (M30–M31) and reassign (M36) with per-copy peer
  recovery driven by the routing.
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
                    (sys_accepted_writes st)),
           sys_history :=
             (case seq_opt of
                None \<Rightarrow> sys_history st
              | Some seq_no \<Rightarrow>
                  insert
                    (write_receipt_of req pt seq_no
                       (primary_assigned_version req (sys_primary st)))
                    (sys_history st))
         \<rparr>)"

lemma system_apply_primary_write_preserves_tracker:
  "sys_tracker (system_apply_primary_write req pt st) = sys_tracker st"
  by (simp add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_apply_primary_write_preserves_recovery:
  "sys_recoveries (system_apply_primary_write req pt st) = sys_recoveries st"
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
  Lucene doc or doc values for its id. Java gets this from unique
  auto-generated ids; retries take the update path.
\<close>

definition primary_append_only_fresh ::
  "primary_write_request \<Rightarrow> primary_engine_state \<Rightarrow> bool"
  where
  "primary_append_only_fresh req pes \<longleftrightarrow>
     (fst (primary_auto_id_step req (pes_auto_id pes)) = Some Lucene_add_document \<longrightarrow>
        lvm_get (pes_version_map pes) (pwr_id req) = None
        \<and> lucene_docs (pes_lucene pes) (pwr_id req) = None
        \<and> lucene_meta (pes_lucene pes) (pwr_id req) = None)"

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

definition write_search_result :: "write_receipt \<Rightarrow> document_content option" where
  "write_search_result w =
     (case wr_kind w of
        Primary_index \<Rightarrow> Some (wr_content w)
      | Primary_delete \<Rightarrow> None)"

lemma primary_realtime_get_lcp_update [simp]:
  "primary_realtime_get (pes\<lparr>pes_lcp := lcp\<rparr>) document_id =
     primary_realtime_get pes document_id"
  by (simp add: primary_realtime_get_def split: option.splits)

lemma primary_realtime_get_translog_update [simp]:
  "primary_realtime_get (pes\<lparr>pes_translog := tr\<rparr>) document_id =
     primary_realtime_get pes document_id"
  by (simp add: primary_realtime_get_def split: option.splits)

lemma primary_current_version_translog_update [simp]:
  "primary_current_version (pes\<lparr>pes_translog := tr\<rparr>) = primary_current_version pes"
  by (simp add: primary_current_version_def)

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

lemma system_apply_primary_write_history:
  "sys_ack_history (system_apply_primary_write req pt st) = sys_ack_history st"
  "primary_write_ok (sys_primary st) req \<Longrightarrow>
   sys_history (system_apply_primary_write req pt st) =
     insert (write_receipt_of req pt (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
               (primary_assigned_version req (sys_primary st)))
       (sys_history st)"
  "\<not> primary_write_ok (sys_primary st) req \<Longrightarrow>
   sys_history (system_apply_primary_write req pt st) = sys_history st"
proof -
  show "sys_ack_history (system_apply_primary_write req pt st) = sys_ack_history st"
    by (simp add: system_apply_primary_write_def Let_def split: prod.splits)
next
  assume ok: "primary_write_ok (sys_primary st) req"
  obtain s pes' where acc: "apply_primary_accept req pt (sys_primary st) = (s, pes')"
    by (cases "apply_primary_accept req pt (sys_primary st)") auto
  have s: "s = lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
    using apply_primary_accept_seq_no[of req pt "sys_primary st"] acc by simp
  have step: "primary_write_step req pt (sys_primary st) = (Primary_accept, Some s, pes')"
    using primary_accept_step[OF ok, of pt] acc by simp
  show "sys_history (system_apply_primary_write req pt st) =
          insert (write_receipt_of req pt (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
                    (primary_assigned_version req (sys_primary st)))
            (sys_history st)"
    using step s
    by (simp add: system_apply_primary_write_def Let_def
             split: prod.splits primary_write_kind.splits)
next
  assume "\<not> primary_write_ok (sys_primary st) req"
  then show "sys_history (system_apply_primary_write req pt st) = sys_history st"
    by (simp add: system_apply_primary_write_def primary_write_step_def
                  plan_as_primary_def primary_write_ok_def Let_def)
qed

lemma system_apply_primary_write_preserves_after_write:
  "sys_primary_after_writes (system_apply_primary_write req pt st) = sys_primary_after_writes st"
  by (simp add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_apply_primary_write_preserves_durability:
  "sys_durability (system_apply_primary_write req pt st) = sys_durability st"
  by (simp add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_apply_primary_write_preserves_replica_after_writes:
  "sys_replica_after_writes (system_apply_primary_write req pt st) =
     sys_replica_after_writes st"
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
  "sys_recoveries (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_recoveries st"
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
  "sys_history (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_history st"
  "sys_ack_history (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_ack_history st"
  by (simp_all add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_apply_replica_permit_keeps_replica_lcp:
  "res_lcp (sys_replicas (snd (system_apply_replica_permit aid op_term gcp msu_marker st))
              aid') =
     res_lcp (sys_replicas st aid')"
  by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_apply_replica_permit_keeps_replica_translog:
  "res_translog (sys_replicas (snd (system_apply_replica_permit aid op_term gcp msu_marker st))
                   aid') =
     res_translog (sys_replicas st aid')"
  by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_apply_replica_permit_preserves_replica_after_writes:
  "sys_replica_after_writes (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_replica_after_writes st"
  by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)

text \<open>
  The replication group sampled after a primary op
  (\<^verbatim>\<open>ReplicationGroup\<close>, \<^verbatim>\<open>ReplicationOperation.handlePrimaryResult\<close>):
  tracked copies with a routing entry are replication targets
  (\<^verbatim>\<open>ReplicationGroup.java:47-73\<close>; M96: a recovering copy is tracked from
  \<^verbatim>\<open>initiateTracking\<close> on), in-sync copies without one are unavailable and get
  marked stale; the copy running the operation is skipped
  (\<^verbatim>\<open>performOnReplicas\<close> compares with \<^verbatim>\<open>primary.routingEntry()\<close>).
\<close>

definition system_replication_targets :: "system_state \<Rightarrow> allocation_id set" where
  "system_replication_targets st =
     rt_tracked (sys_tracker st) \<inter> srv_assigned (sys_routing st)
     - set_option (sys_primary_aid st)"

text \<open>
  M96: the copies the routing has as initializing: assigned, not yet started
  and not failed. A primary relocation's target is one of them until the
  master completes the relocation.
\<close>

definition system_initializing_copies :: "system_state \<Rightarrow> allocation_id set" where
  "system_initializing_copies st =
     srv_assigned (sys_routing st) - srv_serving (sys_routing st) - srv_failed (sys_routing st)"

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
  Lucene store, translog (M100) and max-seqno-of-updates carry over. Replica
  engines have no auto-id clock or last translog location yet (FIDELITY_GAPS
  B2).
\<close>

definition engine_of_replica :: "replica_engine_state \<Rightarrow> primary_engine_state" where
  "engine_of_replica res =
     \<lparr>
       pes_version_map       = res_version_map res,
       pes_lcp               = res_lcp res,
       pes_auto_id           = auto_id_initial,
       pes_lucene            = res_lucene res,
       pes_translog          = res_translog res,
       pes_msu               = res_msu res,
       pes_last_translog_loc = None
     \<rparr>"

text \<open>
  M94: a copy takes the primary role when it applies a routing table that
  makes it primary with a newer term (\<^verbatim>\<open>IndexShard.updateShardState\<close>). Its
  replica engine becomes the primary engine and its tracker is its own
  replica-mode tracker. The old primary's operation permits, uid locks,
  after-write actions and relocation go with the old primary, and the engine's
  write sets restart: accepted, acked and refreshed writes and their
  replication operations are history since the last crash or primary change.
  The run's history and ack record carry over (M103).
  Which acked writes survive a failover is FIDELITY_GAPS A9. The shard's
  operation term rises only in the promoted copy's blocked section
  (\<open>sys_promotion_activate\<close>): Java asserts that a copy's term is only
  increased as part of its promotion (\<^verbatim>\<open>IndexShard.java:690\<close>). M97: the
  promoted copy is a started one (\<^verbatim>\<open>IndexShard.java:704\<close>); a copy the
  master initialized as primary recovers from its store instead.

  M102: the copy the promotion replaces is closed. The master failed it, so
  its node removes the shard and keeps its data
  (\<^verbatim>\<open>IndicesClusterStateService.java:928-943\<close>). The copy's store keeps its
  last commit and the synced part of its translog, as after a crash, and the
  copy takes no further step until it restarts from that store. Java's close
  syncs the translog first (\<^verbatim>\<open>Translog.close\<close>, \<^verbatim>\<open>Translog.java:411-427\<close>); in
  the model that is a translog sync (\<open>sys_primary_translog_sync\<close>, enabled in
  any state with an acting primary) just before the promotion.   Without that
  sync the close stands for the old node crashing before it applies the
  change.

  M108: the promoted copy keeps its own engine (\<^verbatim>\<open>IndexShard.java:751\<close>),
  and an engine's searchers are its own reader managers
  (\<^verbatim>\<open>InternalEngine.java:329\<close>). So the listeners' searcher opens on the
  promoted copy's Lucene store and, as after a restart, shows nothing until
  the next external refresh: Java's shows the copy's last refresh as a
  replica, and replica refreshes are not modelled (B18). The copy is
  started, so reads are allowed and no listener waits. The history writes
  that the promoted engine shows, or shows a later history write for, become
  the engine's kept writes.
\<close>

definition restart_searcher :: "lucene_store \<Rightarrow> engine_searcher_with_history" where
  "restart_searcher lu =
     \<lparr>esh_searcher = \<lparr>es_store = lu, es_external_generation = 0, es_internal_generation = 0\<rparr>,
      esh_last_change_gen = (\<lambda>_. Some 0)\<rparr>"

definition searcher_refreshed :: "engine_searcher_with_history \<Rightarrow> bool" where
  "searcher_refreshed esh \<longleftrightarrow> 0 < es_external_generation (esh_searcher esh)"

definition takeover_listeners :: "lucene_store \<Rightarrow> refresh_listeners_state" where
  "takeover_listeners lu =
     refresh_listeners_initial\<lparr>rls_allowed := True, rls_searcher := restart_searcher lu\<rparr>"

definition engine_covers_write ::
  "write_receipt set \<Rightarrow> replica_engine_state \<Rightarrow> write_receipt \<Rightarrow> bool"
  where
  "engine_covers_write ws res w \<longleftrightarrow>
     (\<exists>w' \<in> ws. wr_id w' = wr_id w \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
        \<and> wr_seq_no w' \<le> lcp_max_seq_no (res_lcp res)
        \<and> primary_realtime_get (engine_of_replica res) (wr_id w) = write_get_result w'
        \<and> lucene_docs (res_lucene res) (wr_id w) = write_search_result w')"

definition takeover_kept_writes :: "allocation_id \<Rightarrow> system_state \<Rightarrow> write_receipt set" where
  "takeover_kept_writes aid st =
     {w \<in> sys_history st. engine_covers_write (sys_history st) (sys_replicas st aid) w}"

text \<open>
  M110 (FIDELITY_GAPS A9): a copy agrees with a line that starts from engine
  \<open>p\<close> keeping writes \<open>ks\<close> when it processed nothing above \<open>p\<close>'s max seqno,
  resolves every document to the version \<open>p\<close> resolves, and covers every kept
  write. The line's copies (\<open>sys_line_copies\<close>) are the copies that agreed
  when the line started and those recovered from its primary since. Only
  they can be promoted without the resync and rollback that follow a Java
  promotion (\<^verbatim>\<open>IndexShard.java:751-800\<close>; FIDELITY_GAPS B9, B10).
\<close>

definition line_start_ok ::
  "primary_engine_state \<Rightarrow> write_receipt set \<Rightarrow> write_receipt set \<Rightarrow> replica_engine_state \<Rightarrow>
     bool"
  where
  "line_start_ok p ks ws res \<longleftrightarrow>
     (\<forall>s. lcp_has_processed (res_lcp res) s \<longrightarrow> s \<le> lcp_max_seq_no (pes_lcp p))
     \<and> (\<forall>d. resolve_doc_version (res_version_map res) (res_lucene res) d =
            primary_current_version p d)
     \<and> (\<forall>k \<in> ks. engine_covers_write ws res k)"

definition line_start_copies ::
  "primary_engine_state \<Rightarrow> write_receipt set \<Rightarrow> system_state \<Rightarrow> allocation_id set"
  where
  "line_start_copies p ks st = {aid. line_start_ok p ks (sys_history st) (sys_replicas st aid)}"

lemma takeover_listeners_fields [simp]:
  "rls_allowed (takeover_listeners lu)"
  "rls_listeners (takeover_listeners lu) = []"
  "rls_searcher (takeover_listeners lu) = restart_searcher lu"
  "rls_synced_through (takeover_listeners lu) = None"
  by (simp_all add: takeover_listeners_def refresh_listeners_initial_def)

lemma restart_searcher_fields:
  "es_store (esh_searcher (restart_searcher lu)) = lu"
  "es_external_generation (esh_searcher (restart_searcher lu)) = 0"
  "es_internal_generation (esh_searcher (restart_searcher lu)) = 0"
  "esh_last_change_gen (restart_searcher lu) d = Some 0"
  by (simp_all add: restart_searcher_def)

lemma restart_searcher_not_refreshed [simp]:
  "\<not> searcher_refreshed (restart_searcher lu)"
  by (simp add: searcher_refreshed_def restart_searcher_def)

lemma takeover_kept_writes_witness:
  assumes "w \<in> takeover_kept_writes aid st"
  obtains w' where "w' \<in> takeover_kept_writes aid st" "wr_id w' = wr_id w"
    "w' = w \<or> wr_seq_no w < wr_seq_no w'"
    "wr_seq_no w' \<le> lcp_max_seq_no (res_lcp (sys_replicas st aid))"
    "primary_realtime_get (engine_of_replica (sys_replicas st aid)) (wr_id w) = write_get_result w'"
    "lucene_docs (res_lucene (sys_replicas st aid)) (wr_id w) = write_search_result w'"
proof -
  let ?res = "sys_replicas st aid"
  obtain w' where w': "w' \<in> sys_history st" "wr_id w' = wr_id w"
    "w' = w \<or> wr_seq_no w < wr_seq_no w'"
    "wr_seq_no w' \<le> lcp_max_seq_no (res_lcp ?res)"
    "primary_realtime_get (engine_of_replica ?res) (wr_id w) = write_get_result w'"
    "lucene_docs (res_lucene ?res) (wr_id w) = write_search_result w'"
    using assms by (auto simp: takeover_kept_writes_def engine_covers_write_def)
  have "engine_covers_write (sys_history st) ?res w'"
    unfolding engine_covers_write_def using w' by (intro bexI[of _ w']) simp_all
  then have "w' \<in> takeover_kept_writes aid st"
    using w'(1) by (simp add: takeover_kept_writes_def)
  then show ?thesis using w' that by blast
qed

definition closed_primary_stores :: "system_state \<Rightarrow> allocation_id \<Rightarrow> durable_baseline" where
  "closed_primary_stores st =
     (case sys_primary_aid st of
        None \<Rightarrow> sys_stores st
      | Some q \<Rightarrow>
          (sys_stores st)(q := store_after_crash (sys_stores st q) (pes_translog (sys_primary st))))"

definition closed_primary_copies :: "system_state \<Rightarrow> allocation_id set" where
  "closed_primary_copies st = sys_crashed_copies st \<union> set_option (sys_primary_aid st)"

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
       sys_listeners := takeover_listeners (res_lucene (sys_replicas st aid)),
       sys_primary_after_writes := Map.empty,
       sys_replica_after_writes := (\<lambda>_. Map.empty),
       sys_replications := Map.empty,
       sys_accepted_writes := {},
       sys_acked_writes := {},
       sys_refreshed_writes := {},
       sys_restored_versions := primary_current_version (engine_of_replica (sys_replicas st aid)),
       sys_stores := closed_primary_stores st,
       sys_crashed_copies := closed_primary_copies st,
       sys_own_stores := sys_own_stores st - {aid},
       sys_kept_writes := takeover_kept_writes aid st,
       sys_line_copies :=
         line_start_copies (engine_of_replica (sys_replicas st aid)) (takeover_kept_writes aid st) st
     \<rparr>"

text \<open>
  M97: a node takes over from a copy the master initialized as the primary by
  recovering it from its store (\<^verbatim>\<open>IndexShard.recoverFromStore\<close>,
  \<^verbatim>\<open>IndexShard.java:3009-3016\<close>). The shard is new: its primary terms are the
  index's (\<^verbatim>\<open>IndexShard.java:464-473\<close>), its tracker is in replica mode, and
  it has fresh operation permits and no promotion or relocation. For an empty
  store the engine and the durable store are empty and the global checkpoint
  is \<^verbatim>\<open>NO_OPS_PERFORMED\<close> (\<^verbatim>\<open>StoreRecovery.internalRecoverFromStore\<close>,
  \<^verbatim>\<open>StoreRecovery.java:452-463\<close>). Reads stay off until the shard's
  post-recovery (\<open>sys_primary_post_recovery\<close>). The engine's write sets
  restart, as at any primary change.
\<close>

definition system_recover_from_store :: "allocation_id \<Rightarrow> system_state \<Rightarrow> system_state" where
  "system_recover_from_store aid st =
     st\<lparr>
       sys_primary := primary_engine_initial,
       sys_primary_aid := Some aid,
       sys_tracker := replication_tracker_initial no_ops_performed,
       sys_terms := primary_terms_initial (srv_primary_term (sys_routing st)),
       sys_permits := operation_permits_initial,
       sys_promotion := None,
       sys_relocation := None,
       sys_held_doc_ids := {},
       sys_realtime := realtime_get_initial,
       sys_listeners := refresh_listeners_initial,
       sys_msu := msu_initial,
       sys_stores := (sys_stores st)(aid := empty_store),
       sys_primary_after_writes := Map.empty,
       sys_replica_after_writes := (\<lambda>_. Map.empty),
       sys_replications := Map.empty,
       sys_accepted_writes := {},
       sys_acked_writes := {},
       sys_refreshed_writes := {},
       sys_restored_versions := Map.empty,
       sys_own_stores := insert aid (sys_own_stores st - set_option (sys_primary_aid st)),
       sys_kept_writes := {},
       sys_line_copies := line_start_copies primary_engine_initial {} st
     \<rparr>"

text \<open>
  M95: a primary relocation (\<^verbatim>\<open>IndexShard.relocated\<close>,
  \<^verbatim>\<open>IndexShard.java:874-968\<close>) starts once the target's recovery has marked it
  in-sync (\<^verbatim>\<open>RecoverySourceHandler.finalizeRecovery\<close>,
  \<^verbatim>\<open>RecoverySourceHandler.java:1182-1245\<close>; M96: the target's recovery from
  this source is finalized). It blocks the shard's operation
  permits and waits for them to drain. A primary write holds its permit until its
  replication operation and after-write actions are done, so the drain also waits
  for those: every after-write action the primary started has nothing pending. The handoff then checks the routing and that no primary-replica
  resync runs (\<^verbatim>\<open>verifyRelocatingState\<close>, \<^verbatim>\<open>IndexShard.java:970-999\<close>), and
  that the tracker still knows the target
  (\<^verbatim>\<open>ReplicationTracker.startRelocationHandoff\<close>).
\<close>

definition system_writes_finished :: "system_state \<Rightarrow> bool" where
  "system_writes_finished st \<longleftrightarrow>
     (\<forall>w awa. sys_primary_after_writes st w = Some awa \<longrightarrow> after_write_pending_count awa = 0)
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
  source's engine at the handoff (doc/decisions.md D26). Since M96 the target's
  own replica engine is built by its recovery, but the handoff does not install
  it (FIDELITY_GAPS B11), so the primary engine, its realtime map and
  listeners, the write history and the operation term carry over. A relocation
  does not change the primary term.
  The target has its own operation permits, uid locks and no promotion state.

  M100: a copy's translog belongs to the copy, and only its own writes append
  to it. Where the model gives a copy the primary engine's state (here and at
  recovery start), the copy keeps the translog of its entry in
  \<open>sys_replicas\<close>. At recovery start that is a fresh copy's empty translog, as
  in Java's file-based recovery (which then replays operations into it,
  FIDELITY_GAPS B11). Java's relocation source keeps the translog its engine
  had as primary; here that translog stays with the primary engine, which the
  target takes over (D26), so the source's entry keeps the translog of its
  time as a replica (O6).
\<close>

definition replica_engine_of_primary ::
  "primary_engine_state \<Rightarrow> seq_no \<Rightarrow> translog \<Rightarrow> replica_engine_state"
  where
  "replica_engine_of_primary pes gcp tr =
     \<lparr>
       res_version_map       = pes_version_map pes,
       res_lcp               = pes_lcp pes,
       res_msu               = pes_msu pes,
       res_global_checkpoint = gcp,
       res_lucene            = pes_lucene pes,
       res_translog          = tr
     \<rparr>"

definition system_complete_relocation_handoff ::
  "allocation_id \<Rightarrow> allocation_id \<Rightarrow> system_state \<Rightarrow> system_state"
  where
  "system_complete_relocation_handoff source target st =
     st\<lparr>
       sys_primary_aid := Some target,
       sys_tracker := activate_with_primary_context (sys_tracker st),
       sys_replicas := (sys_replicas st)(source :=
         replica_engine_of_primary (sys_primary st) (rt_global_checkpoint (sys_tracker st))
           (res_translog (sys_replicas st source))),
       sys_permits := operation_permits_initial,
       sys_promotion := None,
       sys_relocation := None,
       sys_held_doc_ids := {},
       sys_own_stores := sys_own_stores st - {source, target},
       sys_line_copies := insert source (sys_line_copies st)
     \<rparr>"

text \<open>
  M100: a copy's part of a write's replication. The copy applies the write's
  own operation (\<^verbatim>\<open>InternalEngine.index\<close> or \<^verbatim>\<open>delete\<close> with origin REPLICA),
  which appends it to the copy's translog, and starts its own after-write
  action for the write (\<^verbatim>\<open>WriteReplicaResult.runPostReplicaActions\<close>,
  \<^verbatim>\<open>TransportWriteAction.java:349-365\<close>). The action samples the durability,
  takes the op's translog location (\<^verbatim>\<open>:416-439\<close>), and has run its core part
  (\<^verbatim>\<open>run()\<close>, \<^verbatim>\<open>:459-467\<close>). Whether the request asks for a refresh is a free
  argument, as on the primary (FIDELITY_GAPS A8). The copy answers only when
  the action lets it (\<^verbatim>\<open>maybeFinish\<close>, \<^verbatim>\<open>:442-457\<close>).
\<close>

definition replica_write_after_write ::
  "write_receipt \<Rightarrow> bool \<Rightarrow> translog_durability \<Rightarrow> replica_engine_state \<Rightarrow>
     after_write_action"
  where
  "replica_write_after_write w needs_refresh durability e =
     after_write_finish_core
       (after_write_initial durability
          (replica_translog_location (replica_op_of_receipt w) e) needs_refresh
          (res_translog (snd (replica_apply_step (replica_op_of_receipt w) e))))"

text \<open>
  M101: the commit of a primary engine's state (\<open>capture_baseline\<close>). The
  flush syncs the translog first (\<^verbatim>\<open>InternalEngine.java:3158\<close>, which syncs in
  \<^verbatim>\<open>Translog.rollGeneration\<close>) and then commits (\<^verbatim>\<open>:3167\<close>). At recovery
  tracking the target's store gets the commit of the engine it copies: phase 1
  copies a commit and phase 2 replays and syncs the later operations before
  the target answers (\<^verbatim>\<open>RecoveryTarget.java:422-438\<close>).
\<close>

definition primary_commit :: "primary_engine_state \<Rightarrow> durable_baseline" where
  "primary_commit pes =
     capture_baseline
       \<lparr>
         ve_lucene      = pes_lucene pes,
         ve_translog    = pes_translog pes,
         ve_version_map = pes_version_map pes,
         ve_lcp         = pes_lcp pes,
         ve_auto_id     = pes_auto_id pes
       \<rparr>"

text \<open>
  M102: a crashed copy that the master allocates as primary from its store
  restarts from that store (\<^verbatim>\<open>StoreRecovery.internalRecoverFromStore\<close>,
  \<^verbatim>\<open>StoreRecovery.java:390-482\<close>; \<^verbatim>\<open>IndexShard.openEngineAndRecoverFromTranslog\<close>,
  \<^verbatim>\<open>IndexShard.java:2532-2553\<close>). The engine opens on the store's commit
  (\<^verbatim>\<open>InternalEngine.java:290-390\<close>):
  \<^item> its checkpoint tracker starts at the commit's max seqno and local
    checkpoint (\<^verbatim>\<open>:311\<close>, \<^verbatim>\<open>:381-391\<close>);
  \<^item> its version map is empty, so lookups go to Lucene (\<^verbatim>\<open>:4540-4541\<close>,
    \<^verbatim>\<open>:1119-1152\<close>);
  \<^item> its max-seqno-of-updates is the larger of the commit's max seqno and the
    translog's (\<^verbatim>\<open>:347\<close>); the translog operations at or below the local
    checkpoint do not raise it;
  \<^item> its translog opens on the store's synced operations and writes a new
    generation (\<^verbatim>\<open>Translog.java:215-223\<close>);
  \<^item> its global checkpoint is \<^verbatim>\<open>NO_OPS_PERFORMED\<close>; Java reads it from the
    translog checkpoint (\<^verbatim>\<open>IndexShard.java:2515-2527\<close>, open decision O20).
\<close>

definition store_lcp :: "durable_baseline \<Rightarrow> local_checkpoint_tracker" where
  "store_lcp db =
     \<lparr>
       lcp_max_seq_no           = db_max_seq_no db,
       lcp_processed_checkpoint = db_local_checkpoint db,
       lcp_persisted_checkpoint = db_local_checkpoint db,
       lcp_processed_pending    = {}
     \<rparr>"

text \<open>
  The operations the replay reads: those above the commit's local checkpoint
  (\<^verbatim>\<open>InternalEngine.recoverFromTranslogInternal\<close>, \<^verbatim>\<open>:682\<close>). Java's snapshot
  returns them newest generation first (\<^verbatim>\<open>MultiSnapshot.java:56-70\<close>); the
  step takes them in any order.
\<close>

definition store_replay_locations :: "durable_baseline \<Rightarrow> translog_location set" where
  "store_replay_locations db =
     {loc. \<exists>tlop. tl_ops (db_translog db) loc = Some tlop
                  \<and> db_local_checkpoint db < translog_op_seq_no tlop}"

definition replay_max_seq_no :: "durable_baseline \<Rightarrow> translog_location list \<Rightarrow> seq_no" where
  "replay_max_seq_no db locs =
     fold (\<lambda>loc m. case tl_ops (db_translog db) loc of
                     None \<Rightarrow> m
                   | Some tlop \<Rightarrow> max m (translog_op_seq_no tlop))
       locs (db_max_seq_no db)"

definition store_engine :: "durable_baseline \<Rightarrow> translog_location list \<Rightarrow> replica_engine_state" where
  "store_engine db locs =
     \<lparr>
       res_version_map       = lvm_initial,
       res_lcp               = store_lcp db,
       res_msu               = replay_max_seq_no db locs,
       res_global_checkpoint = no_ops_performed,
       res_lucene            = db_lucene db,
       res_translog          = translog_reopen (db_translog db)
     \<rparr>"

text \<open>
  Each operation is replayed with origin \<^verbatim>\<open>LOCAL_TRANSLOG_RECOVERY\<close>
  (\<^verbatim>\<open>IndexShard.java:2481-2512\<close>) through the non-primary plan, which compares
  the operation with the version map, else with the document in Lucene
  (\<^verbatim>\<open>InternalEngine.compareOpToLuceneDocBasedOnSeqNo\<close>, \<^verbatim>\<open>:1119-1152\<close>). A
  replayed operation is not appended to the translog again and is persisted
  at once (\<^verbatim>\<open>:1410-1413\<close>, \<^verbatim>\<open>:1448-1451\<close>); a no-op is marked processed and
  persisted (\<^verbatim>\<open>:2852-2860\<close>).
\<close>

definition replay_compare ::
  "live_version_map \<Rightarrow> lucene_store \<Rightarrow> replica_operation \<Rightarrow> op_vs_lucene_doc_status"
  where
  "replay_compare m store op =
     (case resolve_doc_version m store (ro_id op) of
        None \<Rightarrow> Lucene_doc_not_found
      | Some v \<Rightarrow> if ro_seq_no op > lvv_seq_no v then Op_newer else Op_stale_or_equal)"

definition replay_outcome ::
  "replica_engine_state \<Rightarrow> replica_operation \<Rightarrow> replica_apply_outcome"
  where
  "replay_outcome e op =
     (if has_been_processed_before (res_lcp e) (ro_seq_no op) then Replica_skip_processed
      else if ro_kind op = Replica_index \<and> msu_allows_append_only (res_msu e) (res_lcp e)
      then Replica_apply
      else if replay_compare (res_version_map e) (res_lucene e) op = Op_stale_or_equal
      then Replica_stale
      else Replica_apply)"

definition replay_replica_op ::
  "replica_operation \<Rightarrow> replica_engine_state \<Rightarrow> replica_engine_state"
  where
  "replay_replica_op op e =
     (case replay_outcome e op of
        Replica_skip_processed \<Rightarrow>
          replica_mark_persisted_from_translog op (replica_add_to_translog op e)
      | Replica_stale \<Rightarrow>
          replica_mark_persisted_from_translog op
            (mark_replica_seq_processed (ro_seq_no op) (replica_add_to_translog op e))
      | Replica_apply \<Rightarrow> apply_replica_op op e)"

definition replay_translog_op ::
  "translog_operation \<Rightarrow> replica_engine_state \<Rightarrow> replica_engine_state"
  where
  "replay_translog_op tlop e =
     (case tlop of
        Translog_index d s t v c \<Rightarrow>
          replay_replica_op
            \<lparr>ro_id = d, ro_kind = Replica_index, ro_seq_no = s, ro_primary_term = t,
             ro_origin = Origin_local_translog_recovery, ro_doc_version = v,
             ro_content = c\<rparr> e
      | Translog_delete d s t v \<Rightarrow>
          replay_replica_op
            \<lparr>ro_id = d, ro_kind = Replica_delete, ro_seq_no = s, ro_primary_term = t,
             ro_origin = Origin_local_translog_recovery, ro_doc_version = v,
             ro_content = Doc_deleted\<rparr> e
      | Translog_no_op s t \<Rightarrow>
          e\<lparr>res_lcp := lcp_mark_persisted s (lcp_mark_processed s (res_lcp e))\<rparr>)"

definition restart_engine :: "durable_baseline \<Rightarrow> translog_location list \<Rightarrow> replica_engine_state" where
  "restart_engine db locs =
     fold (\<lambda>loc e. case tl_ops (db_translog db) loc of
                     None \<Rightarrow> e
                   | Some tlop \<Rightarrow> replay_translog_op tlop e)
       locs (store_engine db locs)"

text \<open>
  The restarted engine, with the auto-id clock the commit records
  (\<^verbatim>\<open>InternalEngine.java:313\<close>, \<^verbatim>\<open>:635-644\<close>). The replay ends with a flush
  (\<^verbatim>\<open>:706\<close>), whose commit is \<open>primary_commit\<close> of this engine.
\<close>

definition restarted_primary :: "durable_baseline \<Rightarrow> translog_location list \<Rightarrow> primary_engine_state" where
  "restarted_primary db locs =
     (engine_of_replica (restart_engine db locs))\<lparr>
       pes_auto_id := auto_id_restore_from_commit (db_max_unsafe_auto_id db)\<rparr>"

text \<open>
  After the flush the shard fills the seqno gaps at its term
  (\<^verbatim>\<open>StoreRecovery.java:470\<close>, \<^verbatim>\<open>InternalEngine.fillSeqNoGaps\<close>,
  \<^verbatim>\<open>InternalEngine.java:607-633\<close>; the no-ops' translog entries are FIDELITY_GAPS
  B8). The shard is new, as after the empty-store recovery: its terms are the
  index's, its tracker is in replica mode, it has fresh operation permits and
  no promotion or relocation, and reads wait for its post-recovery
  (\<^verbatim>\<open>StoreRecovery.java:472\<close>). The copy is live again. The engine's write
  sets restart, as at any change of acting primary; the run's history and ack
  record carry over (M103).

  M104: the engine's searchers open on its Lucene store when the engine opens
  (\<^verbatim>\<open>InternalEngine.java:329\<close>, \<^verbatim>\<open>:856-864\<close>), so the listeners' searcher holds
  the restarted Lucene store and shows nothing until the post-recovery
  refresh. When the store is of the copy's own line, the history writes whose
  operations are in its translog become the engine's kept writes.
\<close>

definition receipt_translog_op :: "write_receipt \<Rightarrow> translog_operation" where
  "receipt_translog_op w = translog_op_of_replica_op (replica_op_of_receipt w)"

definition store_has_op :: "durable_baseline \<Rightarrow> translog_operation \<Rightarrow> bool" where
  "store_has_op db op \<longleftrightarrow> (\<exists>loc. tl_ops (db_translog db) loc = Some op)"

definition restart_kept_writes ::
  "allocation_id \<Rightarrow> system_state \<Rightarrow> write_receipt set"
  where
  "restart_kept_writes aid st =
     (if aid \<in> sys_own_stores st
      then {w \<in> sys_history st. store_has_op (sys_stores st aid) (receipt_translog_op w)}
      else {})"

definition system_restart_from_store ::
  "allocation_id \<Rightarrow> translog_location list \<Rightarrow> system_state \<Rightarrow> system_state"
  where
  "system_restart_from_store aid locs st =
     st\<lparr>
       sys_primary := (restarted_primary (sys_stores st aid) locs)\<lparr>
         pes_lcp := fill_seq_no_gaps_lcp (pes_lcp (restarted_primary (sys_stores st aid) locs))\<rparr>,
       sys_primary_aid := Some aid,
       sys_tracker := replication_tracker_initial no_ops_performed,
       sys_terms := primary_terms_initial (srv_primary_term (sys_routing st)),
       sys_permits := operation_permits_initial,
       sys_promotion := None,
       sys_relocation := None,
       sys_held_doc_ids := {},
       sys_realtime := realtime_get_initial,
       sys_listeners := refresh_listeners_initial\<lparr>
         rls_searcher := restart_searcher (pes_lucene (restarted_primary (sys_stores st aid) locs))\<rparr>,
       sys_msu := msu_initial,
       sys_stores := (sys_stores st)(aid :=
         primary_commit (restarted_primary (sys_stores st aid) locs)),
       sys_primary_after_writes := Map.empty,
       sys_replica_after_writes := (\<lambda>_. Map.empty),
       sys_replications := Map.empty,
       sys_accepted_writes := {},
       sys_acked_writes := {},
       sys_refreshed_writes := {},
       sys_restored_versions := primary_current_version (restarted_primary (sys_stores st aid) locs),
       sys_crashed_copies := sys_crashed_copies st - {aid},
       sys_kept_writes := restart_kept_writes aid st,
       sys_line_copies :=
         line_start_copies
           ((restarted_primary (sys_stores st aid) locs)\<lparr>
              pes_lcp := fill_seq_no_gaps_lcp (pes_lcp (restarted_primary (sys_stores st aid) locs))\<rparr>)
           (restart_kept_writes aid st) st
     \<rparr>"

text \<open>
  M101: crashes, syncs and flushes.
  \<^item> A crash ends one copy's process at any time
    (\<open>sys_crash_primary\<close>, \<open>sys_crash_replica\<close>). Its store keeps the last
    commit and the synced part of the translog the copy was writing; unsynced
    operations are lost. Java's restarted node rejoins under a new id and the
    master fails the old copies (\<^verbatim>\<open>AllocationService.disassociateDeadNodes\<close>,
    \<^verbatim>\<open>AllocationService.java:354\<close>, NODE_LEFT at \<^verbatim>\<open>:787\<close>). The copy takes no
    further step until the master allocates it as primary from its store and it
    restarts from that store (M102, \<open>sys_restart_from_store\<close>). A live copy
    that its node closes is a sync followed by a crash.
  \<^item> A crashed primary stops acting. Its node's in-memory shard state goes:
    engine, tracker, operation permits, promotion, relocation, uid locks,
    realtime map, refresh listeners, max-seqno-of-updates and after-write
    actions. The engine's write sets and replication operations go with it;
    since M103 the run's history and ack record do not (FIDELITY_GAPS A6).
  \<^item> A crashed replica's engine entry and after-write records stay as a
    record of what it did. No step reads or changes them.
  \<^item> \<^verbatim>\<open>IndexShard.sync()\<close> (\<^verbatim>\<open>IndexShard.java:4673-4676\<close>) syncs everything the
    copy's translog holds (\<^verbatim>\<open>TranslogWriter.sync()\<close>,
    \<^verbatim>\<open>TranslogWriter.java:397-398\<close>), periodically under ASYNC
    (\<^verbatim>\<open>IndexService.maybeFSyncTranslogs\<close>, \<^verbatim>\<open>IndexService.java:1154-1168\<close>).
    It needs no operation permit. The sync marks persisted at the processed
    checkpoint, as the after-write syncs do (B19).
  \<^item> M106 (FIDELITY_GAPS A7): the primary builds one after-write action per
    write (\<^verbatim>\<open>WritePrimaryResult.runPostReplicationActions\<close>,
    \<^verbatim>\<open>TransportWriteAction.java:304-322\<close>), after the write's replication
    operation exists (\<^verbatim>\<open>ReplicationOperation.java:203\<close>) and before its ack,
    at the location of the write's own operation in the primary's translog.
    Its durability is read when it is built (\<^verbatim>\<open>TransportWriteAction.java:433\<close>).
    A failed sync or refresh fails the response (\<^verbatim>\<open>:442-457\<close>). The action's
    sync syncs the primary's translog up to that location.
  \<^item> M107 (FIDELITY_GAPS A8): an action needs a refresh when the write's
    refresh policy is not NONE (\<^verbatim>\<open>TransportWriteAction.java:426\<close>), on the
    primary and on each replica (\<^verbatim>\<open>:488-498\<close>). The primary's IMMEDIATE refresh
    is an external refresh (\<^verbatim>\<open>PostWriteRefresh.java:92-94\<close>). Its WAIT_UNTIL
    refresh waits for a refresh listener on the write's location
    (\<^verbatim>\<open>:96-102\<close>), which answers once an external refresh covers the
    location (\<^verbatim>\<open>RefreshListeners.java:132-167\<close>; external listener,
    \<^verbatim>\<open>IndexShard.java:4281\<close>), or at once while reads are not allowed
    (\<^verbatim>\<open>IndexShard.java:4998-5020\<close>). The location is assigned when the
    write is accepted, so it is covered once an external refresh ran after
    that: \<open>w \<in> sys_refreshed_writes\<close>. The listener list only steers the
    forced refresh, whose cap \<open>sys_force_refresh_wait_until\<close> leaves free.
  \<^item> M102: the master starts a primary only on a shard-started event at the
    index's current term (\<^verbatim>\<open>ShardStartedTaskExecutor.java:113-133\<close>). The
    shard reports the term it was created with
    (\<^verbatim>\<open>IndicesClusterStateService.java:1664-1678\<close>), which the model reads as the
    shard's pending term. So the master does not start an older shard of an
    allocation id that it has initialized again.
  \<^item> M111 (FIDELITY_GAPS A9), four premises in Java's order:
    \<^item> A fail-shard or mark-stale request completes only once the master has
      the copy neither in-sync nor initializing. The master fails the copy
      (and marks it stale) or removes it from the in-sync set, and answers
      after it applied that (\<^verbatim>\<open>ShardFailedTaskExecutor.java:83-148\<close>); the
      primary goes on only on that answer (\<^verbatim>\<open>ReplicationOperation.java:242-246\<close>,
      \<^verbatim>\<open>:332-337\<close>). The master's term check (\<^verbatim>\<open>:83-107\<close>) is not
      modelled, which leaves a superset of Java's runs.
    \<^item> Primary mode activates only once the tracker's in-sync set holds every
      copy the master has in-sync, other than the copy itself:
      \<^verbatim>\<open>IndexShard.updateShardState\<close> applies the master's in-sync set
      (\<^verbatim>\<open>IndexShard.java:634-636\<close>) before it activates primary mode for a
      started primary (\<^verbatim>\<open>:686\<close>) or in the promotion's term bump (\<^verbatim>\<open>:741\<close>).
    \<^item> The master starts the routing's primary only as a primary
      (\<open>sys_master_start_primary\<close>), at the current term
      (\<^verbatim>\<open>ShardStartedTaskExecutor.java:113-136\<close>), never through a peer
      recovery's start.
    \<^item> A peer recovery starts only from a source at the routing's term. The
      source is an active primary (\<^verbatim>\<open>PeerRecoverySourceService.java:186-189\<close>)
      whose tracker knows the target from the master
      (\<^verbatim>\<open>ReplicationTracker.initiateTracking\<close>), so it applied the routing
      that initialized the target, and with it that routing's term
      (\<^verbatim>\<open>IndexShard.java:682-727\<close>).
\<close>

inductive system_step :: "system_state \<Rightarrow> system_state \<Rightarrow> bool" where
  sys_mark_primary_applied:
    "w \<in> sys_accepted_writes st \<Longrightarrow>
     sys_replications st w = None \<Longrightarrow>
     system_step st
       (st\<lparr>sys_replications :=
             (sys_replications st)(w \<mapsto>
               mark_primary_applied (system_replication_targets st)
                 (system_unavailable_in_sync st)
                 (sampled_replication_operation (pes_msu (sys_primary st))))\<rparr>)"
| sys_public_shard_refresh:
    "system_step st
       (st\<lparr>sys_listeners := public_shard_refresh (sys_listeners st),
           sys_refreshed_writes :=
             (if rls_allowed (sys_listeners st) then sys_accepted_writes st
              else sys_refreshed_writes st)\<rparr>)"
| sys_master_initialize_replica:
    "srv_primary (sys_routing st) = Some p \<Longrightarrow>
     p \<in> srv_serving (sys_routing st) \<Longrightarrow>
     p \<notin> srv_failed (sys_routing st) \<Longrightarrow>
     aid \<notin> sys_used_allocations st \<Longrightarrow>
     aid \<notin> srv_assigned (sys_routing st) \<Longrightarrow>
     aid \<notin> srv_failed (sys_routing st) \<Longrightarrow>
     aid \<notin> sys_retired_allocations st \<Longrightarrow>
     system_step st
       (st\<lparr>sys_routing := initialize_replica aid (sys_routing st),
           sys_used_allocations := insert aid (sys_used_allocations st),
           sys_peer_allocations := insert aid (sys_peer_allocations st)\<rparr>)"
| sys_recovery_start:
    "sys_recoveries st aid = None \<Longrightarrow>
     aid \<notin> sys_retired_allocations st \<Longrightarrow>
     aid \<notin> sys_crashed_copies st \<Longrightarrow>
     srv_primary (sys_routing st) = Some source \<Longrightarrow>
     source \<in> srv_serving (sys_routing st) \<Longrightarrow>
     sys_primary_aid st = Some source \<Longrightarrow>
     rt_primary_mode (sys_tracker st) \<Longrightarrow>
     pts_pending (sys_terms st) = srv_primary_term (sys_routing st) \<Longrightarrow>
     permit_available (sys_permits st) \<Longrightarrow>
     rt_local_checkpoints (sys_tracker st) aid \<noteq> None \<Longrightarrow>
     aid \<noteq> source \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recoveries := (sys_recoveries st)(aid \<mapsto>
             peer_recovery_initial source (srv_relocation_target (sys_routing st) = Some aid))\<rparr>)"
| sys_recovery_initiate_tracking:
    "sys_recoveries st aid = Some rr \<Longrightarrow>
     prc_phase rr = Recovery_started \<Longrightarrow>
     \<not> prc_failed rr \<Longrightarrow>
     sys_primary_aid st = Some (prc_source rr) \<Longrightarrow>
     aid \<notin> sys_retired_allocations st \<Longrightarrow>
     aid \<notin> sys_crashed_copies st \<Longrightarrow>
     permit_available (sys_permits st) \<Longrightarrow>
     initiate_tracking aid (sys_tracker st) = Some tracker' \<Longrightarrow>
     system_step st
       (st\<lparr>sys_tracker := tracker',
           sys_replicas := (sys_replicas st)(aid :=
             replica_engine_of_primary (sys_primary st) (rt_global_checkpoint (sys_tracker st))
               (res_translog (sys_replicas st aid))),
           sys_stores := (sys_stores st)(aid :=
             (primary_commit (sys_primary st))\<lparr>
               db_translog := translog_durable (res_translog (sys_replicas st aid))\<rparr>),
           sys_recoveries := (sys_recoveries st)(aid \<mapsto> rr\<lparr>prc_phase := Recovery_tracked\<rparr>),
           sys_own_stores := sys_own_stores st - {aid},
           sys_line_copies := insert aid (sys_line_copies st)\<rparr>)"
| sys_recovery_mark_in_sync:
    "sys_recoveries st aid = Some rr \<Longrightarrow>
     prc_phase rr = Recovery_tracked \<Longrightarrow>
     \<not> prc_failed rr \<Longrightarrow>
     sys_primary_aid st = Some (prc_source rr) \<Longrightarrow>
     aid \<notin> sys_retired_allocations st \<Longrightarrow>
     aid \<notin> sys_crashed_copies st \<Longrightarrow>
     permit_available (sys_permits st) \<Longrightarrow>
     begin_mark_allocation_in_sync aid
       (lcp_processed_checkpoint (res_lcp (sys_replicas st aid))) (sys_tracker st) =
       Some (tracker', waiting) \<Longrightarrow>
     system_step st
       (st\<lparr>sys_tracker := tracker',
           sys_recoveries := (sys_recoveries st)(aid \<mapsto> rr\<lparr>prc_phase := Recovery_marking\<rparr>)\<rparr>)"
| sys_recovery_finalize:
    "sys_recoveries st aid = Some rr \<Longrightarrow>
     prc_phase rr = Recovery_marking \<Longrightarrow>
     \<not> prc_failed rr \<Longrightarrow>
     sys_primary_aid st = Some (prc_source rr) \<Longrightarrow>
     aid \<in> rt_in_sync (sys_tracker st) \<Longrightarrow>
     aid \<notin> sys_crashed_copies st \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recoveries := (sys_recoveries st)(aid \<mapsto> rr\<lparr>prc_phase := Recovery_finalized\<rparr>)\<rparr>)"
| sys_recovery_done:
    "sys_recoveries st aid = Some rr \<Longrightarrow>
     prc_phase rr = Recovery_finalized \<Longrightarrow>
     \<not> prc_failed rr \<Longrightarrow>
     (prc_primary_relocation rr \<longrightarrow> sys_primary_aid st = Some aid) \<Longrightarrow>
     aid \<notin> sys_crashed_copies st \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recoveries := (sys_recoveries st)(aid \<mapsto> rr\<lparr>prc_phase := Recovery_done\<rparr>)\<rparr>)"
| sys_recovery_fail:
    "sys_recoveries st aid = Some rr \<Longrightarrow>
     recovery_running rr \<Longrightarrow>
     system_step st
       (st\<lparr>sys_recoveries := (sys_recoveries st)(aid \<mapsto> rr\<lparr>prc_failed := True\<rparr>),
           sys_tracker := interrupt_pending_in_sync_wait aid (sys_tracker st)\<rparr>)"
| sys_master_start_replica:
    "aid \<in> system_initializing_copies st \<Longrightarrow>
     srv_relocation_target (sys_routing st) \<noteq> Some aid \<Longrightarrow>
     srv_primary (sys_routing st) \<noteq> Some aid \<Longrightarrow>
     sys_recoveries st aid = Some rr \<Longrightarrow>
     prc_phase rr = Recovery_done \<Longrightarrow>
     system_step st (st\<lparr>sys_routing := start_replica aid (sys_routing st)\<rparr>)"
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
     aid \<in> srv_serving (sys_routing st) \<Longrightarrow>
     pts_pending (sys_terms st) < srv_primary_term (sys_routing st) \<Longrightarrow>
     sys_primary_aid st \<noteq> Some aid \<Longrightarrow>
     aid \<notin> sys_crashed_copies st \<Longrightarrow>
     system_step st (system_hand_over_primary aid st)"
| sys_promotion_activate:
    "sys_promotion st = Some pps \<Longrightarrow>
     pps_phase pps = Promotion_idle \<Longrightarrow>
     sys_primary_aid st = Some aid \<Longrightarrow>
     aid \<notin> sys_retired_allocations st \<Longrightarrow>
     rt_in_sync (srv_tracker (sys_routing st)) - {aid} \<subseteq> rt_in_sync (sys_tracker st) \<Longrightarrow>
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
     target \<notin> sys_used_allocations st \<Longrightarrow>
     system_step st
       (st\<lparr>sys_routing := start_primary_relocation target (sys_routing st),
           sys_used_allocations := insert target (sys_used_allocations st),
           sys_peer_allocations := insert target (sys_peer_allocations st)\<rparr>)"
| sys_relocation_block_operations:
    "sys_relocation st = None \<Longrightarrow>
     sys_primary_aid st = Some source \<Longrightarrow>
     srv_primary (sys_routing st) = Some source \<Longrightarrow>
     srv_relocation_target (sys_routing st) = Some target \<Longrightarrow>
     sys_recoveries st target = Some rr \<Longrightarrow>
     prc_phase rr = Recovery_finalized \<Longrightarrow>
     \<not> prc_failed rr \<Longrightarrow>
     prc_source rr = source \<Longrightarrow>
     prc_primary_relocation rr \<Longrightarrow>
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
     rel_target rel \<notin> sys_crashed_copies st \<Longrightarrow>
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
     sys_recoveries st target = Some rr \<Longrightarrow>
     prc_phase rr = Recovery_done \<Longrightarrow>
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
| sys_master_initialize_primary:
    "srv_primary (sys_routing st) = None \<Longrightarrow>
     srv_serving (sys_routing st) = {} \<Longrightarrow>
     rt_in_sync (srv_tracker (sys_routing st)) = {} \<Longrightarrow>
     aid \<notin> sys_used_allocations st \<Longrightarrow>
     aid \<notin> srv_assigned (sys_routing st) \<Longrightarrow>
     aid \<notin> srv_failed (sys_routing st) \<Longrightarrow>
     aid \<notin> sys_retired_allocations st \<Longrightarrow>
     system_step st
       (st\<lparr>sys_routing := initialize_primary aid (sys_routing st),
           sys_used_allocations := insert aid (sys_used_allocations st)\<rparr>)"
| sys_master_initialize_existing_primary:
    "srv_primary (sys_routing st) = None \<Longrightarrow>
     srv_serving (sys_routing st) = {} \<Longrightarrow>
     aid \<in> rt_in_sync (srv_tracker (sys_routing st)) \<Longrightarrow>
     system_step st
       (st\<lparr>sys_routing := initialize_existing_primary aid (sys_routing st)\<rparr>)"
| sys_recover_from_store:
    "srv_primary (sys_routing st) = Some aid \<Longrightarrow>
     aid \<in> system_initializing_copies st \<Longrightarrow>
     rt_in_sync (srv_tracker (sys_routing st)) = {} \<Longrightarrow>
     sys_primary_aid st \<noteq> Some aid \<Longrightarrow>
     aid \<notin> sys_crashed_copies st \<Longrightarrow>
     system_step st (system_recover_from_store aid st)"
| sys_restart_from_store:
    "srv_primary (sys_routing st) = Some aid \<Longrightarrow>
     aid \<in> system_initializing_copies st \<Longrightarrow>
     rt_in_sync (srv_tracker (sys_routing st)) \<noteq> {} \<Longrightarrow>
     sys_primary_aid st = None \<Longrightarrow>
     aid \<in> sys_crashed_copies st \<Longrightarrow>
     distinct locs \<Longrightarrow>
     set locs = store_replay_locations (sys_stores st aid) \<Longrightarrow>
     system_step st (system_restart_from_store aid locs st)"
| sys_master_start_primary:
    "srv_primary (sys_routing st) = Some aid \<Longrightarrow>
     aid \<in> system_initializing_copies st \<Longrightarrow>
     sys_primary_aid st = Some aid \<Longrightarrow>
     pts_pending (sys_terms st) = srv_primary_term (sys_routing st) \<Longrightarrow>
     rls_allowed (sys_listeners st) \<Longrightarrow>
     system_step st (st\<lparr>sys_routing := start_replica aid (sys_routing st)\<rparr>)"
| sys_fail_shard_copy:
    "system_step st
       (st\<lparr>sys_routing :=
             fail_and_promote aid choice modify_step outcome (sys_routing st)\<rparr>)"
| sys_fail_node_copies:
    "system_step st
       (st\<lparr>sys_routing :=
             fail_node_copies aids choice modify_step outcome (sys_routing st)\<rparr>)"
| sys_unassign_shard_copy:
    "srv_primary (sys_routing st) \<noteq> Some aid \<Longrightarrow>
     system_step st
       (st\<lparr>sys_routing :=
             unassign_shard_copy aid modify_step outcome (sys_routing st)\<rparr>)"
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
| sys_primary_flush:
    "sys_primary_aid st = Some p \<Longrightarrow>
     translog_last_location (pes_translog (sys_primary st)) loc \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_primary := (sys_primary st)\<lparr>
            pes_translog := translog_sync_up_to loc (pes_translog (sys_primary st)),
            pes_lcp :=
              lcp_mark_persisted (lcp_processed_checkpoint (pes_lcp (sys_primary st)))
                (pes_lcp (sys_primary st))\<rparr>,
          sys_stores := (sys_stores st)(p :=
            primary_commit ((sys_primary st)\<lparr>
              pes_translog := translog_sync_up_to loc (pes_translog (sys_primary st))\<rparr>))
        \<rparr>)"
| sys_primary_translog_sync:
    "sys_primary_aid st \<noteq> None \<Longrightarrow>
     translog_last_location (pes_translog (sys_primary st)) loc \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_primary := (sys_primary st)\<lparr>
            pes_translog := translog_sync_up_to loc (pes_translog (sys_primary st)),
            pes_lcp :=
              lcp_mark_persisted (lcp_processed_checkpoint (pes_lcp (sys_primary st)))
                (pes_lcp (sys_primary st))\<rparr>
        \<rparr>)"
| sys_replica_translog_sync:
    "aid \<notin> sys_crashed_copies st \<Longrightarrow>
     sys_primary_aid st \<noteq> Some aid \<Longrightarrow>
     translog_last_location (res_translog (sys_replicas st aid)) loc \<Longrightarrow>
     system_step st
       (st\<lparr>sys_replicas := (sys_replicas st)(aid :=
             replica_sync_translog loc (sys_replicas st aid))\<rparr>)"
| sys_crash_primary:
    "sys_primary_aid st = Some p \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_stores := (sys_stores st)(p :=
            store_after_crash (sys_stores st p) (pes_translog (sys_primary st))),
          sys_crashed_copies := insert p (sys_crashed_copies st),
          sys_primary := primary_engine_initial,
          sys_primary_aid := None,
          sys_tracker := replication_tracker_initial no_ops_performed,
          sys_permits := operation_permits_initial,
          sys_promotion := None,
          sys_relocation := None,
          sys_held_doc_ids := {},
          sys_realtime := realtime_get_initial,
          sys_listeners := refresh_listeners_initial,
          sys_msu := msu_initial,
          sys_primary_after_writes := Map.empty,
          sys_replica_after_writes := (\<lambda>_. Map.empty),
          sys_replications := Map.empty,
          sys_accepted_writes := {},
          sys_acked_writes := {},
          sys_refreshed_writes := {},
          sys_restored_versions := Map.empty,
          sys_kept_writes := {},
          sys_line_copies := line_start_copies primary_engine_initial {} st
        \<rparr>)"
| sys_crash_replica:
    "r \<in> sys_used_allocations st \<Longrightarrow>
     r \<notin> sys_crashed_copies st \<Longrightarrow>
     sys_primary_aid st \<noteq> Some r \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_stores := (sys_stores st)(r :=
            store_after_crash (sys_stores st r) (res_translog (sys_replicas st r))),
          sys_crashed_copies := insert r (sys_crashed_copies st)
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
     rt_primary_mode (sys_tracker st) \<Longrightarrow>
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
    "op_active (sys_permits st) > 0 \<Longrightarrow>
     w \<in> sys_accepted_writes st \<Longrightarrow>
     w \<in> dom (sys_replications st) \<Longrightarrow>
     w \<notin> sys_acked_writes st \<Longrightarrow>
     sys_primary_after_writes st w = None \<Longrightarrow>
     tl_ops (pes_translog (sys_primary st)) loc = Some (receipt_translog_op w) \<Longrightarrow>
     needs_refresh = (wr_refresh_policy w \<noteq> Refresh_none) \<Longrightarrow>
     system_step st
       (st\<lparr>sys_primary_after_writes := (sys_primary_after_writes st)(w \<mapsto>
             after_write_initial (sys_durability st) (Some loc) needs_refresh
               (pes_translog (sys_primary st)))\<rparr>)"
| sys_after_write_finish_core:
    "sys_primary_after_writes st w = Some awa \<Longrightarrow>
     system_step st
       (st\<lparr>sys_primary_after_writes :=
             (sys_primary_after_writes st)(w \<mapsto> after_write_finish_core awa)\<rparr>)"
| sys_after_write_sync:
    "op_active (sys_permits st) > 0 \<Longrightarrow>
     sys_primary_after_writes st w = Some awa \<Longrightarrow>
     awa_sync_pending awa \<Longrightarrow>
     awa_location awa = Some loc \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_primary_after_writes := (sys_primary_after_writes st)(w \<mapsto> sync_after_write awa),
          sys_primary := (sys_primary st)\<lparr>
            pes_translog := translog_sync_up_to loc (pes_translog (sys_primary st)),
            pes_lcp :=
              lcp_mark_persisted
                (lcp_processed_checkpoint (pes_lcp (sys_primary st)))
                (pes_lcp (sys_primary st))
          \<rparr>
        \<rparr>)"
| sys_after_write_sync_fail:
    "sys_primary_after_writes st w = Some awa \<Longrightarrow>
     awa_sync_pending awa \<Longrightarrow>
     system_step st
       (st\<lparr>sys_primary_after_writes :=
             (sys_primary_after_writes st)(w \<mapsto> sync_after_write_fail awa)\<rparr>)"
| sys_after_write_refresh_immediate:
    "sys_primary_after_writes st w = Some awa \<Longrightarrow>
     awa_refresh_pending awa \<Longrightarrow>
     awa_location awa = Some loc \<Longrightarrow>
     wr_refresh_policy w = Refresh_immediate \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_primary_after_writes :=
            (sys_primary_after_writes st)(w \<mapsto> after_write_finish_refresh awa),
          sys_listeners := post_write_refresh Refresh_immediate loc (sys_listeners st),
          sys_refreshed_writes :=
            (if rls_allowed (sys_listeners st)
             then sys_accepted_writes st else sys_refreshed_writes st)
        \<rparr>)"
| sys_after_write_refresh_wait_until:
    "sys_primary_after_writes st w = Some awa \<Longrightarrow>
     awa_refresh_pending awa \<Longrightarrow>
     wr_refresh_policy w = Refresh_wait_until \<Longrightarrow>
     (rls_allowed (sys_listeners st) \<longrightarrow> w \<in> sys_refreshed_writes st) \<Longrightarrow>
     system_step st
       (st\<lparr>sys_primary_after_writes :=
             (sys_primary_after_writes st)(w \<mapsto> after_write_finish_refresh awa)\<rparr>)"
| sys_after_write_refresh_fail:
    "sys_primary_after_writes st w = Some awa \<Longrightarrow>
     awa_refresh_pending awa \<Longrightarrow>
     system_step st
       (st\<lparr>sys_primary_after_writes :=
             (sys_primary_after_writes st)(w \<mapsto> after_write_fail_refresh awa)\<rparr>)"
| sys_ack_write:
    "system_ack_ok st w \<Longrightarrow>
     system_step st
       (st\<lparr>sys_acked_writes := insert w (sys_acked_writes st),
           sys_ack_history := insert w (sys_ack_history st)\<rparr>)"
| sys_permits_try_acquire:
    "try_acquire_permit (sys_permits st) = Some (permits', acquired) \<Longrightarrow>
     (acquired \<longrightarrow> rt_primary_mode (sys_tracker st)) \<Longrightarrow>
     system_step st (st\<lparr>sys_permits := permits'\<rparr>)"
| sys_permits_release:
    "release_permit (sys_permits st) = Some permits' \<Longrightarrow>
     system_step st (st\<lparr>sys_permits := permits'\<rparr>)"
| sys_replica_permit_acquire:
    "aid \<notin> sys_crashed_copies st \<Longrightarrow>
     system_apply_replica_permit aid op_term gcp msu_marker st = (outcome, st') \<Longrightarrow>
     system_step st st'"
| sys_replica_write:
    "op_active (sys_permits st) > 0 \<Longrightarrow>
     sys_replications st w = Some rop \<Longrightarrow>
     aid \<in> rop_targets rop \<Longrightarrow>
     sys_replica_after_writes st aid w = None \<Longrightarrow>
     aid \<notin> sys_crashed_copies st \<Longrightarrow>
     needs_refresh = (wr_refresh_policy w \<noteq> Refresh_none) \<Longrightarrow>
     system_step st
       (st\<lparr>sys_replicas := (sys_replicas st)(aid :=
             snd (replica_apply_step (replica_op_of_receipt w)
                    (replica_advance_msu (rop_msu rop) (sys_replicas st aid)))),
           sys_replica_after_writes := (sys_replica_after_writes st)(aid :=
             (sys_replica_after_writes st aid)(w \<mapsto>
               replica_write_after_write w needs_refresh (sys_durability st)
                 (sys_replicas st aid)))\<rparr>)"
| sys_replica_after_write_sync:
    "op_active (sys_permits st) > 0 \<Longrightarrow>
     sys_replica_after_writes st aid w = Some awa \<Longrightarrow>
     awa_sync_pending awa \<Longrightarrow>
     awa_location awa = Some loc \<Longrightarrow>
     aid \<notin> sys_crashed_copies st \<Longrightarrow>
     system_step st
       (st\<lparr>sys_replicas := (sys_replicas st)(aid :=
             replica_sync_translog loc (sys_replicas st aid)),
           sys_replica_after_writes := (sys_replica_after_writes st)(aid :=
             (sys_replica_after_writes st aid)(w \<mapsto> sync_after_write awa))\<rparr>)"
| sys_replica_after_write_sync_fail:
    "sys_replica_after_writes st aid w = Some awa \<Longrightarrow>
     awa_sync_pending awa \<Longrightarrow>
     system_step st
       (st\<lparr>sys_replica_after_writes := (sys_replica_after_writes st)(aid :=
             (sys_replica_after_writes st aid)(w \<mapsto> sync_after_write_fail awa))\<rparr>)"
| sys_replica_after_write_refresh:
    "sys_replica_after_writes st aid w = Some awa \<Longrightarrow>
     awa_refresh_pending awa \<Longrightarrow>
     aid \<notin> sys_crashed_copies st \<Longrightarrow>
     system_step st
       (st\<lparr>sys_replica_after_writes := (sys_replica_after_writes st)(aid :=
             (sys_replica_after_writes st aid)(w \<mapsto> after_write_finish_refresh awa))\<rparr>)"
| sys_replica_after_write_refresh_fail:
    "sys_replica_after_writes st aid w = Some awa \<Longrightarrow>
     awa_refresh_pending awa \<Longrightarrow>
     system_step st
       (st\<lparr>sys_replica_after_writes := (sys_replica_after_writes st)(aid :=
             (sys_replica_after_writes st aid)(w \<mapsto> after_write_fail_refresh awa))\<rparr>)"
| sys_replica_respond_success:
    "op_active (sys_permits st) > 0 \<Longrightarrow>
     sys_replications st w = Some rop \<Longrightarrow>
     sys_replica_after_writes st aid w = Some awa \<Longrightarrow>
     after_write_may_respond awa \<Longrightarrow>
     aid \<notin> sys_crashed_copies st \<Longrightarrow>
     record_replica_response aid Replica_success rop = Some rop' \<Longrightarrow>
     system_step st (st\<lparr>sys_replications := (sys_replications st)(w \<mapsto> rop')\<rparr>)"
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
     aid \<notin> rt_in_sync (srv_tracker (sys_routing st)) \<Longrightarrow>
     aid \<notin> system_initializing_copies st \<Longrightarrow>
     system_step st
       (st\<lparr>
          sys_replications := (sys_replications st)(w \<mapsto> rop'),
          sys_tracker := remove_in_sync aid (sys_tracker st),
          sys_retired_allocations := insert aid (sys_retired_allocations st)
        \<rparr>)"
| sys_replication_complete_fail_shard:
    "sys_replications st w = Some rop \<Longrightarrow>
     complete_fail_shard aid rop = Some rop' \<Longrightarrow>
     aid \<notin> rt_in_sync (srv_tracker (sys_routing st)) \<Longrightarrow>
     aid \<notin> system_initializing_copies st \<Longrightarrow>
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
     rt_in_sync (srv_tracker (sys_routing st)) - {primary_aid} \<subseteq> rt_in_sync (sys_tracker st) \<Longrightarrow>
     local_checkpoint = lcp_processed_checkpoint (pes_lcp (sys_primary st)) \<Longrightarrow>
     srv_primary (sys_routing st) = Some primary_aid \<Longrightarrow>
     primary_aid \<in> srv_serving (sys_routing st) \<Longrightarrow>
     sys_primary_aid st = Some primary_aid \<Longrightarrow>
     pts_pending (sys_terms st) = srv_primary_term (sys_routing st) \<Longrightarrow>
     sys_promotion st = None \<Longrightarrow>
     system_step st (st\<lparr>sys_tracker := tracker'\<rparr>)"
| sys_tracker_lcp_may_notify:
    "update_local_checkpoint_may_notify allocation_id local_checkpoint
       (sys_tracker st) = Some tracker' \<Longrightarrow>
     allocation_id \<notin> sys_retired_allocations st \<Longrightarrow>
     system_step st (st\<lparr>sys_tracker := tracker'\<rparr>)"
| sys_tracker_update_from_master:
    "update_from_master version (rt_in_sync (srv_tracker (sys_routing st)))
       (system_initializing_copies st) (sys_tracker st) = Some tracker' \<Longrightarrow>
     rt_in_sync (srv_tracker (sys_routing st)) \<inter> sys_retired_allocations st = {} \<Longrightarrow>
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

subsection \<open>Tracker effect of a step (M96)\<close>

text \<open>
  Each step leaves the acting primary's tracker alone or applies one tracker
  operation to it.
\<close>

lemma system_step_tracker_cases:
  assumes "system_step st st'"
  obtains (same) "sys_tracker st' = sys_tracker st"
  | (activate) aid lcp where
      "activate_primary_mode aid lcp (sys_tracker st) = Some (sys_tracker st')"
  | (promote) aid lcp t1 lcp' where
      "activate_primary_mode aid lcp (sys_tracker st) = Some t1"
      "update_local_checkpoint_may_notify aid lcp' t1 = Some (sys_tracker st')"
  | (as_replica) gcp where "sys_tracker st' = tracker_as_replica gcp (sys_tracker st)"
  | (handoff) "start_relocation_handoff (sys_tracker st) = Some (sys_tracker st')
               \<or> abort_relocation_handoff (sys_tracker st) = Some (sys_tracker st')"
  | (primary_context)
      "sys_tracker st' = activate_with_primary_context (sys_tracker st)"
  | (notify) aid lcp where
      "update_local_checkpoint_may_notify aid lcp (sys_tracker st) = Some (sys_tracker st')"
  | (from_master) v I J where
      "update_from_master v I J (sys_tracker st) = Some (sys_tracker st')"
  | (remove) aid where "sys_tracker st' = remove_in_sync aid (sys_tracker st)"
  | (initiate) aid where "initiate_tracking aid (sys_tracker st) = Some (sys_tracker st')"
  | (mark) aid lcp w where
      "begin_mark_allocation_in_sync aid lcp (sys_tracker st) = Some (sys_tracker st', w)"
  | (interrupt) aid where
      "sys_tracker st' = interrupt_pending_in_sync_wait aid (sys_tracker st)"
  | (fresh) gcp where "sys_tracker st' = replication_tracker_initial gcp"
  using assms
proof (cases rule: system_step.cases)
  case (sys_tracker_activate_primary primary_aid local_checkpoint tracker')
  then have "activate_primary_mode primary_aid local_checkpoint (sys_tracker st) =
               Some (sys_tracker st')" by simp
  then show ?thesis by (rule activate)
next
  case (sys_recover_from_store aid)
  then have "sys_tracker st' = replication_tracker_initial no_ops_performed"
    by (simp add: system_recover_from_store_def)
  then show ?thesis by (rule fresh)
next
  case (sys_restart_from_store aid locs)
  then have "sys_tracker st' = replication_tracker_initial no_ops_performed"
    by (simp add: system_restart_from_store_def)
  then show ?thesis by (rule fresh)
next
  case (sys_crash_primary p)
  then have "sys_tracker st' = replication_tracker_initial no_ops_performed"
    by simp
  then show ?thesis by (rule fresh)
next
  case (sys_start_promotion aid)
  then have "sys_tracker st' =
               tracker_as_replica (res_global_checkpoint (sys_replicas st aid)) (sys_tracker st)"
    by (simp add: system_hand_over_primary_def)
  then show ?thesis by (rule as_replica)
next
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  then have "activate_primary_mode aid (lcp_processed_checkpoint (pes_lcp (sys_primary st)))
               (sys_tracker st) = Some tracker1"
    and "update_local_checkpoint_may_notify aid
           (lcp_processed_checkpoint (fill_seq_no_gaps_lcp (pes_lcp (sys_primary st))))
           tracker1 = Some (sys_tracker st')" by simp_all
  then show ?thesis by (rule promote)
next
  case (sys_relocation_start_handoff rel source tracker')
  then have "start_relocation_handoff (sys_tracker st) = Some (sys_tracker st')
             \<or> abort_relocation_handoff (sys_tracker st) = Some (sys_tracker st')" by simp
  then show ?thesis by (rule handoff)
next
  case (sys_relocation_abort_handoff rel tracker' permits')
  then have "start_relocation_handoff (sys_tracker st) = Some (sys_tracker st')
             \<or> abort_relocation_handoff (sys_tracker st) = Some (sys_tracker st')" by simp
  then show ?thesis by (rule handoff)
next
  case (sys_relocation_complete_handoff rel source)
  then have "sys_tracker st' = activate_with_primary_context (sys_tracker st)"
    by (simp add: system_complete_relocation_handoff_def)
  then show ?thesis by (rule primary_context)
next
  case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
  then have "update_local_checkpoint_may_notify allocation_id local_checkpoint
               (sys_tracker st) = Some (sys_tracker st')" by simp
  then show ?thesis by (rule notify)
next
  case (sys_tracker_update_from_master version tracker')
  then have "update_from_master version (rt_in_sync (srv_tracker (sys_routing st)))
               (system_initializing_copies st) (sys_tracker st) = Some (sys_tracker st')"
    by simp
  then show ?thesis by (rule from_master)
next
  case (sys_replication_complete_mark_stale w rop aid rop')
  then have "sys_tracker st' = remove_in_sync aid (sys_tracker st)" by simp
  then show ?thesis by (rule remove)
next
  case (sys_replication_complete_fail_shard w rop aid rop')
  then have "sys_tracker st' = remove_in_sync aid (sys_tracker st)" by simp
  then show ?thesis by (rule remove)
next
  case (sys_recovery_initiate_tracking aid rr tracker')
  then have "initiate_tracking aid (sys_tracker st) = Some (sys_tracker st')" by simp
  then show ?thesis by (rule initiate)
next
  case (sys_recovery_mark_in_sync aid rr tracker' waiting)
  then have "begin_mark_allocation_in_sync aid
               (lcp_processed_checkpoint (res_lcp (sys_replicas st aid))) (sys_tracker st) =
               Some (sys_tracker st', waiting)" by simp
  then show ?thesis by (rule mark)
next
  case (sys_recovery_fail aid rr)
  then have "sys_tracker st' = interrupt_pending_in_sync_wait aid (sys_tracker st)" by simp
  then show ?thesis by (rule interrupt)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then have "sys_tracker st' = sys_tracker st"
    by (simp add: system_apply_replica_permit_preserves_tracker)
  then show ?thesis by (rule same)
qed (rule same; simp add: system_set_cs_observer_def system_apply_primary_write_preserves_tracker)+

lemma system_step_preserves_gcp_ok:
  assumes step: "system_step st st'"
    and gcp0: "system_gcp_ok st"
  shows "system_gcp_ok st'"
proof -
  from gcp0 have t: "tracker_gcp_ok (sys_tracker st)" by (simp add: system_gcp_ok_def)
  have "tracker_gcp_ok (sys_tracker st')"
    using step
  proof (cases rule: system_step_tracker_cases)
    case same
    then show ?thesis using t by simp
  next
    case (activate aid lcp)
    then show ?thesis using t activate_primary_preserves_tracker_gcp_ok by blast
  next
    case (promote aid lcp t1 lcp')
    then show ?thesis
      using t activate_primary_preserves_tracker_gcp_ok notify_preserves_tracker_gcp_ok
      by blast
  next
    case (as_replica gcp)
    then show ?thesis using t tracker_as_replica_gcp_ok by simp
  next
    case handoff
    then show ?thesis
      using t start_handoff_preserves_tracker_gcp_ok abort_handoff_preserves_tracker_gcp_ok
      by blast
  next
    case primary_context
    then show ?thesis using t activate_with_primary_context_preserves_tracker_gcp_ok by simp
  next
    case (notify aid lcp)
    then show ?thesis using t notify_preserves_tracker_gcp_ok by blast
  next
    case (from_master v I J)
    then show ?thesis using t update_from_master_preserves_tracker_gcp_ok by blast
  next
    case (remove aid)
    then show ?thesis using t remove_in_sync_preserves_tracker_gcp_ok by simp
  next
    case (initiate aid)
    then show ?thesis using t initiate_tracking_preserves_tracker_gcp_ok by blast
  next
    case (mark aid lcp w)
    then show ?thesis using t begin_mark_preserves_tracker_gcp_ok by blast
  next
    case (interrupt aid)
    then show ?thesis using t interrupt_preserves_tracker_gcp_ok by simp
  next
    case (fresh gcp)
    then show ?thesis by (simp add: initial_tracker_gcp_ok)
  qed
  then show ?thesis by (simp add: system_gcp_ok_def)
qed

text \<open>
  M96: the acting primary's tracker keeps \<^verbatim>\<open>ReplicationTracker.invariant\<close>'s
  tracking conditions (\<open>tracker_tracking_ok\<close>).
\<close>

definition system_tracking_ok :: "system_state \<Rightarrow> bool" where
  "system_tracking_ok st \<longleftrightarrow> tracker_tracking_ok (sys_tracker st)"

lemma system_tracking_ok_initial:
  "system_tracking_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_tracking_ok_def system_initial_def initial_tracker_tracking_ok)

lemma system_step_preserves_tracking_ok:
  assumes step: "system_step st st'"
    and ok0: "system_tracking_ok st"
  shows "system_tracking_ok st'"
proof -
  from ok0 have t: "tracker_tracking_ok (sys_tracker st)"
    by (simp add: system_tracking_ok_def)
  have "tracker_tracking_ok (sys_tracker st')"
    using step
  proof (cases rule: system_step_tracker_cases)
    case same
    then show ?thesis using t by simp
  next
    case (activate aid lcp)
    then show ?thesis using t activate_primary_preserves_tracking_ok by blast
  next
    case (promote aid lcp t1 lcp')
    then show ?thesis
      using t activate_primary_preserves_tracking_ok notify_preserves_tracking_ok by blast
  next
    case (as_replica gcp)
    then show ?thesis using tracker_as_replica_tracking_ok by simp
  next
    case handoff
    then show ?thesis
      using t start_handoff_preserves_tracking_ok abort_handoff_preserves_tracking_ok by blast
  next
    case primary_context
    then show ?thesis using t activate_with_primary_context_tracking_ok by simp
  next
    case (notify aid lcp)
    then show ?thesis using t notify_preserves_tracking_ok by blast
  next
    case (from_master v I J)
    then show ?thesis using t update_from_master_preserves_tracking_ok by blast
  next
    case (remove aid)
    then show ?thesis using t remove_in_sync_preserves_tracking_ok by simp
  next
    case (initiate aid)
    then show ?thesis using t initiate_tracking_preserves_tracking_ok by blast
  next
    case (mark aid lcp w)
    then show ?thesis using t begin_mark_preserves_tracking_ok by blast
  next
    case (interrupt aid)
    then show ?thesis using t interrupt_preserves_tracking_ok by simp
  next
    case (fresh gcp)
    then show ?thesis by (simp add: initial_tracker_tracking_ok)
  qed
  then show ?thesis by (simp add: system_tracking_ok_def)
qed

lemma system_reachable_tracking_ok:
  "system_reachable st \<Longrightarrow> system_tracking_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_tracking_ok_initial)
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_tracking_ok by blast
qed

lemma system_ack_ok_ignores_relocation [simp]:
  "system_ack_ok (st\<lparr>sys_relocation := r\<rparr>) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (st\<lparr>sys_relocation := r\<rparr>) = sys_durability st"
    by (rule sys_durability_of_relocation_update)
  have a: "sys_primary_after_writes (st\<lparr>sys_relocation := r\<rparr>) = sys_primary_after_writes st"
    by (rule sys_after_write_of_relocation_update)
  have rep: "sys_replications (st\<lparr>sys_relocation := r\<rparr>) = sys_replications st"
    by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma system_ack_ok_ignores_recovery [simp]:
  "system_ack_ok (st\<lparr>sys_recoveries := r\<rparr>) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (st\<lparr>sys_recoveries := r\<rparr>) = sys_durability st"
    by (rule sys_durability_of_recovery_update)
  have a: "sys_primary_after_writes (st\<lparr>sys_recoveries := r\<rparr>) = sys_primary_after_writes st"
    by (rule sys_after_write_of_recovery_update)
  have rep: "sys_replications (st\<lparr>sys_recoveries := r\<rparr>) = sys_replications st"
    by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma system_ack_ok_ignores_promotion [simp]:
  "system_ack_ok (st\<lparr>sys_promotion := p\<rparr>) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (st\<lparr>sys_promotion := p\<rparr>) = sys_durability st"
    by (rule sys_durability_of_promotion_update)
  have a: "sys_primary_after_writes (st\<lparr>sys_promotion := p\<rparr>) = sys_primary_after_writes st"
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
  have a: "sys_primary_after_writes (st\<lparr>sys_messages := b\<rparr>) = sys_primary_after_writes st"
    by (rule sys_after_write_of_messages_update)
  have rep: "sys_replications (st\<lparr>sys_messages := b\<rparr>) = sys_replications st"
    by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma system_ack_ok_ignores_stores [simp]:
  "system_ack_ok (st\<lparr>sys_stores := b\<rparr>) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (st\<lparr>sys_stores := b\<rparr>) = sys_durability st"
    by (rule sys_durability_of_stores_update)
  have a: "sys_primary_after_writes (st\<lparr>sys_stores := b\<rparr>) = sys_primary_after_writes st"
    by (rule sys_after_write_of_stores_update)
  have rep: "sys_replications (st\<lparr>sys_stores := b\<rparr>) = sys_replications st"
    by simp
  show ?thesis
    unfolding system_ack_ok_def d a rep by simp
qed

lemma system_ack_ok_ignores_routing [simp]:
  "system_ack_ok (st\<lparr>sys_routing := r\<rparr>) w \<longleftrightarrow> system_ack_ok st w"
proof -
  have d: "sys_durability (st\<lparr>sys_routing := r\<rparr>) = sys_durability st"
    by (rule sys_durability_of_routing_update)
  have a: "sys_primary_after_writes (st\<lparr>sys_routing := r\<rparr>) = sys_primary_after_writes st"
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
  have a: "sys_primary_after_writes (system_set_cs_observer st v) = sys_primary_after_writes st"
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
  have a: "sys_primary_after_writes ?st' = sys_primary_after_writes st" by simp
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
                    fail_and_promote
                        aid
                        choice
                        modify_step
                        (Cluster_state_success new_state)
                        (sys_routing st)\<rparr>))
           aid"
  using assms by (simp add: shard_copy_may_serve_def fail_shard_copy_def)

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
    and "rt_primary_mode (sys_tracker st)"
    and "pt = pts_operation (sys_terms st)"
    and "primary_append_only_fresh req (sys_primary st)"
  shows "system_step st (system_apply_primary_write req pt st)"
  using assms by (rule sys_primary_write_locked)





lemma system_step_preserves_guarantee:
  assumes g: "system_guarantee_holds st"
    and step: "system_step st st'"
  shows "system_guarantee_holds st'"
proof -
  from g have gcp0: "system_gcp_ok st"
    and terms0: "primary_terms_well_formed (sys_terms st)"
    by (simp_all add: system_guarantee_holds_def)
  have gcp: "system_gcp_ok st'"
    using step gcp0 by (rule system_step_preserves_gcp_ok)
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
  next
    case (sys_recover_from_store aid)
    then show ?thesis
      by (simp add: system_recover_from_store_def primary_terms_initial_def
                    primary_terms_well_formed_def)
  next
    case (sys_restart_from_store aid locs)
    then show ?thesis
      by (simp add: system_restart_from_store_def primary_terms_initial_def
                    primary_terms_well_formed_def)
  qed (simp_all add: system_set_cs_observer_def system_hand_over_primary_def
                     system_complete_relocation_handoff_def
                     system_apply_primary_write_preserves_terms)
  from gcp terms show ?thesis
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
  case (sys_replica_respond_success w rop aid awa rop')
  then have "w \<in> dom (sys_replications st)" by auto
  then show ?thesis
    using sys_replica_respond_success inv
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
                   system_complete_relocation_handoff_def system_recover_from_store_def
                   system_restart_from_store_def)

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
  case (sys_after_write_refresh_immediate w awa loc)
  show ?thesis
  proof (cases "rls_allowed (sys_listeners st)")
    case True
    show ?thesis
      by (rule system_search_receipts_refreshed[OF inv])
         (use sys_after_write_refresh_immediate True in
            \<open>simp_all add: rls_searcher_post_write_refresh\<close>)
  next
    case False
    show ?thesis
      by (rule system_search_receipts_same[OF inv])
         (use sys_after_write_refresh_immediate False in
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
  case (sys_crash_primary p)
  then show ?thesis
    using search_receipts_initial
    by (simp add: system_search_receipts_ok_def refresh_listeners_initial_def)
next
  case (sys_start_promotion aid)
  then show ?thesis
    by (simp add: system_search_receipts_ok_def search_receipts_ok_def
                  system_hand_over_primary_def restart_searcher_fields)
next
  case (sys_recover_from_store aid)
  then show ?thesis
    using search_receipts_initial
    by (simp add: system_search_receipts_ok_def system_recover_from_store_def
                  refresh_listeners_initial_def)
next
  case (sys_restart_from_store aid locs)
  then show ?thesis
    by (simp add: system_search_receipts_ok_def system_restart_from_store_def
                  search_receipts_ok_def restart_searcher_def)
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
  A refresh only runs on read-allowed listeners, and only a store recovery
  disables them, which also forgets the refreshed writes, so once some write
  has been refreshed the primary's search is allowed.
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
                system_complete_relocation_handoff_def system_recover_from_store_def
                system_restart_from_store_def)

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

subsection \<open>Primary terms (M97)\<close>

text \<open>
  The routing's primary term never decreases. The node's pending primary term
  and the term of a promotion in progress never exceed it: the node takes them
  from the routing (\<^verbatim>\<open>IndexShard\<close> constructor, \<^verbatim>\<open>IndexShard.java:464-473\<close>;
  \<^verbatim>\<open>IndexShard.updateShardState\<close>, \<^verbatim>\<open>IndexShard.java:682-727\<close>).
\<close>

definition system_terms_ok :: "system_state \<Rightarrow> bool" where
  "system_terms_ok st \<longleftrightarrow>
     pts_pending (sys_terms st) \<le> srv_primary_term (sys_routing st)
     \<and> (\<forall>pps. sys_promotion st = Some pps \<longrightarrow>
            pps_primary_term pps \<le> srv_primary_term (sys_routing st))"

lemma system_terms_ok_initial:
  "system_terms_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_terms_ok_def system_initial_def shard_routing_initial_def
                primary_terms_initial_def)

lemma promotion_term_unchanged [simp]:
  "pps_primary_term (start_primary_replica_sync s m pps) = pps_primary_term pps"
  "pps_primary_term (resync_send_one pps) = pps_primary_term pps"
  "pps_primary_term (resync_ack_one sn pps) = pps_primary_term pps"
  "pps_primary_term (complete_primary_replica_sync pps) = pps_primary_term pps"
  by (simp_all add: start_primary_replica_sync_def resync_send_one_def resync_ack_one_def
                    complete_primary_replica_sync_def split: list.splits)

lemma bump_terms_under_block_pending:
  assumes "bump_terms_under_block new_term terms permits = Some (terms', permits')"
  shows "pts_pending terms' = new_term"
  using assms
  by (auto simp: bump_terms_under_block_def begin_primary_term_bump_def
                 apply_operation_primary_term_def
           split: option.splits if_splits)

lemma system_apply_steps_preserve_routing_promotion:
  "sys_routing (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_routing st"
  "sys_promotion (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_promotion st"
  "sys_promotion (system_apply_primary_write req pt st) = sys_promotion st"
  by (simp_all add: system_apply_replica_permit_def system_apply_primary_write_def Let_def
           split: prod.splits)

lemma system_step_routing_term_mono:
  assumes "system_step st st'"
  shows "srv_primary_term (sys_routing st) \<le> srv_primary_term (sys_routing st')"
  using assms
proof (cases rule: system_step.cases)
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis by (simp add: system_apply_steps_preserve_routing_promotion)
qed (simp_all add: system_set_cs_observer_def system_hand_over_primary_def
                   system_complete_relocation_handoff_def system_recover_from_store_def
                   system_restart_from_store_def
                   system_apply_primary_write_preserves_receipt_fields
                   fail_and_promote_term(1) fail_node_copies_term(1)
                   complete_primary_relocation_term)

lemma system_terms_ok_mono_routing:
  assumes ok: "system_terms_ok st"
    and r: "srv_primary_term (sys_routing st) \<le> srv_primary_term (sys_routing st')"
    and t: "pts_pending (sys_terms st') = pts_pending (sys_terms st)"
    and p: "map_option pps_primary_term (sys_promotion st') =
            map_option pps_primary_term (sys_promotion st)"
  shows "system_terms_ok st'"
proof -
  have "pps_primary_term pps' \<le> srv_primary_term (sys_routing st')"
    if "sys_promotion st' = Some pps'" for pps'
  proof -
    from p that obtain pps where pps: "sys_promotion st = Some pps"
      and eq: "pps_primary_term pps' = pps_primary_term pps"
      by (cases "sys_promotion st") auto
    from ok pps have "pps_primary_term pps \<le> srv_primary_term (sys_routing st)"
      by (simp add: system_terms_ok_def)
    with r eq show ?thesis by simp
  qed
  moreover have "pts_pending (sys_terms st') \<le> srv_primary_term (sys_routing st')"
    using ok r t by (simp add: system_terms_ok_def)
  ultimately show ?thesis by (simp add: system_terms_ok_def)
qed

lemma system_step_preserves_terms_ok:
  assumes inv: "system_terms_ok st"
    and step: "system_step st st'"
  shows "system_terms_ok st'"
proof -
  have mono: "srv_primary_term (sys_routing st) \<le> srv_primary_term (sys_routing st')"
    using step by (rule system_step_routing_term_mono)
  show ?thesis
    using step
  proof (cases rule: system_step.cases)
    case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
    then have "pts_pending terms' = pps_primary_term pps"
      using bump_terms_under_block_pending by blast
    then show ?thesis
      using sys_promotion_activate inv by (simp add: system_terms_ok_def)
  next
    case (sys_start_promotion aid)
    then show ?thesis
      using inv
      by (simp add: system_terms_ok_def system_hand_over_primary_def
                    primary_promotion_initial_def)
  next
    case (sys_relocation_complete_handoff rel source)
    then show ?thesis
      using inv by (simp add: system_terms_ok_def system_complete_relocation_handoff_def)
  next
    case (sys_recover_from_store aid)
    then show ?thesis
      by (simp add: system_terms_ok_def system_recover_from_store_def primary_terms_initial_def)
  next
    case (sys_restart_from_store aid locs)
    then show ?thesis
      by (simp add: system_terms_ok_def system_restart_from_store_def primary_terms_initial_def)
  next
    case (sys_crash_primary p)
    then show ?thesis
      using inv by (simp add: system_terms_ok_def)
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    then show ?thesis
      using inv
      by (simp add: system_terms_ok_def system_apply_replica_permit_preserves_terms
                    system_apply_steps_preserve_routing_promotion)
  qed (rule system_terms_ok_mono_routing[OF inv mono];
       simp add: system_set_cs_observer_def system_apply_primary_write_preserves_terms
                 system_apply_steps_preserve_routing_promotion)+
qed

lemma system_reachable_terms_ok:
  "system_reachable st \<Longrightarrow> system_terms_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_terms_ok_initial)
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_terms_ok by blast
qed

subsection \<open>Accepted-write history and OCC (M92, FIDELITY_GAPS A2)\<close>

text \<open>
  The primary writes with its operation primary term, which never decreases
  in a reachable state. Since the last crash or primary change, accepted
  seqnos are unique, a higher seqno never carries a lower term, and each id
  resolves (version map, else Lucene doc values) to its last accepted write,
  or, if no write to it was accepted, to the version the crash or the new
  primary restored.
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
  assumes step: "system_step st st'"
    and terms: "system_terms_ok st"
    and g: "system_guarantee_holds st"
  shows "pts_operation (sys_terms st) \<le> pts_operation (sys_terms st')"
  using step
proof (cases rule: system_step.cases)
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  then show ?thesis by (auto dest: bump_terms_under_block_operation_monotone)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis by (simp add: system_apply_replica_permit_preserves_terms)
next
  case (sys_recover_from_store aid)
  have "pts_operation (sys_terms st) \<le> pts_pending (sys_terms st)"
    using g by (simp add: system_guarantee_holds_def primary_terms_well_formed_def)
  also have "\<dots> \<le> srv_primary_term (sys_routing st)"
    using terms by (simp add: system_terms_ok_def)
  finally show ?thesis
    using sys_recover_from_store
    by (simp add: system_recover_from_store_def primary_terms_initial_def)
next
  case (sys_restart_from_store aid locs)
  have "pts_operation (sys_terms st) \<le> pts_pending (sys_terms st)"
    using g by (simp add: system_guarantee_holds_def primary_terms_well_formed_def)
  also have "\<dots> \<le> srv_primary_term (sys_routing st)"
    using terms by (simp add: system_terms_ok_def)
  finally show ?thesis
    using sys_restart_from_store
    by (simp add: system_restart_from_store_def primary_terms_initial_def)
qed (simp_all add: system_set_cs_observer_def system_apply_primary_write_preserves_terms
                   system_hand_over_primary_def system_complete_relocation_handoff_def)

lemma system_reachable_operation_term_monotone:
  "system_reachable st \<Longrightarrow> system_step st st' \<Longrightarrow>
   pts_operation (sys_terms st) \<le> pts_operation (sys_terms st')"
  using system_step_operation_term_monotone system_reachable_terms_ok system_reachable_guarantee
  by blast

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
  case (sys_crash_primary p)
  then show ?thesis
    by (simp add: system_occ_history_ok_def system_current_version_def
                  last_accepted_write_def
                  primary_current_version_def primary_engine_initial_def
                  resolve_doc_version_def lucene_version_of_def lvm_get_def
                  lvm_get_for_write_def lvm_initial_def version_lookup_empty_def
                  lucene_initial_def)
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
next
  case (sys_recover_from_store aid)
  then show ?thesis
    by (simp add: system_occ_history_ok_def system_current_version_def
                  system_recover_from_store_def last_accepted_write_def
                  primary_current_version_def primary_engine_initial_def
                  resolve_doc_version_def lucene_version_of_def lvm_get_def
                  lvm_get_for_write_def lvm_initial_def version_lookup_empty_def
                  lucene_initial_def)
next
  case (sys_restart_from_store aid locs)
  then show ?thesis
    by (simp add: system_occ_history_ok_def system_current_version_def
                  system_restart_from_store_def last_accepted_write_def
                  primary_current_version_def)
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
                                system_complete_relocation_handoff_def
                                system_recover_from_store_def
                                system_restart_from_store_def\<close>)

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
  case (sys_after_write_sync w awa loc)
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
                               system_complete_relocation_handoff_def
                               system_recover_from_store_def
                               system_restart_from_store_def\<close>)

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

lemma system_replication_ok_processed_mono:
  assumes inv: "system_replication_ok st"
    and ops': "sys_replications st' = sys_replications st"
    and acked': "sys_acked_writes st' = sys_acked_writes st"
    and retired': "sys_retired_allocations st' = sys_retired_allocations st"
    and in_sync': "rt_in_sync (sys_tracker st') = rt_in_sync (sys_tracker st)"
    and mono: "\<And>a w. copy_has_processed st a w \<Longrightarrow> copy_has_processed st' a w"
  shows "system_replication_ok st'"
proof -
  have ok': "replication_copies_ok st' w r" if "sys_replications st' w = Some r" for w r
  proof -
    from that ops' inv have ok: "replication_copies_ok st w r"
      by (simp add: system_replication_ok_def)
    have ret: "sys_retired_allocations st \<subseteq> sys_retired_allocations st'"
      using retired' by simp
    from ok mono ret show ?thesis by (rule replication_copies_ok_mono)
  qed
  with inv ops' acked' retired' in_sync' show ?thesis
    by (auto simp: system_replication_ok_def)
qed

subsection \<open>Replica translogs and after-write actions (M100, FIDELITY_GAPS A5)\<close>

text \<open>
  A copy's after-write record for a write belongs to the write's live
  operation, and the copy has processed the write's seqno. The write's op is
  in the copy's translog at the record's location, below the translog's next
  offset, and once a REQUEST record's sync has finished without failure that
  location is synced. A copy is recorded as replicated for a write only with a
  finished record (\<open>after_write_may_respond\<close>).
\<close>

definition replica_write_logged ::
  "replica_engine_state \<Rightarrow> write_receipt \<Rightarrow> after_write_action \<Rightarrow> bool"
  where
  "replica_write_logged e w awa \<longleftrightarrow>
     (\<exists>loc. awa_location awa = Some loc
        \<and> tl_ops (res_translog e) loc = Some (translog_op_of_replica_op (replica_op_of_receipt w))
        \<and> tl_offset loc < tl_next_offset (res_translog e)
        \<and> (awa_durability awa = Durability_request \<and> \<not> awa_sync_pending awa
             \<and> \<not> awa_sync_failed awa
           \<longrightarrow> translog_synced_covers (res_translog e) loc))"

definition system_replica_after_writes_ok :: "system_state \<Rightarrow> bool" where
  "system_replica_after_writes_ok st \<longleftrightarrow>
     (\<forall>aid w awa. sys_replica_after_writes st aid w = Some awa \<longrightarrow>
        w \<in> dom (sys_replications st)
        \<and> copy_has_processed st aid w
        \<and> replica_write_logged (sys_replicas st aid) w awa)
     \<and> (\<forall>w rop aid. sys_replications st w = Some rop \<longrightarrow>
          rop_copies rop aid = Some Copy_replicated \<longrightarrow>
          (\<exists>awa. sys_replica_after_writes st aid w = Some awa \<and> after_write_may_respond awa))"

lemma system_replica_after_writes_okD:
  assumes "system_replica_after_writes_ok st"
  shows "sys_replica_after_writes st aid w = Some awa \<Longrightarrow> w \<in> dom (sys_replications st)"
    and "sys_replica_after_writes st aid w = Some awa \<Longrightarrow> copy_has_processed st aid w"
    and "sys_replica_after_writes st aid w = Some awa \<Longrightarrow>
           replica_write_logged (sys_replicas st aid) w awa"
    and "sys_replications st w = Some rop \<Longrightarrow> rop_copies rop aid = Some Copy_replicated \<Longrightarrow>
           \<exists>awa. sys_replica_after_writes st aid w = Some awa \<and> after_write_may_respond awa"
  using assms unfolding system_replica_after_writes_ok_def by blast+

lemma system_replica_after_writes_okI:
  assumes "\<And>aid w awa. sys_replica_after_writes st aid w = Some awa \<Longrightarrow>
             w \<in> dom (sys_replications st) \<and> copy_has_processed st aid w
             \<and> replica_write_logged (sys_replicas st aid) w awa"
    and "\<And>w rop aid. sys_replications st w = Some rop \<Longrightarrow>
           rop_copies rop aid = Some Copy_replicated \<Longrightarrow>
           \<exists>awa. sys_replica_after_writes st aid w = Some awa \<and> after_write_may_respond awa"
  shows "system_replica_after_writes_ok st"
  using assms unfolding system_replica_after_writes_ok_def by blast

lemma system_replica_after_writes_initial:
  "system_replica_after_writes_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_replica_after_writes_ok_def system_initial_def)

text \<open>
  The record a copy's write step creates: the op sits at the record's location
  in the copy's new translog, below its next offset.
\<close>

lemma replica_write_after_write_logged:
  "replica_write_logged (snd (replica_apply_step (replica_op_of_receipt w) e)) w
     (replica_write_after_write w needs_refresh durability e)"
proof -
  let ?op = "replica_op_of_receipt w"
  let ?loc = "Translog_location (tl_generation (res_translog e)) (tl_next_offset (res_translog e)) 1"
  have origin: "\<not> origin_is_from_translog (ro_origin ?op)"
    by (simp add: replica_op_of_receipt_def origin_is_from_translog_def)
  have loc: "replica_translog_location ?op e = Some ?loc"
    using origin by (rule replica_translog_location_Some)
  show ?thesis
    using loc replica_apply_step_translog_fields[OF origin, of e]
    by (simp add: replica_write_logged_def replica_write_after_write_def after_write_initial_def
                  after_write_finish_core_def needs_request_sync_def)
qed

text \<open>
  Appending at the next offset leaves every entry below it in place, and keeps
  the synced frontier.
\<close>

lemma replica_write_keeps_logged:
  assumes "replica_write_logged e w0 awa"
  shows "replica_write_logged (snd (replica_apply_step (replica_op_of_receipt w) e)) w0 awa"
proof -
  let ?op = "replica_op_of_receipt w"
  have origin: "\<not> origin_is_from_translog (ro_origin ?op)"
    by (simp add: replica_op_of_receipt_def origin_is_from_translog_def)
  from assms obtain loc where loc: "awa_location awa = Some loc"
    and op: "tl_ops (res_translog e) loc =
               Some (translog_op_of_replica_op (replica_op_of_receipt w0))"
    and below: "tl_offset loc < tl_next_offset (res_translog e)"
    and synced: "awa_durability awa = Durability_request \<and> \<not> awa_sync_pending awa
                   \<and> \<not> awa_sync_failed awa
                 \<longrightarrow> translog_synced_covers (res_translog e) loc"
    by (auto simp: replica_write_logged_def)
  have ne: "loc \<noteq> Translog_location (tl_generation (res_translog e))
                     (tl_next_offset (res_translog e)) 1"
    using below by auto
  note fields = replica_apply_step_translog_fields[OF origin, of e]
  show ?thesis
    unfolding replica_write_logged_def
  proof (intro exI conjI impI)
    show "awa_location awa = Some loc" by (rule loc)
    show "tl_ops (res_translog (snd (replica_apply_step ?op e))) loc =
            Some (translog_op_of_replica_op (replica_op_of_receipt w0))"
      using fields(1) ne op by simp
    show "tl_offset loc < tl_next_offset (res_translog (snd (replica_apply_step ?op e)))"
      using fields(2) below by simp
    show "translog_synced_covers (res_translog (snd (replica_apply_step ?op e))) loc"
      if "awa_durability awa = Durability_request \<and> \<not> awa_sync_pending awa
            \<and> \<not> awa_sync_failed awa"
      using that synced fields(4) by (simp add: translog_synced_covers_def)
  qed
qed

lemma replica_write_logged_advance_msu [simp]:
  "replica_write_logged (replica_advance_msu msu e) w awa = replica_write_logged e w awa"
  by (simp add: replica_write_logged_def)

lemma replica_write_after_write_advance_msu [simp]:
  "replica_write_after_write w needs_refresh durability (replica_advance_msu msu e) =
     replica_write_after_write w needs_refresh durability e"
proof -
  have "res_translog (snd (replica_apply_step op (replica_advance_msu msu e))) =
          res_translog (snd (replica_apply_step op e))" for op
    by (simp add: replica_apply_step_translog replica_add_to_translog_def)
  then show ?thesis
    by (simp add: replica_write_after_write_def replica_translog_location_def)
qed

lemma replica_sync_keeps_logged:
  assumes "replica_write_logged e w0 awa"
  shows "replica_write_logged (replica_sync_translog loc' e) w0 awa"
  using assms
  by (auto simp: replica_write_logged_def intro: translog_sync_keeps_covers)

lemma replica_sync_logs_synced:
  assumes "replica_write_logged e w awa"
    and "awa_location awa = Some loc"
  shows "replica_write_logged (replica_sync_translog loc e) w (sync_after_write awa)"
proof -
  from assms obtain op where op: "tl_ops (res_translog e) loc = Some op"
    and logged: "replica_write_logged e w awa"
    by (auto simp: replica_write_logged_def)
  have covers: "translog_synced_covers (translog_sync_up_to loc (res_translog e)) loc"
    using op by (rule translog_sync_up_to_covers)
  show ?thesis
    using assms covers
    by (auto simp: replica_write_logged_def sync_after_write_def)
qed

lemma replica_write_logged_flags:
  assumes "replica_write_logged e w awa"
    and "awa_location awa' = awa_location awa"
    and "awa_durability awa' = awa_durability awa"
    and "awa_durability awa' = Durability_request \<and> \<not> awa_sync_pending awa'
           \<and> \<not> awa_sync_failed awa'
         \<longrightarrow> \<not> awa_sync_pending awa \<and> \<not> awa_sync_failed awa"
  shows "replica_write_logged e w awa'"
  using assms by (auto simp: replica_write_logged_def)

lemma system_replica_after_writes_update_record:
  assumes inv: "system_replica_after_writes_ok st"
    and awa: "sys_replica_after_writes st aid w = Some awa"
    and unfinished: "\<not> after_write_may_respond awa"
    and records': "sys_replica_after_writes st' =
                     (sys_replica_after_writes st)(aid :=
                       (sys_replica_after_writes st aid)(w \<mapsto> awa'))"
    and ops': "sys_replications st' = sys_replications st"
    and replicas': "sys_replicas st' = sys_replicas st"
    and logged: "replica_write_logged (sys_replicas st aid) w awa \<Longrightarrow>
                   replica_write_logged (sys_replicas st aid) w awa'"
  shows "system_replica_after_writes_ok st'"
proof (rule system_replica_after_writes_okI)
  fix a w0 awa0
  assume r: "sys_replica_after_writes st' a w0 = Some awa0"
  show "w0 \<in> dom (sys_replications st') \<and> copy_has_processed st' a w0
          \<and> replica_write_logged (sys_replicas st' a) w0 awa0"
  proof (cases "a = aid \<and> w0 = w")
    case True
    with r records' have awa0: "awa0 = awa'" by simp
    note old = system_replica_after_writes_okD(1-3)[OF inv awa]
    with True awa0 ops' replicas' logged[OF old(3)] show ?thesis
      by (simp add: copy_has_processed_def)
  next
    case False
    with r records' have old: "sys_replica_after_writes st a w0 = Some awa0"
      by (auto split: if_splits)
    with system_replica_after_writes_okD(1-3)[OF inv old] ops' replicas' show ?thesis
      by (simp add: copy_has_processed_def)
  qed
next
  fix w0 r a
  assume r: "sys_replications st' w0 = Some r" and c: "rop_copies r a = Some Copy_replicated"
  from r ops' have "sys_replications st w0 = Some r" by simp
  from system_replica_after_writes_okD(4)[OF inv this c] obtain awa0
    where awa0: "sys_replica_after_writes st a w0 = Some awa0" "after_write_may_respond awa0"
    by blast
  with awa unfinished have "a \<noteq> aid \<or> w0 \<noteq> w" by auto
  with awa0 records'
  show "\<exists>awa. sys_replica_after_writes st' a w0 = Some awa \<and> after_write_may_respond awa"
    by auto
qed

lemma system_replica_after_writes_engine_reset:
  assumes inv: "system_replica_after_writes_ok st"
    and wr: "system_write_receipts_ok st"
    and pp: "system_primary_processed_ok st"
    and records': "sys_replica_after_writes st' = sys_replica_after_writes st"
    and ops': "sys_replications st' = sys_replications st"
    and replicas': "sys_replicas st' = (sys_replicas st)(aid :=
                      replica_engine_of_primary (sys_primary st) gcp
                        (res_translog (sys_replicas st aid)))"
  shows "system_replica_after_writes_ok st'"
proof -
  note D = system_replica_after_writes_okD[OF inv]
  have processed: "copy_has_processed st' a w"
    if r: "sys_replica_after_writes st a w = Some awa" for a w awa
  proof (cases "a = aid")
    case True
    have "w \<in> sys_accepted_writes st"
      using D(1)[OF r] wr by (auto simp: system_write_receipts_ok_def)
    with pp have "lcp_has_processed (pes_lcp (sys_primary st)) (wr_seq_no w)"
      by (simp add: system_primary_processed_ok_def)
    with True replicas' show ?thesis
      by (simp add: copy_has_processed_def replica_engine_of_primary_def)
  next
    case False
    with D(2)[OF r] replicas' show ?thesis
      by (simp add: copy_has_processed_def)
  qed
  have translog: "res_translog (sys_replicas st' a) = res_translog (sys_replicas st a)" for a
    using replicas' by (simp add: replica_engine_of_primary_def)
  have logged: "replica_write_logged (sys_replicas st' a) w awa"
    if r: "sys_replica_after_writes st a w = Some awa" for a w awa
    using D(3)[OF r] translog by (simp add: replica_write_logged_def)
  show ?thesis
  proof (rule system_replica_after_writes_okI)
    fix a w awa
    assume "sys_replica_after_writes st' a w = Some awa"
    with records' have r: "sys_replica_after_writes st a w = Some awa" by simp
    with D(1)[OF r] ops' processed[OF r] logged[OF r]
    show "w \<in> dom (sys_replications st') \<and> copy_has_processed st' a w
            \<and> replica_write_logged (sys_replicas st' a) w awa"
      by simp
  next
    fix w rop a
    assume r: "sys_replications st' w = Some rop" and c: "rop_copies rop a = Some Copy_replicated"
    from r ops' have "sys_replications st w = Some rop" by simp
    from D(4)[OF this c] records'
    show "\<exists>awa. sys_replica_after_writes st' a w = Some awa \<and> after_write_may_respond awa"
      by simp
  qed
qed

lemma system_replica_after_writes_cong:
  assumes inv: "system_replica_after_writes_ok st"
    and "sys_replica_after_writes st' = sys_replica_after_writes st"
    and "sys_replications st' = sys_replications st"
    and "\<And>a. res_lcp (sys_replicas st' a) = res_lcp (sys_replicas st a)"
    and "\<And>a. res_translog (sys_replicas st' a) = res_translog (sys_replicas st a)"
  shows "system_replica_after_writes_ok st'"
  using assms
  by (simp add: system_replica_after_writes_ok_def copy_has_processed_def
                replica_write_logged_def)

lemma system_replica_after_writes_update_op:
  assumes inv: "system_replica_after_writes_ok st"
    and rop: "sys_replications st w = Some rop"
    and ops': "sys_replications st' = (sys_replications st)(w \<mapsto> rop')"
    and records': "sys_replica_after_writes st' = sys_replica_after_writes st"
    and replicas': "sys_replicas st' = sys_replicas st"
    and replicated: "\<And>a. rop_copies rop' a = Some Copy_replicated \<Longrightarrow>
                       rop_copies rop a = Some Copy_replicated
                       \<or> (\<exists>awa. sys_replica_after_writes st a w = Some awa
                              \<and> after_write_may_respond awa)"
  shows "system_replica_after_writes_ok st'"
proof (rule system_replica_after_writes_okI)
  fix a w0 awa
  assume "sys_replica_after_writes st' a w0 = Some awa"
  with records' have r: "sys_replica_after_writes st a w0 = Some awa" by simp
  note old = system_replica_after_writes_okD(1-3)[OF inv r]
  with rop ops' replicas'
  show "w0 \<in> dom (sys_replications st') \<and> copy_has_processed st' a w0
          \<and> replica_write_logged (sys_replicas st' a) w0 awa"
    by (auto simp: copy_has_processed_def)
next
  fix w0 r a
  assume r: "sys_replications st' w0 = Some r" and c: "rop_copies r a = Some Copy_replicated"
  show "\<exists>awa. sys_replica_after_writes st' a w0 = Some awa \<and> after_write_may_respond awa"
  proof (cases "w0 = w")
    case True
    with r ops' have "r = rop'" by simp
    with c replicated
    have "rop_copies rop a = Some Copy_replicated
          \<or> (\<exists>awa. sys_replica_after_writes st a w = Some awa \<and> after_write_may_respond awa)"
      by simp
    then show ?thesis
    proof
      assume "rop_copies rop a = Some Copy_replicated"
      from system_replica_after_writes_okD(4)[OF inv rop this] True records' show ?thesis
        by simp
    next
      assume "\<exists>awa. sys_replica_after_writes st a w = Some awa \<and> after_write_may_respond awa"
      with True records' show ?thesis by simp
    qed
  next
    case False
    with r ops' have "sys_replications st w0 = Some r" by simp
    from system_replica_after_writes_okD(4)[OF inv this c] records' show ?thesis by simp
  qed
qed

lemma system_step_preserves_replica_after_writes:
  assumes inv: "system_replica_after_writes_ok st"
    and wr: "system_write_receipts_ok st"
    and pp: "system_primary_processed_ok st"
    and step: "system_step st st'"
  shows "system_replica_after_writes_ok st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_mark_primary_applied w)
  let ?rop = "mark_primary_applied (system_replication_targets st)
                (system_unavailable_in_sync st)
                (sampled_replication_operation (pes_msu (sys_primary st)))"
  have st': "st' = st\<lparr>sys_replications := (sys_replications st)(w \<mapsto> ?rop)\<rparr>"
    using sys_mark_primary_applied by simp
  have fresh: "rop_copies ?rop a \<noteq> Some Copy_replicated" for a
    by (simp add: mark_primary_applied_fields)
  note D = system_replica_after_writes_okD[OF inv]
  show ?thesis
  proof (rule system_replica_after_writes_okI)
    fix a w0 awa
    assume "sys_replica_after_writes st' a w0 = Some awa"
    with st' have r0: "sys_replica_after_writes st a w0 = Some awa" by simp
    with D(1-3)[OF r0] st'
    show "w0 \<in> dom (sys_replications st') \<and> copy_has_processed st' a w0
            \<and> replica_write_logged (sys_replicas st' a) w0 awa"
      by (auto simp: copy_has_processed_def)
  next
    fix w0 r a
    assume r: "sys_replications st' w0 = Some r" and c: "rop_copies r a = Some Copy_replicated"
    have "w0 \<noteq> w"
    proof
      assume "w0 = w"
      with r st' have "r = ?rop" by simp
      with c fresh show False by simp
    qed
    with r st' have "sys_replications st w0 = Some r" by simp
    from D(4)[OF this c] st'
    show "\<exists>awa. sys_replica_after_writes st' a w0 = Some awa \<and> after_write_may_respond awa"
      by simp
  qed
next
  case (sys_replica_write w rop aid needs_refresh)
  let ?e = "replica_advance_msu (rop_msu rop) (sys_replicas st aid)"
  let ?e' = "snd (replica_apply_step (replica_op_of_receipt w) ?e)"
  let ?awa = "replica_write_after_write w needs_refresh (sys_durability st) ?e"
  have st': "st' = st\<lparr>sys_replicas := (sys_replicas st)(aid := ?e'),
                      sys_replica_after_writes := (sys_replica_after_writes st)(aid :=
                        (sys_replica_after_writes st aid)(w \<mapsto> ?awa))\<rparr>"
    and rop: "sys_replications st w = Some rop"
    and none: "sys_replica_after_writes st aid w = None"
    using sys_replica_write by simp_all
  have records: "sys_replica_after_writes st' a w0 = Some awa \<Longrightarrow>
                   (a = aid \<and> w0 = w \<and> awa = ?awa) \<or>
                   ((a \<noteq> aid \<or> w0 \<noteq> w) \<and> sys_replica_after_writes st a w0 = Some awa)"
    for a w0 awa
    using st' by (auto split: if_splits)
  have processed_new: "copy_has_processed st' aid w"
    using st' replica_apply_step_processes_op[of "replica_op_of_receipt w" ?e]
    by (simp add: copy_has_processed_def replica_op_of_receipt_def)
  have mono: "copy_has_processed st a w0 \<Longrightarrow> copy_has_processed st' a w0" for a w0
    using st' by (auto simp: copy_has_processed_def replica_apply_step_keeps_processed)
  note D = system_replica_after_writes_okD[OF inv]
  show ?thesis
  proof (rule system_replica_after_writes_okI)
    fix a w0 awa
    assume r: "sys_replica_after_writes st' a w0 = Some awa"
    show "w0 \<in> dom (sys_replications st') \<and> copy_has_processed st' a w0
            \<and> replica_write_logged (sys_replicas st' a) w0 awa"
    proof (cases "a = aid \<and> w0 = w")
      case True
      with r st' have "awa = ?awa" by simp
      with True rop st' processed_new show ?thesis
        using replica_write_after_write_logged[of w ?e needs_refresh "sys_durability st"]
        by auto
    next
      case False
      with records[OF r] have old: "sys_replica_after_writes st a w0 = Some awa" by auto
      have "replica_write_logged (replica_advance_msu (rop_msu rop) (sys_replicas st a)) w0 awa"
        using D(3)[OF old] by simp
      then show ?thesis
        using D(1-3)[OF old] st' mono[OF D(2)[OF old]]
              replica_write_keeps_logged[of "replica_advance_msu (rop_msu rop) (sys_replicas st a)"
                                            w0 awa w]
        by auto
    qed
  next
    fix w0 r a
    assume r: "sys_replications st' w0 = Some r" and c: "rop_copies r a = Some Copy_replicated"
    from r st' have "sys_replications st w0 = Some r" by simp
    from D(4)[OF this c] obtain awa where awa: "sys_replica_after_writes st a w0 = Some awa"
      "after_write_may_respond awa"
      by blast
    with none have "a \<noteq> aid \<or> w0 \<noteq> w" by auto
    with awa st'
    show "\<exists>awa. sys_replica_after_writes st' a w0 = Some awa \<and> after_write_may_respond awa"
      by auto
  qed
next
  case (sys_replica_after_write_sync aid w awa loc)
  let ?e = "sys_replicas st aid"
  have st': "st' = st\<lparr>sys_replicas := (sys_replicas st)(aid := replica_sync_translog loc ?e),
                      sys_replica_after_writes := (sys_replica_after_writes st)(aid :=
                        (sys_replica_after_writes st aid)(w \<mapsto> sync_after_write awa))\<rparr>"
    and awa: "sys_replica_after_writes st aid w = Some awa"
    and pending: "awa_sync_pending awa"
    and loc: "awa_location awa = Some loc"
    using sys_replica_after_write_sync by simp_all
  have processed: "copy_has_processed st' a w0 \<longleftrightarrow> copy_has_processed st a w0" for a w0
    using st' by (simp add: copy_has_processed_def)
  note D = system_replica_after_writes_okD[OF inv]
  show ?thesis
  proof (rule system_replica_after_writes_okI)
    fix a w0 awa0
    assume r: "sys_replica_after_writes st' a w0 = Some awa0"
    show "w0 \<in> dom (sys_replications st') \<and> copy_has_processed st' a w0
            \<and> replica_write_logged (sys_replicas st' a) w0 awa0"
    proof (cases "a = aid \<and> w0 = w")
      case True
      with r st' have awa0: "awa0 = sync_after_write awa" by simp
      show ?thesis
        using True awa0 st' processed D(1-2)[OF awa]
              replica_sync_logs_synced[OF D(3)[OF awa] loc]
        by auto
    next
      case False
      with r st' have old: "sys_replica_after_writes st a w0 = Some awa0"
        by (auto split: if_splits)
      show ?thesis
        using st' processed D(1-3)[OF old] replica_sync_keeps_logged[OF D(3)[OF old], of loc]
        by auto
    qed
  next
    fix w0 r a
    assume r: "sys_replications st' w0 = Some r" and c: "rop_copies r a = Some Copy_replicated"
    from r st' have "sys_replications st w0 = Some r" by simp
    from D(4)[OF this c] obtain awa0 where awa0: "sys_replica_after_writes st a w0 = Some awa0"
      "after_write_may_respond awa0"
      by blast
    have "a \<noteq> aid \<or> w0 \<noteq> w"
    proof (rule ccontr)
      assume "\<not> (a \<noteq> aid \<or> w0 \<noteq> w)"
      with awa awa0 have "after_write_may_respond awa" by auto
      with pending show False
        by (simp add: after_write_may_respond_def after_write_pending_count_def)
    qed
    with awa0 st'
    show "\<exists>awa. sys_replica_after_writes st' a w0 = Some awa \<and> after_write_may_respond awa"
      by auto
  qed
next
  case (sys_replica_translog_sync aid loc)
  have st': "st' = st\<lparr>sys_replicas := (sys_replicas st)(aid :=
                      replica_sync_translog loc (sys_replicas st aid))\<rparr>"
    using sys_replica_translog_sync by simp
  have processed: "copy_has_processed st' a w0 \<longleftrightarrow> copy_has_processed st a w0" for a w0
    using st' by (simp add: copy_has_processed_def)
  note D = system_replica_after_writes_okD[OF inv]
  show ?thesis
  proof (rule system_replica_after_writes_okI)
    fix a w0 awa0
    assume r: "sys_replica_after_writes st' a w0 = Some awa0"
    with st' have old: "sys_replica_after_writes st a w0 = Some awa0" by simp
    show "w0 \<in> dom (sys_replications st') \<and> copy_has_processed st' a w0
            \<and> replica_write_logged (sys_replicas st' a) w0 awa0"
      using st' processed D(1-3)[OF old] replica_sync_keeps_logged[OF D(3)[OF old], of loc]
      by auto
  next
    fix w0 r a
    assume r: "sys_replications st' w0 = Some r" and c: "rop_copies r a = Some Copy_replicated"
    from r st' have "sys_replications st w0 = Some r" by simp
    from D(4)[OF this c] st'
    show "\<exists>awa. sys_replica_after_writes st' a w0 = Some awa \<and> after_write_may_respond awa"
      by simp
  qed
next
  case (sys_replica_after_write_sync_fail aid w awa)
  have awa: "sys_replica_after_writes st aid w = Some awa"
    and pending: "awa_sync_pending awa"
    using sys_replica_after_write_sync_fail by simp_all
  have unfinished: "\<not> after_write_may_respond awa"
    using pending by (simp add: after_write_may_respond_def after_write_pending_count_def)
  show ?thesis
    using inv awa unfinished
  proof (rule system_replica_after_writes_update_record)
    show "replica_write_logged (sys_replicas st aid) w (sync_after_write_fail awa)"
      if "replica_write_logged (sys_replicas st aid) w awa"
      using that
      by (rule replica_write_logged_flags) (simp_all add: sync_after_write_fail_def)
  qed (use sys_replica_after_write_sync_fail in simp_all)
next
  case (sys_replica_after_write_refresh aid w awa)
  have awa: "sys_replica_after_writes st aid w = Some awa"
    and pending: "awa_refresh_pending awa"
    using sys_replica_after_write_refresh by simp_all
  have unfinished: "\<not> after_write_may_respond awa"
    using pending by (simp add: after_write_may_respond_def after_write_pending_count_def)
  show ?thesis
    using inv awa unfinished
  proof (rule system_replica_after_writes_update_record)
    show "replica_write_logged (sys_replicas st aid) w (after_write_finish_refresh awa)"
      if "replica_write_logged (sys_replicas st aid) w awa"
      using that
      by (rule replica_write_logged_flags) (simp_all add: after_write_finish_refresh_def)
  qed (use sys_replica_after_write_refresh in simp_all)
next
  case (sys_replica_after_write_refresh_fail aid w awa)
  have awa: "sys_replica_after_writes st aid w = Some awa"
    and pending: "awa_refresh_pending awa"
    using sys_replica_after_write_refresh_fail by simp_all
  have unfinished: "\<not> after_write_may_respond awa"
    using pending by (simp add: after_write_may_respond_def after_write_pending_count_def)
  show ?thesis
    using inv awa unfinished
  proof (rule system_replica_after_writes_update_record)
    show "replica_write_logged (sys_replicas st aid) w (after_write_fail_refresh awa)"
      if "replica_write_logged (sys_replicas st aid) w awa"
      using that
      by (rule replica_write_logged_flags) (simp_all add: after_write_fail_refresh_def)
  qed (use sys_replica_after_write_refresh_fail in simp_all)
next
  case (sys_replica_respond_success w rop aid awa rop')
  have rop: "sys_replications st w = Some rop"
    and awa: "sys_replica_after_writes st aid w = Some awa"
    and finished: "after_write_may_respond awa"
    and rec: "record_replica_response aid Replica_success rop = Some rop'"
    using sys_replica_respond_success by simp_all
  have others: "rop_copies rop' a = rop_copies rop a" if "a \<noteq> aid" for a
    using rec that by (auto simp: record_replica_response_Some)
  show ?thesis
    using inv rop
  proof (rule system_replica_after_writes_update_op)
    show "rop_copies rop a = Some Copy_replicated
          \<or> (\<exists>awa. sys_replica_after_writes st a w = Some awa \<and> after_write_may_respond awa)"
      if "rop_copies rop' a = Some Copy_replicated" for a
    proof (cases "a = aid")
      case True
      with awa finished show ?thesis by auto
    next
      case False
      with that others show ?thesis by simp
    qed
  qed (use sys_replica_respond_success in simp_all)
next
  case (sys_replication_record_failure w rop aid rop')
  then have rop: "sys_replications st w = Some rop"
    and rec: "record_replica_response aid Replica_failure rop = Some rop'"
    by simp_all
  have new: "rop_copies rop' aid = Some Copy_fail_shard_pending"
    using rec by (rule replica_failure_keeps_operation_alive(2))
  have others: "rop_copies rop' a = rop_copies rop a" if "a \<noteq> aid" for a
    using rec that by (auto simp: record_replica_response_Some)
  have repl: "rop_copies rop' a = Some Copy_replicated \<Longrightarrow>
                rop_copies rop a = Some Copy_replicated" for a
    using new others by (cases "a = aid") auto
  show ?thesis
    using inv rop
  proof (rule system_replica_after_writes_update_op)
    show "rop_copies rop a = Some Copy_replicated
          \<or> (\<exists>awa. sys_replica_after_writes st a w = Some awa \<and> after_write_may_respond awa)"
      if "rop_copies rop' a = Some Copy_replicated" for a
      using repl[OF that] by simp
  qed (use sys_replication_record_failure in simp_all)
next
  case (sys_replication_no_longer_primary w rop aid rop')
  then have rop: "sys_replications st w = Some rop"
    and nlp: "fail_no_longer_primary aid rop = Some rop'"
    by simp_all
  have new: "rop_copies rop' aid = Some Copy_no_longer_primary"
    using copy_steps_new_states(5)[OF nlp] by simp
  have others: "rop_copies rop' a = rop_copies rop a" if "a \<noteq> aid" for a
    using nlp that by (auto simp: fail_no_longer_primary_Some)
  have repl: "rop_copies rop' a = Some Copy_replicated \<Longrightarrow>
                rop_copies rop a = Some Copy_replicated" for a
    using new others by (cases "a = aid") auto
  show ?thesis
    using inv rop
  proof (rule system_replica_after_writes_update_op)
    show "rop_copies rop a = Some Copy_replicated
          \<or> (\<exists>awa. sys_replica_after_writes st a w = Some awa \<and> after_write_may_respond awa)"
      if "rop_copies rop' a = Some Copy_replicated" for a
      using repl[OF that] by simp
  qed (use sys_replication_no_longer_primary in simp_all)
next
  case (sys_replication_complete_mark_stale w rop aid rop')
  then have rop: "sys_replications st w = Some rop"
    and completed: "complete_mark_stale aid rop = Some rop'"
    by simp_all
  have new: "rop_copies rop' aid = Some Copy_removed"
    using completed by (rule copy_steps_new_states(4))
  have others: "rop_copies rop' a = rop_copies rop a" if "a \<noteq> aid" for a
    using completed that by (auto simp: complete_mark_stale_Some)
  have repl: "rop_copies rop' a = Some Copy_replicated \<Longrightarrow>
                rop_copies rop a = Some Copy_replicated" for a
    using new others by (cases "a = aid") auto
  show ?thesis
    using inv rop
  proof (rule system_replica_after_writes_update_op)
    show "rop_copies rop a = Some Copy_replicated
          \<or> (\<exists>awa. sys_replica_after_writes st a w = Some awa \<and> after_write_may_respond awa)"
      if "rop_copies rop' a = Some Copy_replicated" for a
      using repl[OF that] by simp
  qed (use sys_replication_complete_mark_stale in simp_all)
next
  case (sys_replication_complete_fail_shard w rop aid rop')
  then have rop: "sys_replications st w = Some rop"
    and completed: "complete_fail_shard aid rop = Some rop'"
    by simp_all
  have new: "rop_copies rop' aid = Some Copy_removed"
    using completed by (rule copy_steps_new_states(3))
  have others: "rop_copies rop' a = rop_copies rop a" if "a \<noteq> aid" for a
    using completed that by (auto simp: complete_fail_shard_Some)
  have repl: "rop_copies rop' a = Some Copy_replicated \<Longrightarrow>
                rop_copies rop a = Some Copy_replicated" for a
    using new others by (cases "a = aid") auto
  show ?thesis
    using inv rop
  proof (rule system_replica_after_writes_update_op)
    show "rop_copies rop a = Some Copy_replicated
          \<or> (\<exists>awa. sys_replica_after_writes st a w = Some awa \<and> after_write_may_respond awa)"
      if "rop_copies rop' a = Some Copy_replicated" for a
      using repl[OF that] by simp
  qed (use sys_replication_complete_fail_shard in simp_all)
next
  case (sys_recovery_initiate_tracking aid rr tracker')
  show ?thesis
    using inv wr pp
  proof (rule system_replica_after_writes_engine_reset)
    show "sys_replicas st' = (sys_replicas st)(aid :=
            replica_engine_of_primary (sys_primary st) (rt_global_checkpoint (sys_tracker st))
              (res_translog (sys_replicas st aid)))"
      using sys_recovery_initiate_tracking by simp
  qed (use sys_recovery_initiate_tracking in simp_all)
next
  case (sys_relocation_complete_handoff rel source)
  show ?thesis
    using inv wr pp
  proof (rule system_replica_after_writes_engine_reset)
    show "sys_replicas st' = (sys_replicas st)(source :=
            replica_engine_of_primary (sys_primary st) (rt_global_checkpoint (sys_tracker st))
              (res_translog (sys_replicas st source)))"
      using sys_relocation_complete_handoff by (simp add: system_complete_relocation_handoff_def)
  qed (use sys_relocation_complete_handoff in
        \<open>simp_all add: system_complete_relocation_handoff_def\<close>)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have st': "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  show ?thesis
    using inv
    by (rule system_replica_after_writes_cong)
       (simp_all add: st' system_apply_replica_permit_preserves_replication
                      system_apply_replica_permit_preserves_replica_after_writes
                      system_apply_replica_permit_keeps_replica_lcp
                      system_apply_replica_permit_keeps_replica_translog)
next
  case (sys_primary_write_locked req pt)
  then have st': "st' = system_apply_primary_write req pt st" by simp
  show ?thesis
    using inv
    by (rule system_replica_after_writes_cong)
       (simp_all add: st' system_apply_primary_write_preserves_replication
                      system_apply_primary_write_preserves_replica_after_writes
                      system_apply_primary_write_preserves_receipt_fields)
qed (use inv in \<open>simp_all add: system_replica_after_writes_ok_def copy_has_processed_def
                               replica_write_logged_def
                               system_set_cs_observer_def system_hand_over_primary_def
                               system_recover_from_store_def
                               system_restart_from_store_def\<close>)

lemma system_step_preserves_replication_ok:
  assumes inv: "system_replication_ok st"
    and wr: "system_write_receipts_ok st"
    and pp: "system_primary_processed_ok st"
    and raw: "system_replica_after_writes_ok st"
    and step: "system_step st st'"
  shows "system_replication_ok st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_mark_primary_applied w)
  let ?rop = "mark_primary_applied (system_replication_targets st)
                (system_unavailable_in_sync st)
                (sampled_replication_operation (pes_msu (sys_primary st)))"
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
  then have st': "st' = st\<lparr>sys_acked_writes := insert w (sys_acked_writes st),
                             sys_ack_history := insert w (sys_ack_history st)\<rparr>"
    and ack: "system_ack_ok st w" by simp_all
  from ack have "\<exists>rop. sys_replications st w = Some rop \<and> replication_may_ack rop"
    by (rule system_ack_ok_operation)
  with inv st' show ?thesis
    by (auto simp: system_replication_ok_def replication_copies_ok_def
                   copy_has_processed_def)
next
  case (sys_replica_write w rop aid needs_refresh)
  show ?thesis
    using inv
  proof (rule system_replication_ok_processed_mono)
    show "copy_has_processed st' a w0" if "copy_has_processed st a w0" for a w0
      using that sys_replica_write
      by (auto simp: copy_has_processed_def replica_apply_step_keeps_processed)
  qed (use sys_replica_write in simp_all)
next
  case (sys_replica_after_write_sync aid w awa loc)
  show ?thesis
    using inv
  proof (rule system_replication_ok_processed_mono)
    show "copy_has_processed st' a w0" if "copy_has_processed st a w0" for a w0
      using that sys_replica_after_write_sync by (auto simp: copy_has_processed_def)
  qed (use sys_replica_after_write_sync in simp_all)
next
  case (sys_replica_respond_success w rop aid awa rop')
  have st': "st' = st\<lparr>sys_replications := (sys_replications st)(w \<mapsto> rop')\<rparr>"
    and rop: "sys_replications st w = Some rop"
    and awa: "sys_replica_after_writes st aid w = Some awa"
    and rec: "record_replica_response aid Replica_success rop = Some rop'"
    using sys_replica_respond_success by simp_all
  have mono: "copy_has_processed st a w0 \<Longrightarrow> copy_has_processed st' a w0" for a w0
    using st' by (simp add: copy_has_processed_def)
  have processed: "copy_has_processed st' aid w"
    using system_replica_after_writes_okD(2)[OF raw awa] st'
    by (simp add: copy_has_processed_def)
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
  then have st': "st' = st\<lparr>sys_tracker := tracker'\<rparr>"
    and "rt_in_sync tracker' = insert primary_aid (rt_in_sync (sys_tracker st))"
    and "primary_aid \<notin> sys_retired_allocations st"
    using activate_primary_in_sync by simp_all
  then have "rt_in_sync tracker' \<subseteq> rt_in_sync (sys_tracker st) \<union> {primary_aid}"
    and "{primary_aid} \<inter> sys_retired_allocations st = {}" by auto
  with inv have "system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
    by (rule system_replication_ok_tracker_update)
  then show ?thesis unfolding st' .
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
  case (sys_recovery_initiate_tracking aid rr tracker')
  then have st': "st' = st\<lparr>sys_tracker := tracker',
                     sys_replicas := (sys_replicas st)(aid :=
                       replica_engine_of_primary (sys_primary st)
                         (rt_global_checkpoint (sys_tracker st))
                         (res_translog (sys_replicas st aid))),
                     sys_stores := (sys_stores st)(aid :=
                       (primary_commit (sys_primary st))\<lparr>
                         db_translog := translog_durable (res_translog (sys_replicas st aid))\<rparr>),
                     sys_recoveries := (sys_recoveries st)(aid \<mapsto>
                       rr\<lparr>prc_phase := Recovery_tracked\<rparr>),
                     sys_own_stores := sys_own_stores st - {aid},
                     sys_line_copies := insert aid (sys_line_copies st)\<rparr>"
    and it: "initiate_tracking aid (sys_tracker st) = Some tracker'"
    by simp_all
  have accepted: "w \<in> sys_accepted_writes st" if "sys_replications st w = Some rop" for w rop
    using wr that by (auto simp: system_write_receipts_ok_def)
  have processed: "lcp_has_processed (pes_lcp (sys_primary st)) (wr_seq_no w)"
    if "w \<in> sys_accepted_writes st" for w
    using pp that by (simp add: system_primary_processed_ok_def)
  have ok': "replication_copies_ok st' w rop" if r: "sys_replications st' w = Some rop" for w rop
  proof -
    from r st' have r0: "sys_replications st w = Some rop" by simp
    with inv have ok: "replication_copies_ok st w rop"
      by (simp add: system_replication_ok_def)
    have "copy_has_processed st' a w" if "rop_copies rop a = Some Copy_replicated" for a
    proof (cases "a = aid")
      case True
      then show ?thesis
        using processed[OF accepted[OF r0]] st'
        by (simp add: copy_has_processed_def replica_engine_of_primary_def)
    next
      case False
      then show ?thesis
        using ok that st'
        by (simp add: replication_copies_ok_def copy_has_processed_def)
    qed
    with ok st' show ?thesis
      by (simp add: replication_copies_ok_def)
  qed
  have acked': "\<forall>w \<in> sys_acked_writes st'.
                  \<exists>rop. sys_replications st' w = Some rop \<and> replication_may_ack rop"
    using inv st' by (simp add: system_replication_ok_def)
  have retired': "sys_retired_allocations st' \<inter> rt_in_sync (sys_tracker st') = {}"
    using inv st' initiate_tracking_in_sync[OF it] by (simp add: system_replication_ok_def)
  from ok' acked' retired' show ?thesis
    by (simp add: system_replication_ok_def)
next
  case (sys_recovery_mark_in_sync aid rr tracker' waiting)
  then have st': "st' = st\<lparr>sys_tracker := tracker',
                     sys_recoveries := (sys_recoveries st)(aid \<mapsto>
                       rr\<lparr>prc_phase := Recovery_marking\<rparr>)\<rparr>"
    and bm: "begin_mark_allocation_in_sync aid
               (lcp_processed_checkpoint (res_lcp (sys_replicas st aid))) (sys_tracker st) =
               Some (tracker', waiting)"
    and fresh: "aid \<notin> sys_retired_allocations st"
    by simp_all
  from bm have "rt_in_sync tracker' \<subseteq> rt_in_sync (sys_tracker st) \<union> {aid}"
    using begin_mark_sets(2) by auto
  moreover from fresh have "{aid} \<inter> sys_retired_allocations st = {}" by auto
  ultimately have "system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
    by (rule system_replication_ok_tracker_update[OF inv])
  moreover have "system_replication_ok st' =
                   system_replication_ok (st\<lparr>sys_tracker := tracker'\<rparr>)"
    unfolding st' by (rule system_replication_ok_cong) simp_all
  ultimately show ?thesis by simp
next
  case (sys_recovery_fail aid rr)
  let ?t = "interrupt_pending_in_sync_wait aid (sys_tracker st)"
  from sys_recovery_fail have st': "st' = st\<lparr>sys_recoveries := (sys_recoveries st)(aid \<mapsto>
                       rr\<lparr>prc_failed := True\<rparr>), sys_tracker := ?t\<rparr>"
    by simp
  have "rt_in_sync ?t \<subseteq> rt_in_sync (sys_tracker st) \<union> {}"
    by (simp add: interrupt_sets)
  then have "system_replication_ok (st\<lparr>sys_tracker := ?t\<rparr>)"
    by (rule system_replication_ok_tracker_update[OF inv]) simp
  moreover have "system_replication_ok st' = system_replication_ok (st\<lparr>sys_tracker := ?t\<rparr>)"
    unfolding st' by (rule system_replication_ok_cong) simp_all
  ultimately show ?thesis by simp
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
  case (sys_tracker_update_from_master version tracker')
  then have st': "st' = st\<lparr>sys_tracker := tracker'\<rparr>" by simp
  from sys_tracker_update_from_master
  have "rt_in_sync tracker' \<subseteq>
          rt_in_sync (sys_tracker st) \<union> rt_in_sync (srv_tracker (sys_routing st))"
    and "rt_in_sync (srv_tracker (sys_routing st)) \<inter> sys_retired_allocations st = {}"
    using update_from_master_in_sync_subset by simp_all
  with inv show ?thesis
    unfolding st' by (rule system_replication_ok_tracker_update)
next
  case (sys_recover_from_store aid)
  then show ?thesis
    by (simp add: system_replication_ok_def system_recover_from_store_def
                  replication_tracker_initial_def)
next
  case (sys_restart_from_store aid locs)
  then show ?thesis
    by (simp add: system_replication_ok_def system_restart_from_store_def
                  replication_tracker_initial_def)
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
next
  case (sys_crash_primary p)
  then show ?thesis
    by (simp add: system_replication_ok_def replication_tracker_initial_def)
qed (use inv in \<open>simp_all add: system_replication_ok_def replication_copies_ok_def
                               copy_has_processed_def system_set_cs_observer_def\<close>)

lemma system_reachable_replica_after_writes_ok:
  "system_reachable st \<Longrightarrow> system_replica_after_writes_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_replica_after_writes_initial)
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_replica_after_writes system_reachable_write_receipts_ok
          system_reachable_primary_processed_ok
    by blast
qed

lemma system_reachable_replica_after_write_live:
  assumes "system_reachable st"
    and "sys_replica_after_writes st aid w = Some awa"
  shows "w \<in> dom (sys_replications st)"
  using system_replica_after_writes_okD(1)[OF system_reachable_replica_after_writes_ok[OF assms(1)]
          assms(2)] .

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
          system_reachable_primary_processed_ok system_reachable_replica_after_writes_ok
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
  M100 (FIDELITY_GAPS A5): a copy's write is durable on that copy when its
  operation is in the copy's translog at a location the translog has synced.
\<close>

definition replica_holds_durably :: "replica_engine_state \<Rightarrow> replica_operation \<Rightarrow> bool" where
  "replica_holds_durably e op \<longleftrightarrow>
     (\<exists>loc. tl_ops (res_translog e) loc = Some (translog_op_of_replica_op op)
        \<and> translog_synced_covers (res_translog e) loc)"

text \<open>
  The A5 invariant, under reachability alone: every copy the acked write's
  operation targeted either finished its own after-write action for the
  write, or was removed from the in-sync set and stays out of it. Under
  REQUEST durability a finished action means the copy's translog holds the
  write's operation at a synced location. Under ASYNC the copy may answer
  before its translog syncs, as in Java.
\<close>

theorem acked_write_durable_on_replicas:
  assumes "system_reachable st"
    and "w \<in> sys_acked_writes st"
  shows "\<exists>rop. sys_replications st w = Some rop \<and> replication_may_ack rop
           \<and> (\<forall>aid \<in> rop_targets rop.
                (\<exists>awa. sys_replica_after_writes st aid w = Some awa
                   \<and> after_write_may_respond awa
                   \<and> (awa_durability awa = Durability_request \<longrightarrow>
                        replica_holds_durably (sys_replicas st aid) (replica_op_of_receipt w)))
                \<or> (aid \<in> sys_retired_allocations st \<and> aid \<notin> rt_in_sync (sys_tracker st)))"
proof -
  have inv: "system_replication_ok st"
    using assms(1) by (rule system_reachable_replication_ok)
  have raw: "system_replica_after_writes_ok st"
    using assms(1) by (rule system_reachable_replica_after_writes_ok)
  from inv obtain rop where rop: "sys_replications st w = Some rop"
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
  have replicated:
    "\<exists>awa. sys_replica_after_writes st aid w = Some awa
       \<and> after_write_may_respond awa
       \<and> (awa_durability awa = Durability_request \<longrightarrow>
            replica_holds_durably (sys_replicas st aid) (replica_op_of_receipt w))"
    if "rop_copies rop aid = Some Copy_replicated" for aid
  proof -
    from system_replica_after_writes_okD(4)[OF raw rop that] obtain awa
      where awa: "sys_replica_after_writes st aid w = Some awa"
        and finished: "after_write_may_respond awa"
      by blast
    from system_replica_after_writes_okD(3)[OF raw awa]
    obtain loc where
      op: "tl_ops (res_translog (sys_replicas st aid)) loc =
             Some (translog_op_of_replica_op (replica_op_of_receipt w))"
      and synced: "awa_durability awa = Durability_request \<and> \<not> awa_sync_pending awa
                     \<and> \<not> awa_sync_failed awa
                   \<longrightarrow> translog_synced_covers (res_translog (sys_replicas st aid)) loc"
      by (auto simp: replica_write_logged_def)
    have "\<not> awa_sync_pending awa" "\<not> awa_sync_failed awa"
      using finished by (simp_all add: after_write_may_respond_def after_write_pending_count_def
                              split: if_splits)
    with awa finished op synced show ?thesis
      by (auto simp: replica_holds_durably_def)
  qed
  have targets: "\<forall>aid \<in> rop_targets rop.
                   (\<exists>awa. sys_replica_after_writes st aid w = Some awa
                      \<and> after_write_may_respond awa
                      \<and> (awa_durability awa = Durability_request \<longrightarrow>
                           replica_holds_durably (sys_replicas st aid) (replica_op_of_receipt w)))
                   \<or> (aid \<in> sys_retired_allocations st \<and> aid \<notin> rt_in_sync (sys_tracker st))"
    using replication_may_ack_resolved(1)[OF ack wf] removed replicated by blast
  from rop ack targets show ?thesis by blast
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
                 (system_unavailable_in_sync st)
                 (sampled_replication_operation (pes_msu (sys_primary st)))"
    and "w \<in> sys_accepted_writes st"
proof -
  have "rop = mark_primary_applied (system_replication_targets st)
                (system_unavailable_in_sync st)
                (sampled_replication_operation (pes_msu (sys_primary st)))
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
                                     system_recover_from_store_def
                                     system_restart_from_store_def
                               split: if_splits\<close>)
  then show "rop = mark_primary_applied (system_replication_targets st)
                     (system_unavailable_in_sync st)
                     (sampled_replication_operation (pes_msu (sys_primary st)))"
    and "w \<in> sys_accepted_writes st" by simp_all
qed

text \<open>
  M96: the targets are the tracked copies with a routing entry and the
  unavailable copies are the in-sync ones without
  (\<^verbatim>\<open>ReplicationGroup.java:47-73\<close>). In a reachable state every in-sync copy
  other than the acting primary is in the group.
\<close>

corollary system_step_new_replication_group:
  assumes "system_step st st'"
    and "sys_replications st w = None"
    and "sys_replications st' w = Some rop"
  shows "rop_targets rop =
           rt_tracked (sys_tracker st) \<inter> srv_assigned (sys_routing st)
           - set_option (sys_primary_aid st)"
    and "rop_unavailable rop =
           rt_in_sync (sys_tracker st) - srv_assigned (sys_routing st)
           - set_option (sys_primary_aid st)"
    and "replication_may_ack rop \<longleftrightarrow> rop_targets rop \<union> rop_unavailable rop = {}"
    and "system_reachable st \<Longrightarrow>
           rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st)
             \<subseteq> rop_targets rop \<union> rop_unavailable rop"
proof -
  have rop: "rop = mark_primary_applied (system_replication_targets st)
                     (system_unavailable_in_sync st)
                     (sampled_replication_operation (pes_msu (sys_primary st)))"
    using assms by (rule system_step_creates_replication(1))
  show "rop_targets rop =
          rt_tracked (sys_tracker st) \<inter> srv_assigned (sys_routing st)
          - set_option (sys_primary_aid st)"
    by (simp add: rop mark_primary_applied_fields system_replication_targets_def)
  show "rop_unavailable rop =
          rt_in_sync (sys_tracker st) - srv_assigned (sys_routing st)
          - set_option (sys_primary_aid st)"
    by (auto simp: rop mark_primary_applied_fields system_replication_targets_def
                   system_unavailable_in_sync_def)
  show "replication_may_ack rop \<longleftrightarrow> rop_targets rop \<union> rop_unavailable rop = {}"
    by (simp add: rop mark_primary_applied_may_ack_iff mark_primary_applied_group
                  replication_operation_initial_def)
  show "rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st)
          \<subseteq> rop_targets rop \<union> rop_unavailable rop"
    if "system_reachable st"
  proof -
    from that have "system_tracking_ok st" by (rule system_reachable_tracking_ok)
    then show ?thesis
      by (auto simp: rop mark_primary_applied_group system_replication_targets_def
                     system_unavailable_in_sync_def system_tracking_ok_def
                     tracker_tracking_ok_def)
  qed
qed

text \<open>
  Right after the primary op completes, a write whose group still holds any
  in-sync copy cannot be acked: no copy has been contacted yet.
\<close>

corollary no_ack_right_after_mark_primary:
  assumes "system_reachable st"
    and "system_step st st'"
    and "sys_replications st w = None"
    and "sys_replications st' w = Some rop"
    and "rt_in_sync (sys_tracker st) - set_option (sys_primary_aid st) \<noteq> {}"
  shows "\<not> system_ack_ok st' w"
proof
  assume "system_ack_ok st' w"
  then have "replication_may_ack rop"
    using assms(4) by (simp add: system_ack_ok_def)
  with system_step_new_replication_group(3,4)[OF assms(2-4)] assms(1,5) show False
    by blast
qed

lemma system_step_keeps_replication_group:
  assumes step: "system_step st st'"
    and old: "sys_replications st w = Some rop"
    and new: "sys_replications st' w = Some rop'"
  shows "rop_targets rop' = rop_targets rop \<and> rop_unavailable rop' = rop_unavailable rop"
  using step
proof (cases rule: system_step.cases)
  case (sys_replica_respond_success w0 rop0 aid awa rop0')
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
                                 system_recover_from_store_def
                                 system_restart_from_store_def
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
                                     system_complete_relocation_handoff_def
                                     system_recover_from_store_def
                                     system_restart_from_store_def\<close>)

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
  case (sys_relocation_block_operations source target rr permits')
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
  case (sys_recovery_initiate_tracking aid rr tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    "rt_handoff_in_progress tracker' = rt_handoff_in_progress (sys_tracker st)"
    using initiate_tracking_keeps(5,6) by blast+
  with inv sys_recovery_initiate_tracking show ?thesis
    by (simp add: system_relocation_ok_def)
next
  case (sys_recovery_mark_in_sync aid rr tracker' waiting)
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    "rt_handoff_in_progress tracker' = rt_handoff_in_progress (sys_tracker st)"
    using begin_mark_keeps_flags by blast+
  with inv sys_recovery_mark_in_sync show ?thesis
    by (simp add: system_relocation_ok_def)
next
  case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    "rt_handoff_in_progress tracker' = rt_handoff_in_progress (sys_tracker st)"
    using notify_keeps_flags by blast+
  with inv sys_tracker_lcp_may_notify show ?thesis
    by (simp add: system_relocation_ok_def)
next
  case (sys_tracker_update_from_master version tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)
             \<and> rt_handoff_in_progress tracker' = rt_handoff_in_progress (sys_tracker st)"
    using update_from_master_keeps_flags by blast
  with inv sys_tracker_update_from_master show ?thesis
    by (simp add: system_relocation_ok_def)
qed (use inv in \<open>simp_all add: system_relocation_ok_def system_set_cs_observer_def
                               system_hand_over_primary_def tracker_as_replica_def
                               system_apply_primary_write_preserves_tracker
                               system_apply_primary_write_preserves_permits
                               interrupt_keeps_flags remove_in_sync_def
                               system_recover_from_store_def system_restart_from_store_def
                               replication_tracker_initial_def\<close>)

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
                               system_complete_relocation_handoff_def
                               system_recover_from_store_def
                               system_restart_from_store_def\<close>)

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

subsection \<open>Peer recovery (M96, FIDELITY_GAPS A4)\<close>

text \<open>
  Every allocation id the system refers to was assigned by the master, so the
  fresh id of a new copy (\<^verbatim>\<open>AllocationId.newInitializing\<close>) is unknown to the
  tracker, the routing, the recoveries and the relocation.
\<close>

definition system_allocation_ids :: "system_state \<Rightarrow> allocation_id set" where
  "system_allocation_ids st =
     known_allocation_ids (sys_tracker st) \<union> routing_ids (sys_routing st)
     \<union> set_option (sys_primary_aid st) \<union> dom (sys_recoveries st)
     \<union> rel_target ` set_option (sys_relocation st) \<union> sys_peer_allocations st"

definition system_used_ok :: "system_state \<Rightarrow> bool" where
  "system_used_ok st \<longleftrightarrow> system_allocation_ids st \<subseteq> sys_used_allocations st"

text \<open>
  The copies some part of the system treats as in-sync: in-sync or pending in
  the acting primary's tracker, in-sync in the master's routing or its
  primary, the acting primary, and the target of a relocation in progress.
\<close>

definition system_in_sync_ids :: "system_state \<Rightarrow> allocation_id set" where
  "system_in_sync_ids st =
     rt_in_sync (sys_tracker st) \<union> rt_pending_in_sync (sys_tracker st)
     \<union> routing_in_sync_ids (sys_routing st)
     \<union> set_option (sys_primary_aid st) \<union> rel_target ` set_option (sys_relocation st)"

lemma system_in_sync_ids_subset: "system_in_sync_ids st \<subseteq> system_allocation_ids st"
  using routing_in_sync_ids_subset[of "sys_routing st"]
  by (auto simp: system_in_sync_ids_def system_allocation_ids_def known_allocation_ids_def)

lemma system_used_ok_fresh:
  assumes "system_used_ok st" and "aid \<notin> sys_used_allocations st"
  shows "aid \<notin> system_allocation_ids st" and "aid \<notin> system_in_sync_ids st"
  using assms system_in_sync_ids_subset[of st] by (auto simp: system_used_ok_def)

text \<open>
  A4: a copy the master allocated as a replica or as a relocation target is
  treated as in-sync anywhere only once its own recovery has asked the acting
  primary to mark it in-sync (\<^verbatim>\<open>RecoverySourceHandler.java:1189-1201\<close>).
\<close>

definition system_peer_recovery_ok :: "system_state \<Rightarrow> bool" where
  "system_peer_recovery_ok st \<longleftrightarrow>
     (\<forall>aid \<in> sys_peer_allocations st \<inter> system_in_sync_ids st.
        \<exists>rr. sys_recoveries st aid = Some rr \<and> recovery_marked rr)"

lemma system_peer_recovery_initial:
  "system_used_ok (system_initial required initial_gcp term initial_cs)"
  "system_peer_recovery_ok (system_initial required initial_gcp term initial_cs)"
  by (simp_all add: system_used_ok_def system_peer_recovery_ok_def system_allocation_ids_def
                    system_in_sync_ids_def system_initial_def replication_tracker_initial_def
                    known_allocation_ids_def routing_ids_def routing_in_sync_ids_def
                    shard_routing_initial_def)

lemma system_apply_primary_write_preserves_allocation_fields:
  "sys_routing (system_apply_primary_write req pt st) = sys_routing st"
  "sys_primary_aid (system_apply_primary_write req pt st) = sys_primary_aid st"
  "sys_recoveries (system_apply_primary_write req pt st) = sys_recoveries st"
  "sys_used_allocations (system_apply_primary_write req pt st) = sys_used_allocations st"
  "sys_peer_allocations (system_apply_primary_write req pt st) = sys_peer_allocations st"
  by (simp_all add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_apply_replica_permit_preserves_allocation_fields:
  "sys_routing (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_routing st"
  "sys_primary_aid (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_primary_aid st"
  "sys_relocation (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_relocation st"
  "sys_used_allocations (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_used_allocations st"
  "sys_peer_allocations (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_peer_allocations st"
  by (simp_all add: system_apply_replica_permit_def Let_def split: prod.splits)

text \<open>
  A step keeps both invariants if the ids it adds anywhere (\<open>N\<close>) are recorded
  as used, the peer allocations it adds (\<open>P\<close>) are not treated as in-sync, every
  copy it starts treating as in-sync (\<open>M\<close>) has a marked recovery if it is a
  peer allocation, and no recovery stops being marked.
\<close>

lemma system_peer_recovery_step_intro:
  assumes used: "system_used_ok st"
    and peer: "system_peer_recovery_ok st"
    and ids: "system_allocation_ids st' \<subseteq> system_allocation_ids st \<union> N"
    and used': "sys_used_allocations st \<union> N \<subseteq> sys_used_allocations st'"
    and peers: "sys_peer_allocations st' \<subseteq> sys_peer_allocations st \<union> P"
    and fresh: "P \<inter> system_in_sync_ids st' = {}"
    and in_sync: "system_in_sync_ids st' \<subseteq> system_in_sync_ids st \<union> M"
    and new_marked: "\<And>aid. aid \<in> M \<Longrightarrow> aid \<in> sys_peer_allocations st \<Longrightarrow>
                       \<exists>rr. sys_recoveries st' aid = Some rr \<and> recovery_marked rr"
    and mono: "\<And>aid rr. sys_recoveries st aid = Some rr \<Longrightarrow> recovery_marked rr \<Longrightarrow>
                 \<exists>rr'. sys_recoveries st' aid = Some rr' \<and> recovery_marked rr'"
  shows "system_used_ok st' \<and> system_peer_recovery_ok st'"
proof
  show "system_used_ok st'"
    using used ids used' by (auto simp: system_used_ok_def)
  show "system_peer_recovery_ok st'"
    unfolding system_peer_recovery_ok_def
  proof
    fix aid
    assume a: "aid \<in> sys_peer_allocations st' \<inter> system_in_sync_ids st'"
    with peers fresh have pa: "aid \<in> sys_peer_allocations st" by blast
    from a in_sync have "aid \<in> system_in_sync_ids st \<or> aid \<in> M" by blast
    then show "\<exists>rr. sys_recoveries st' aid = Some rr \<and> recovery_marked rr"
    proof
      assume "aid \<in> system_in_sync_ids st"
      with pa peer obtain rr where "sys_recoveries st aid = Some rr" "recovery_marked rr"
        by (auto simp: system_peer_recovery_ok_def)
      then show ?thesis by (rule mono)
    next
      assume "aid \<in> M"
      then show ?thesis using pa by (rule new_marked)
    qed
  qed
qed

lemma system_step_preserves_peer_recovery:
  assumes used: "system_used_ok st"
    and peer: "system_peer_recovery_ok st"
    and step: "system_step st st'"
  shows "system_used_ok st' \<and> system_peer_recovery_ok st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_master_initialize_replica p aid)
  then have fr: "aid \<notin> system_in_sync_ids st"
    using used by (simp add: system_used_ok_fresh)
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{aid}" and P = "{aid}" and M = "{}"])
       (use sys_master_initialize_replica fr in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_recovery_start aid source)
  then have k: "aid \<in> known_allocation_ids (sys_tracker st)"
    by (auto simp: known_allocation_ids_def)
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_recovery_start k in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_recovery_initiate_tracking aid rr tracker')
  then have it: "initiate_tracking aid (sys_tracker st) = Some tracker'" by simp
  note s = initiate_tracking_sets[OF it]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_recovery_initiate_tracking s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def recovery_marked_def\<close>)
next
  case (sys_recovery_mark_in_sync aid rr tracker' waiting)
  then have bm: "begin_mark_allocation_in_sync aid
                   (lcp_processed_checkpoint (res_lcp (sys_replicas st aid))) (sys_tracker st) =
                   Some (tracker', waiting)" by simp
  note s = begin_mark_sets[OF bm]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{aid}"])
       (use sys_recovery_mark_in_sync s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_recovery_finalize aid rr)
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_recovery_finalize in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_recovery_done aid rr)
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_recovery_done in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_recovery_fail aid rr)
  note s = interrupt_sets[of aid "sys_tracker st"]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_recovery_fail s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_master_start_replica aid rr)
  then have "aid \<in> srv_assigned (sys_routing st)"
    by (simp add: system_initializing_copies_def)
  note s = start_replica_ids[OF this]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{aid}"])
       (use sys_master_start_replica s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def recovery_marked_def\<close>)
next
  case (sys_start_promotion aid)
  note s = tracker_as_replica_sets[of "res_global_checkpoint (sys_replicas st aid)"
             "sys_tracker st"]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_start_promotion s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def
                      system_hand_over_primary_def routing_ids_def routing_in_sync_ids_def\<close>)
next
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  then have act: "activate_primary_mode aid (lcp_processed_checkpoint (pes_lcp (sys_primary st)))
                    (sys_tracker st) = Some tracker1"
    and nt: "update_local_checkpoint_may_notify aid
               (lcp_processed_checkpoint (fill_seq_no_gaps_lcp (pes_lcp (sys_primary st))))
               tracker1 = Some tracker'" by simp_all
  note s1 = activate_primary_sets[OF act] and s2 = notify_sets[OF nt]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_promotion_activate s1 s2 in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_master_start_relocation source target)
  then have fr: "target \<notin> system_in_sync_ids st"
    using used by (simp add: system_used_ok_fresh)
  note s = start_primary_relocation_ids[of target "sys_routing st"]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{target}" and P = "{target}" and M = "{}"])
       (use sys_master_start_relocation fr s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_relocation_block_operations source target rr permits')
  then have tr: "target \<in> routing_ids (sys_routing st)"
    by (simp add: routing_ids_def)
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{target}"])
       (use sys_relocation_block_operations tr in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def recovery_marked_def\<close>)
next
  case (sys_relocation_drain rel permits')
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_relocation_drain in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_relocation_start_handoff rel source tracker')
  then have "start_relocation_handoff (sys_tracker st) = Some tracker'
             \<or> abort_relocation_handoff (sys_tracker st) = Some tracker'" by simp
  note s = handoff_sets[OF this]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_relocation_start_handoff s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_relocation_complete_handoff rel source)
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_relocation_complete_handoff in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def
                      system_complete_relocation_handoff_def\<close>)
next
  case (sys_relocation_abort_handoff rel tracker' permits')
  then have "start_relocation_handoff (sys_tracker st) = Some tracker'
             \<or> abort_relocation_handoff (sys_tracker st) = Some tracker'" by simp
  note s = handoff_sets[OF this]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_relocation_abort_handoff s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_relocation_fail_blocked rel permits')
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_relocation_fail_blocked in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_relocation_fail_drained rel permits')
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_relocation_fail_drained in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_master_complete_relocation target rr)
  note s = complete_primary_relocation_ids[of "sys_routing st"]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{target}"])
       (use sys_master_complete_relocation s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def recovery_marked_def\<close>)
next
  case (sys_master_initialize_primary aid)
  then have fr: "aid \<notin> sys_peer_allocations st"
    using used system_used_ok_fresh(1)[of st aid]
    by (auto simp: system_allocation_ids_def)
  note s = initialize_primary_ids[of aid "sys_routing st"]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{aid}" and P = "{}" and M = "{aid}"])
       (use sys_master_initialize_primary fr s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_master_initialize_existing_primary aid)
  note s = initialize_existing_primary_ids[OF sys_master_initialize_existing_primary(4)]
  have r: "aid \<in> routing_ids (sys_routing st)"
    using sys_master_initialize_existing_primary by (simp add: routing_ids_def)
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_master_initialize_existing_primary s r in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_recover_from_store aid)
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_recover_from_store in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def routing_ids_def
                      routing_in_sync_ids_def system_recover_from_store_def
                      known_allocation_ids_def replication_tracker_initial_def\<close>)
next
  case (sys_restart_from_store aid locs)
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_restart_from_store in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def routing_ids_def
                      routing_in_sync_ids_def system_restart_from_store_def
                      known_allocation_ids_def replication_tracker_initial_def\<close>)
next
  case (sys_crash_primary p)
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_crash_primary in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def routing_ids_def
                      routing_in_sync_ids_def
                      known_allocation_ids_def replication_tracker_initial_def\<close>)
next
  case (sys_master_start_primary aid)
  then have "aid \<in> srv_assigned (sys_routing st)"
    by (simp add: system_initializing_copies_def)
  note s = start_replica_ids[OF this]
  have p: "aid \<in> routing_in_sync_ids (sys_routing st)"
    using sys_master_start_primary by (simp add: routing_in_sync_ids_def)
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_master_start_primary s p in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_fail_shard_copy aid choice modify_step outcome)
  note s = fail_and_promote_ids[of aid choice modify_step outcome "sys_routing st"]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_fail_shard_copy s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_fail_node_copies aids choice modify_step outcome)
  note s = fail_node_copies_ids[of aids choice modify_step outcome "sys_routing st"]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_fail_node_copies s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_unassign_shard_copy aid modify_step outcome)
  note s = unassign_shard_copy_ids[of aid modify_step outcome "sys_routing st"]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_unassign_shard_copy s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_tracker_activate_primary primary_aid local_checkpoint tracker')
  then have act: "activate_primary_mode primary_aid local_checkpoint (sys_tracker st) =
                    Some tracker'" by simp
  note s = activate_primary_sets[OF act]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_tracker_activate_primary s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def routing_ids_def
                      routing_in_sync_ids_def\<close>)
next
  case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
  then have nt: "update_local_checkpoint_may_notify allocation_id local_checkpoint
                   (sys_tracker st) = Some tracker'" by simp
  note s = notify_sets[OF nt]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_tracker_lcp_may_notify s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_tracker_update_from_master version tracker')
  then have uf: "update_from_master version (rt_in_sync (srv_tracker (sys_routing st)))
                   (system_initializing_copies st) (sys_tracker st) = Some tracker'" by simp
  note s = update_from_master_sets[OF uf]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_tracker_update_from_master s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def routing_ids_def
                      routing_in_sync_ids_def system_initializing_copies_def\<close>)
next
  case (sys_replication_complete_mark_stale w rop aid rop')
  note s = remove_in_sync_sets[of aid "sys_tracker st"]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_replication_complete_mark_stale s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_replication_complete_fail_shard w rop aid rop')
  note s = remove_in_sync_sets[of aid "sys_tracker st"]
  show ?thesis
    by (rule system_peer_recovery_step_intro[OF used peer,
          where N = "{}" and P = "{}" and M = "{}"])
       (use sys_replication_complete_fail_shard s in
          \<open>auto simp: system_allocation_ids_def system_in_sync_ids_def\<close>)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using used peer
    by (simp add: system_used_ok_def system_peer_recovery_ok_def system_allocation_ids_def
                  system_in_sync_ids_def system_apply_replica_permit_preserves_allocation_fields
                  system_apply_replica_permit_preserves_tracker
                  system_apply_replica_permit_preserves_recovery)
qed (use used peer in \<open>simp_all add: system_used_ok_def system_peer_recovery_ok_def
                                     system_allocation_ids_def system_in_sync_ids_def
                                     system_set_cs_observer_def
                                     system_apply_primary_write_preserves_allocation_fields
                                     system_apply_primary_write_preserves_tracker
                                     system_apply_primary_write_preserves_permits\<close>)

lemma system_reachable_peer_recovery:
  "system_reachable st \<Longrightarrow> system_used_ok st \<and> system_peer_recovery_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_peer_recovery_initial by auto
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_peer_recovery by blast
qed

text \<open>
  A4 (M96), under reachability alone: a replica or relocation target is
  in-sync or pending in the acting primary's tracker, in-sync in the master's
  routing, the routing's primary or the acting primary only after its own
  recovery reached the mark-in-sync request.
\<close>

theorem peer_copy_in_sync_only_after_recovery:
  assumes "system_reachable st"
    and "aid \<in> sys_peer_allocations st"
    and "aid \<in> rt_in_sync (sys_tracker st) \<or> aid \<in> rt_pending_in_sync (sys_tracker st)
         \<or> aid \<in> rt_in_sync (srv_tracker (sys_routing st))
         \<or> srv_primary (sys_routing st) = Some aid \<or> sys_primary_aid st = Some aid"
  shows "\<exists>rr. sys_recoveries st aid = Some rr \<and> recovery_marked rr"
proof -
  have "system_peer_recovery_ok st"
    using system_reachable_peer_recovery[OF assms(1)] by simp
  moreover from assms(3) have "aid \<in> system_in_sync_ids st"
    by (auto simp: system_in_sync_ids_def routing_in_sync_ids_def)
  ultimately show ?thesis
    using assms(2) by (auto simp: system_peer_recovery_ok_def)
qed

subsection \<open>Primary allocation (M97, FIDELITY_GAPS A4)\<close>

lemma system_step_routing_cases:
  assumes "system_step st st'"
  obtains (same) "sys_routing st' = sys_routing st"
  | (cluster) "sys_routing st' = (sys_routing st)\<lparr>srv_cluster := srv_cluster (sys_routing st')\<rparr>"
  | (initialize_replica) aid p where
      "sys_routing st' = initialize_replica aid (sys_routing st)"
      "srv_primary (sys_routing st) = Some p" "p \<in> srv_serving (sys_routing st)"
  | (initialize_primary) aid where
      "sys_routing st' = initialize_primary aid (sys_routing st)"
      "srv_primary (sys_routing st) = None" "srv_serving (sys_routing st) = {}"
      "rt_in_sync (srv_tracker (sys_routing st)) = {}" "aid \<notin> sys_used_allocations st"
  | (initialize_existing_primary) aid where
      "sys_routing st' = initialize_existing_primary aid (sys_routing st)"
      "srv_primary (sys_routing st) = None" "srv_serving (sys_routing st) = {}"
      "aid \<in> rt_in_sync (srv_tracker (sys_routing st))"
  | (start) aid where "sys_routing st' = start_replica aid (sys_routing st)"
      "srv_relocation_target (sys_routing st) \<noteq> Some aid
       \<or> srv_primary (sys_routing st) = Some aid"
      "aid \<in> srv_assigned (sys_routing st)" "aid \<notin> srv_failed (sys_routing st)"
  | (start_relocation) target source where
      "sys_routing st' = start_primary_relocation target (sys_routing st)"
      "srv_primary (sys_routing st) = Some source" "source \<in> srv_serving (sys_routing st)"
      "target \<notin> sys_used_allocations st" "target \<notin> srv_failed (sys_routing st)"
  | (complete_relocation) "sys_routing st' = complete_primary_relocation (sys_routing st)"
  | (fail) aid choice modify_step outcome where
      "sys_routing st' = fail_and_promote aid choice modify_step outcome (sys_routing st)"
  | (fail_node) aids choice modify_step outcome where
      "sys_routing st' = fail_node_copies aids choice modify_step outcome (sys_routing st)"
  | (unassign) aid modify_step outcome where
      "sys_routing st' = unassign_shard_copy aid modify_step outcome (sys_routing st)"
      "srv_primary (sys_routing st) \<noteq> Some aid"
  using assms
proof (cases rule: system_step.cases)
  case (sys_master_initialize_replica p aid)
  show ?thesis
    by (rule initialize_replica[of aid p]) (use sys_master_initialize_replica in simp_all)
next
  case (sys_master_initialize_primary aid)
  show ?thesis
    by (rule initialize_primary[of aid]) (use sys_master_initialize_primary in simp_all)
next
  case (sys_master_initialize_existing_primary aid)
  show ?thesis
    by (rule initialize_existing_primary[of aid])
       (use sys_master_initialize_existing_primary in simp_all)
next
  case (sys_master_start_replica aid rr)
  show ?thesis
    by (rule start[of aid])
       (use sys_master_start_replica in \<open>simp_all add: system_initializing_copies_def\<close>)
next
  case (sys_master_start_primary aid)
  show ?thesis
    by (rule start[of aid])
       (use sys_master_start_primary in \<open>simp_all add: system_initializing_copies_def\<close>)
next
  case (sys_master_start_relocation source target)
  show ?thesis
    by (rule start_relocation[of target source]) (use sys_master_start_relocation in simp_all)
next
  case (sys_master_complete_relocation target rr)
  show ?thesis by (rule complete_relocation) (use sys_master_complete_relocation in simp)
next
  case (sys_fail_shard_copy aid choice modify_step outcome)
  show ?thesis
    by (rule fail[of aid choice modify_step outcome]) (use sys_fail_shard_copy in simp)
next
  case (sys_fail_node_copies aids choice modify_step outcome)
  show ?thesis
    by (rule fail_node[of aids choice modify_step outcome]) (use sys_fail_node_copies in simp)
next
  case (sys_unassign_shard_copy aid modify_step outcome)
  show ?thesis
    by (rule unassign[of aid modify_step outcome]) (use sys_unassign_shard_copy in simp_all)
next
  case sys_refresh_cs_view
  show ?thesis by (rule cluster) (use sys_refresh_cs_view in \<open>simp add: system_set_cs_observer_def\<close>)
next
  case (sys_adversary_cs_rmw modify_step outcome)
  show ?thesis
    by (rule cluster) (use sys_adversary_cs_rmw in \<open>simp add: system_set_cs_observer_def\<close>)
next
  case (sys_cs_rmw_from_view modify_step outcome)
  show ?thesis
    by (rule cluster) (use sys_cs_rmw_from_view in \<open>simp add: system_set_cs_observer_def\<close>)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then have "sys_routing st' = sys_routing st"
    by (simp add: system_apply_replica_permit_preserves_allocation_fields)
  then show ?thesis by (rule same)
qed (rule same; simp add: system_hand_over_primary_def system_complete_relocation_handoff_def
                          system_recover_from_store_def system_restart_from_store_def
                          system_apply_primary_write_preserves_allocation_fields)+

text \<open>
  The master's in-sync set holds every started copy, and once it is
  non-empty it stays non-empty (\<^verbatim>\<open>IndexMetadataUpdater.java:262-276\<close>).
\<close>

definition system_serving_in_sync_ok :: "system_state \<Rightarrow> bool" where
  "system_serving_in_sync_ok st \<longleftrightarrow>
     srv_serving (sys_routing st) \<subseteq> rt_in_sync (srv_tracker (sys_routing st))"

lemma system_step_master_in_sync_nonempty:
  assumes step: "system_step st st'"
    and ne: "rt_in_sync (srv_tracker (sys_routing st)) \<noteq> {}"
  shows "rt_in_sync (srv_tracker (sys_routing st')) \<noteq> {}"
  using step
proof (cases rule: system_step_routing_cases)
  case (fail aid choice modify_step outcome)
  then show ?thesis using ne fail_and_promote_in_sync(1) by simp
next
  case (fail_node aids choice modify_step outcome)
  then show ?thesis using ne fail_node_copies_in_sync(1) by simp
next
  case (unassign aid modify_step outcome)
  then show ?thesis using ne unassign_shard_copy_in_sync(1) by simp
next
  case complete_relocation
  then show ?thesis using ne complete_primary_relocation_in_sync(1) by simp
next
  case cluster
  have "srv_tracker (sys_routing st') = srv_tracker (sys_routing st)"
    by (subst cluster) simp
  then show ?thesis using ne by simp
qed (use ne in \<open>simp_all add: start_primary_relocation_def\<close>)

lemma system_step_preserves_serving_in_sync:
  assumes inv: "system_serving_in_sync_ok st"
    and step: "system_step st st'"
  shows "system_serving_in_sync_ok st'"
  using step
proof (cases rule: system_step_routing_cases)
  case (fail aid choice modify_step outcome)
  then show ?thesis
    using inv fail_and_promote_in_sync(2) by (simp add: system_serving_in_sync_ok_def)
next
  case (fail_node aids choice modify_step outcome)
  then show ?thesis
    using inv fail_node_copies_in_sync(2) by (simp add: system_serving_in_sync_ok_def)
next
  case (unassign aid modify_step outcome)
  then show ?thesis
    using inv unassign_shard_copy_in_sync(2) by (simp add: system_serving_in_sync_ok_def)
next
  case complete_relocation
  then show ?thesis
    using inv complete_primary_relocation_in_sync(2) by (simp add: system_serving_in_sync_ok_def)
next
  case cluster
  have "srv_serving (sys_routing st') = srv_serving (sys_routing st)"
    by (subst cluster) simp
  moreover have "srv_tracker (sys_routing st') = srv_tracker (sys_routing st)"
    by (subst cluster) simp
  ultimately show ?thesis using inv by (simp add: system_serving_in_sync_ok_def)
qed (use inv in \<open>auto simp: system_serving_in_sync_ok_def start_primary_relocation_def\<close>)

lemma system_reachable_serving_in_sync:
  "system_reachable st \<Longrightarrow> system_serving_in_sync_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def
    by (auto simp: system_serving_in_sync_ok_def system_initial_def shard_routing_initial_def)
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_serving_in_sync by blast
qed

lemma system_steps_master_in_sync_nonempty:
  assumes steps: "system_step\<^sup>*\<^sup>* st st'"
    and ne: "rt_in_sync (srv_tracker (sys_routing st)) \<noteq> {}"
  shows "rt_in_sync (srv_tracker (sys_routing st')) \<noteq> {}"
  using steps
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule ne)
next
  case (step y z)
  from step.hyps(2) step.IH show ?case by (rule system_step_master_in_sync_nonempty)
qed

text \<open>
  A copy becomes the routing's primary only by its promotion, as a started
  in-sync copy, in the change that fails the active primary, by an
  empty-store allocation of an unused id, or (M102) by an allocation of an
  in-sync id from its existing store while no copy is active, all at a higher
  primary term, or as the target of a primary relocation, at the same term
  (\<^verbatim>\<open>IndexMetadataUpdater.java:53-56, 90-98\<close>; \<^verbatim>\<open>RoutingNodes.failShard\<close>,
  \<^verbatim>\<open>RoutingNodes.startShard\<close>; \<^verbatim>\<open>PrimaryShardAllocator.java:103-123\<close>).
\<close>

lemma system_step_new_routing_primary:
  assumes step: "system_step st st'"
    and new: "srv_primary (sys_routing st') = Some aid"
    and old: "srv_primary (sys_routing st) \<noteq> Some aid"
  shows "srv_primary_term (sys_routing st) < srv_primary_term (sys_routing st')
           \<and> (aid \<in> srv_serving (sys_routing st) \<and> aid \<in> rt_in_sync (srv_tracker (sys_routing st))
              \<or> aid \<notin> sys_used_allocations st \<and> srv_serving (sys_routing st) = {}
                \<and> rt_in_sync (srv_tracker (sys_routing st)) = {}
              \<or> aid \<in> rt_in_sync (srv_tracker (sys_routing st))
                \<and> srv_serving (sys_routing st) = {} \<and> srv_primary (sys_routing st) = None)
         \<or> srv_relocation_target (sys_routing st) = Some aid
           \<and> srv_primary_term (sys_routing st') = srv_primary_term (sys_routing st)"
  using step
proof (cases rule: system_step_routing_cases)
  case (initialize_primary a)
  then show ?thesis using new by simp
next
  case (initialize_existing_primary a)
  then show ?thesis using new by simp
next
  case complete_relocation
  then show ?thesis
    using new old
    by (auto simp: complete_primary_relocation_def split: option.splits)
next
  case (fail a choice modify_step outcome)
  then show ?thesis using new old fail_and_promote_new_primary by fastforce
next
  case (fail_node aids choice modify_step outcome)
  then show ?thesis using new old fail_node_copies_new_primary by fastforce
next
  case (unassign a modify_step outcome)
  then show ?thesis using new old removal_keeps_primary(2) by metis
next
  case cluster
  have "srv_primary (sys_routing st') = srv_primary (sys_routing st)"
    by (subst cluster) simp
  then show ?thesis using new old by simp
qed (use new old in \<open>simp_all add: start_primary_relocation_def\<close>)

text \<open>
  M99: a step raises the routing's primary term at most once, as Java applies
  \<^verbatim>\<open>increaseTerm\<close> once per change (\<^verbatim>\<open>IndexMetadataUpdater.java:141-149\<close>).
\<close>

lemma system_step_routing_term_at_most_one:
  assumes "system_step st st'"
  shows "srv_primary_term (sys_routing st') \<le> Suc (srv_primary_term (sys_routing st))"
  using assms
proof (cases rule: system_step_routing_cases)
  case cluster
  have "srv_primary_term (sys_routing st') = srv_primary_term (sys_routing st)"
    by (subst cluster) simp
  then show ?thesis by simp
next
  case (fail aid choice modify_step outcome)
  then show ?thesis using fail_and_promote_term(2) by simp
next
  case (fail_node aids choice modify_step outcome)
  then show ?thesis using fail_node_copies_term(2) by simp
qed (simp_all add: complete_primary_relocation_term start_primary_relocation_def
                   start_replica_def)

text \<open>
  M97, under reachability alone: once a copy of the shard has started, the
  master's in-sync set stays non-empty, so no empty-store primary is ever
  allocated again. Every later new primary is an in-sync copy at a higher
  term, either started and promoted or (M102) allocated from its store while
  no copy is active, or the target of a primary relocation.
\<close>

theorem in_sync_never_empty_after_start:
  assumes "system_reachable st"
    and "srv_serving (sys_routing st) \<noteq> {}"
    and "system_step\<^sup>*\<^sup>* st st'"
  shows "rt_in_sync (srv_tracker (sys_routing st')) \<noteq> {}"
proof -
  have "rt_in_sync (srv_tracker (sys_routing st)) \<noteq> {}"
    using system_reachable_serving_in_sync[OF assms(1)] assms(2)
    by (auto simp: system_serving_in_sync_ok_def)
  with assms(3) show ?thesis by (rule system_steps_master_in_sync_nonempty)
qed

corollary new_primary_after_start:
  assumes "system_reachable st"
    and "srv_serving (sys_routing st) \<noteq> {}"
    and "system_step\<^sup>*\<^sup>* st s1"
    and "system_step s1 s2"
    and "srv_primary (sys_routing s2) = Some aid"
    and "srv_primary (sys_routing s1) \<noteq> Some aid"
  shows "srv_primary_term (sys_routing s1) < srv_primary_term (sys_routing s2)
           \<and> aid \<in> rt_in_sync (srv_tracker (sys_routing s1))
           \<and> (aid \<in> srv_serving (sys_routing s1)
              \<or> srv_serving (sys_routing s1) = {} \<and> srv_primary (sys_routing s1) = None)
         \<or> srv_relocation_target (sys_routing s1) = Some aid
           \<and> srv_primary_term (sys_routing s2) = srv_primary_term (sys_routing s1)"
proof -
  have "rt_in_sync (srv_tracker (sys_routing s1)) \<noteq> {}"
    using assms(1-3) by (rule in_sync_never_empty_after_start)
  with system_step_new_routing_primary[OF assms(4-6)] show ?thesis by blast
qed

lemma system_step_preserves_relocation_target_ok:
  assumes used: "system_used_ok st"
    and ok: "relocation_target_ok (sys_routing st)"
    and step: "system_step st st'"
  shows "relocation_target_ok (sys_routing st')"
  using step
proof (cases rule: system_step_routing_cases)
  case same
  then show ?thesis using ok by simp
next
  case cluster
  have "srv_relocation_target (sys_routing st') = srv_relocation_target (sys_routing st)"
    by (subst cluster) simp
  moreover have "srv_serving (sys_routing st') = srv_serving (sys_routing st)"
    by (subst cluster) simp
  moreover have "srv_failed (sys_routing st') = srv_failed (sys_routing st)"
    by (subst cluster) simp
  moreover have "srv_primary (sys_routing st') = srv_primary (sys_routing st)"
    by (subst cluster) simp
  ultimately show ?thesis using ok by (simp add: relocation_target_ok_def)
next
  case (initialize_replica aid p)
  then show ?thesis using ok by (simp add: relocation_target_ok_def)
next
  case (initialize_primary aid)
  then show ?thesis using ok by (auto simp: relocation_target_ok_def)
next
  case (initialize_existing_primary aid)
  then show ?thesis using ok by (auto simp: relocation_target_ok_def)
next
  case (start aid)
  then show ?thesis using ok by (auto simp: relocation_target_ok_def)
next
  case (start_relocation target source)
  have "target \<notin> srv_serving (sys_routing st)"
    using system_used_ok_fresh(1)[OF used start_relocation(4)]
    by (auto simp: system_allocation_ids_def routing_ids_def)
  with start_relocation show ?thesis
    by (auto simp: relocation_target_ok_def start_primary_relocation_def)
next
  case complete_relocation
  then show ?thesis
    using ok by (auto simp: relocation_target_ok_def complete_primary_relocation_def
                      split: option.splits)
next
  case (fail aid choice modify_step outcome)
  then show ?thesis using ok fail_and_promote_relocation_target_ok by simp
next
  case (fail_node aids choice modify_step outcome)
  then show ?thesis using ok fail_node_copies_relocation_target_ok by simp
next
  case (unassign aid modify_step outcome)
  then show ?thesis
    using ok by (auto simp: relocation_target_ok_def unassign_shard_copy_def
                            relocation_after_removal_def split: if_splits)
qed

lemma system_reachable_relocation_target_ok:
  "system_reachable st \<Longrightarrow> relocation_target_ok (sys_routing st)"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def
    by (auto simp: relocation_target_ok_def system_initial_def shard_routing_initial_def)
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_relocation_target_ok system_reachable_peer_recovery by blast
qed

lemma system_step_preserves_started_primary_ok:
  assumes sp: "started_primary_ok (sys_routing st)"
    and ok: "relocation_target_ok (sys_routing st)"
    and si: "system_serving_in_sync_ok st"
    and step: "system_step st st'"
  shows "started_primary_ok (sys_routing st')"
  using step
proof (cases rule: system_step_routing_cases)
  case same
  then show ?thesis using sp by simp
next
  case cluster
  have "srv_serving (sys_routing st') = srv_serving (sys_routing st)"
    by (subst cluster) simp
  moreover have "srv_failed (sys_routing st') = srv_failed (sys_routing st)"
    by (subst cluster) simp
  moreover have "srv_assigned (sys_routing st') = srv_assigned (sys_routing st)"
    by (subst cluster) simp
  moreover have "srv_primary (sys_routing st') = srv_primary (sys_routing st)"
    by (subst cluster) simp
  ultimately show ?thesis using sp by (simp add: started_primary_ok_def)
next
  case (initialize_replica aid p)
  then show ?thesis using sp by (auto simp: started_primary_ok_def)
next
  case (initialize_primary aid)
  then show ?thesis using sp by (auto simp: started_primary_ok_def)
next
  case (initialize_existing_primary aid)
  then show ?thesis using sp by (auto simp: started_primary_ok_def)
next
  case (start aid)
  show ?thesis
  proof (cases "srv_primary (sys_routing st) = Some aid")
    case True
    with start sp show ?thesis by (auto simp: started_primary_ok_def)
  next
    case False
    with start have "aid \<in> srv_assigned (sys_routing st) - srv_failed (sys_routing st)
                             - set_option (srv_primary (sys_routing st))"
      by auto
    with sp obtain p where "srv_primary (sys_routing st) = Some p"
        "p \<in> srv_serving (sys_routing st)"
      by (auto simp: started_primary_ok_def)
    with start sp show ?thesis by (auto simp: started_primary_ok_def)
  qed
next
  case (start_relocation target source)
  then show ?thesis using sp by (auto simp: started_primary_ok_def start_primary_relocation_def)
next
  case complete_relocation
  then show ?thesis
    using sp ok by (auto simp: started_primary_ok_def relocation_target_ok_def
                               complete_primary_relocation_def split: option.splits)
next
  case (fail aid choice modify_step outcome)
  then show ?thesis
    using fail_and_promote_started_primary_ok[OF sp ok] si
    by (simp add: system_serving_in_sync_ok_def)
next
  case (fail_node aids choice modify_step outcome)
  then show ?thesis
    using fail_node_copies_started_primary_ok[OF sp ok] si
    by (simp add: system_serving_in_sync_ok_def)
next
  case (unassign aid modify_step outcome)
  then show ?thesis using unassign_started_primary_ok[OF sp] by simp
qed

lemma system_reachable_started_primary_ok:
  "system_reachable st \<Longrightarrow> started_primary_ok (sys_routing st)"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def
    by (auto simp: started_primary_ok_def system_initial_def shard_routing_initial_def)
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_started_primary_ok system_reachable_relocation_target_ok
      system_reachable_serving_in_sync by blast
qed

text \<open>
  M99, under reachability alone: whenever a copy of the shard is started, the
  routing's primary is a started copy. Java allocates a replica only once its
  primary is active (\<^verbatim>\<open>ReplicaAfterPrimaryActiveAllocationDecider.java:29-38\<close>)
  and replaces a failing active primary in the same change, so no state has a
  started copy but no started primary.
\<close>

theorem started_copy_has_started_primary:
  assumes "system_reachable st" and "srv_serving (sys_routing st) \<noteq> {}"
  shows "\<exists>p. srv_primary (sys_routing st) = Some p \<and> p \<in> srv_serving (sys_routing st)"
  using system_reachable_started_primary_ok[OF assms(1)] assms(2)
  by (auto simp: started_primary_ok_def)

text \<open>
  M99, under reachability alone: a copy promoted in the change that fails the
  active primary, alone or with the other copies on a departed node, was
  started and in-sync, is still started and not failed after the change, and
  the term rises in that change (\<^verbatim>\<open>RoutingNodes.java:721-756\<close>,
  \<^verbatim>\<open>IndexMetadataUpdater.java:90-99\<close>).
\<close>

theorem failure_promotes_started_copy:
  assumes reach: "system_reachable st"
    and fail: "sys_routing st' = fail_and_promote aid choice modify_step outcome (sys_routing st)
               \<or> sys_routing st' = fail_node_copies aids choices modify_step outcome (sys_routing st)"
    and new: "srv_primary (sys_routing st') = Some a"
    and old: "srv_primary (sys_routing st) \<noteq> Some a"
  shows "a \<in> srv_serving (sys_routing st) \<and> a \<in> rt_in_sync (srv_tracker (sys_routing st))
         \<and> a \<in> srv_serving (sys_routing st') \<and> a \<notin> srv_failed (sys_routing st')
         \<and> srv_primary_term (sys_routing st) < srv_primary_term (sys_routing st')"
proof -
  have ok: "relocation_target_ok (sys_routing st)"
    using reach by (rule system_reachable_relocation_target_ok)
  from fail show ?thesis
  proof
    assume r: "sys_routing st' = fail_and_promote aid choice modify_step outcome (sys_routing st)"
    show ?thesis
      using fail_and_promote_new_primary[OF new[unfolded r] old]
        fail_and_promote_promoted_started[OF ok new[unfolded r] old] r
      by simp
  next
    assume r: "sys_routing st' = fail_node_copies aids choices modify_step outcome (sys_routing st)"
    show ?thesis
      using fail_node_copies_new_primary[OF new[unfolded r] old]
        fail_node_copies_promoted_started[OF ok new[unfolded r] old] r
      by simp
  qed
qed

text \<open>
  The node takes over as primary only from the routing's primary, or as the
  target of the relocation it runs, and only by a promotion, a store recovery,
  a restart from the store (M102) or a relocation handoff.
\<close>

lemma system_step_new_acting_primary:
  assumes step: "system_step st st'"
    and new: "sys_primary_aid st' = Some aid"
    and old: "sys_primary_aid st \<noteq> Some aid"
  shows "srv_primary (sys_routing st) = Some aid \<and> aid \<in> srv_serving (sys_routing st)
           \<and> st' = system_hand_over_primary aid st
         \<or> srv_primary (sys_routing st) = Some aid \<and> aid \<in> system_initializing_copies st
           \<and> rt_in_sync (srv_tracker (sys_routing st)) = {}
           \<and> st' = system_recover_from_store aid st
         \<or> srv_primary (sys_routing st) = Some aid \<and> aid \<in> system_initializing_copies st
           \<and> rt_in_sync (srv_tracker (sys_routing st)) \<noteq> {}
           \<and> sys_primary_aid st = None \<and> aid \<in> sys_crashed_copies st
           \<and> (\<exists>locs. st' = system_restart_from_store aid locs st)
         \<or> (\<exists>rel source. sys_relocation st = Some rel \<and> rel_target rel = aid
              \<and> st' = system_complete_relocation_handoff source aid st)"
  using step
proof (cases rule: system_step.cases)
  case (sys_start_promotion a)
  then show ?thesis using new by (simp add: system_hand_over_primary_def)
next
  case (sys_recover_from_store a)
  then show ?thesis using new by (simp add: system_recover_from_store_def)
next
  case (sys_restart_from_store a locs)
  then show ?thesis using new by (auto simp: system_restart_from_store_def)
next
  case (sys_relocation_complete_handoff rel source)
  then show ?thesis using new by (auto simp: system_complete_relocation_handoff_def)
next
  case (sys_replica_permit_acquire a op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit a op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using new old by (simp add: system_apply_replica_permit_preserves_allocation_fields)
qed (use new old in \<open>simp_all add: system_set_cs_observer_def
                                  system_apply_primary_write_preserves_allocation_fields\<close>)

subsection \<open>Primary permits need primary mode (M98, FIDELITY_GAPS A4)\<close>

text \<open>
  A shard grants a primary operation permit only in primary mode
  (\<^verbatim>\<open>IndexShard.wrapPrimaryOperationPermitListener\<close>,
  \<^verbatim>\<open>IndexShard.java:4343-4352\<close>); otherwise the request fails with
  \<^verbatim>\<open>ShardNotInPrimaryModeException\<close> and is retried
  (\<^verbatim>\<open>TransportReplicationAction.java:537-547\<close>). The model checks the mode
  when a permit is granted at once and again at the write, because the other
  copies' replica permits share the counter (FIDELITY_GAPS A9, A10). A delayed
  permit is granted when the last block ends: a relocation holds its block in
  primary mode, and a promotion activates primary mode under its block.
\<close>

lemma try_acquire_permit_delayed:
  assumes "try_acquire_permit p = Some (p', False)"
  shows "op_active p' = op_active p"
  using assms by (auto simp: try_acquire_permit_def split: if_splits)

theorem primary_permits_need_primary_mode:
  assumes reach: "system_reachable st"
    and step: "system_step st st'"
    and more: "op_active (sys_permits st) < op_active (sys_permits st')"
  shows "rt_primary_mode (sys_tracker st')
         \<or> (\<exists>aid op_term gcp msu_marker outcome.
              system_apply_replica_permit aid op_term gcp msu_marker st = (outcome, st'))"
proof -
  have rel: "system_relocation_ok st" using reach by (rule system_reachable_relocation_ok)
  have "op_active (sys_permits st') \<le> op_active (sys_permits st)
        \<or> rt_primary_mode (sys_tracker st')
        \<or> (\<exists>aid op_term gcp msu_marker outcome.
              system_apply_replica_permit aid op_term gcp msu_marker st = (outcome, st'))"
    using step
  proof (cases rule: system_step.cases)
    case (sys_permits_try_acquire permits' acquired)
    then show ?thesis
      using try_acquire_permit_delayed[of "sys_permits st" permits'] by (cases acquired) auto
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then show ?thesis by blast
  next
    case (sys_permits_release permits')
    then show ?thesis by (auto simp: release_permit_def split: if_splits)
  next
    case (sys_relocation_drain r permits')
    then show ?thesis by (auto simp: acquire_block_when_drained_def split: if_splits)
  next
    case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
    have "rt_primary_mode tracker1"
      using activate_primary_sets_mode sys_promotion_activate by blast
    moreover have "rt_primary_mode tracker' = rt_primary_mode tracker1"
      using notify_keeps_flags(1) sys_promotion_activate by blast
    ultimately show ?thesis using sys_promotion_activate by simp
  next
    case (sys_relocation_abort_handoff r tracker' permits')
    then show ?thesis by (auto simp: abort_relocation_handoff_def split: if_splits)
  next
    case (sys_relocation_fail_blocked r permits')
    then show ?thesis using rel by (simp add: system_relocation_ok_def)
  next
    case (sys_relocation_fail_drained r permits')
    then show ?thesis using rel by (simp add: system_relocation_ok_def)
  qed (simp_all add: system_set_cs_observer_def system_hand_over_primary_def
                     system_complete_relocation_handoff_def system_recover_from_store_def
                     system_restart_from_store_def
                     operation_permits_initial_def system_apply_primary_write_preserves_permits
                     begin_block_operations_def
               split: if_splits)
  with more show ?thesis by simp
qed

text \<open>
  The shard leaves primary mode only at a hand-over or a store recovery, and
  both give it fresh permits, so no permit granted in primary mode is held
  outside it. For primary permits the write's check is therefore Java's.
\<close>

lemma system_step_leaves_primary_mode:
  assumes step: "system_step st st'"
    and mode: "rt_primary_mode (sys_tracker st)"
    and left: "\<not> rt_primary_mode (sys_tracker st')"
  shows "sys_permits st' = operation_permits_initial"
  using step
proof (cases rule: system_step.cases)
  case (sys_recovery_initiate_tracking aid rr tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using initiate_tracking_keeps(5) by blast
  with sys_recovery_initiate_tracking mode left show ?thesis by simp
next
  case (sys_recovery_mark_in_sync aid rr tracker' waiting)
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using begin_mark_keeps_flags(1) by blast
  with sys_recovery_mark_in_sync mode left show ?thesis by simp
next
  case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using notify_keeps_flags(1) by blast
  with sys_tracker_lcp_may_notify mode left show ?thesis by simp
next
  case (sys_tracker_update_from_master version tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using update_from_master_keeps_flags by blast
  with sys_tracker_update_from_master mode left show ?thesis by simp
next
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  then show ?thesis using activate_primary_flags(1) mode by blast
next
  case (sys_tracker_activate_primary primary_aid local_checkpoint tracker')
  then show ?thesis using activate_primary_flags(1) mode by blast
next
  case (sys_relocation_start_handoff rel source tracker')
  then show ?thesis using left by (auto simp: start_relocation_handoff_def split: if_splits)
next
  case (sys_relocation_abort_handoff rel tracker' permits')
  then show ?thesis using left by (auto simp: abort_relocation_handoff_def split: if_splits)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using mode left by (simp add: system_apply_replica_permit_preserves_tracker)
qed (use mode left in \<open>simp_all add: system_set_cs_observer_def system_hand_over_primary_def
                                    system_recover_from_store_def system_restart_from_store_def
                                    system_complete_relocation_handoff_def
                                    system_apply_primary_write_preserves_tracker
                                    interrupt_keeps_flags remove_in_sync_def\<close>)

text \<open>
  Until a copy of the shard has started, the master's in-sync set is empty and
  the node is not in primary mode: it activates primary mode only for a started
  copy (\<^verbatim>\<open>IndexShard.java:682-688\<close>). So it accepts no write, and a store
  recovery discards none.
\<close>

definition system_unstarted_ok :: "system_state \<Rightarrow> bool" where
  "system_unstarted_ok st \<longleftrightarrow>
     (rt_in_sync (srv_tracker (sys_routing st)) = {} \<longrightarrow>
        \<not> rt_primary_mode (sys_tracker st)
        \<and> sys_promotion st = None \<and> sys_relocation st = None
        \<and> sys_replications st = Map.empty
        \<and> sys_accepted_writes st = {} \<and> sys_acked_writes st = {})"

lemma system_unstarted_ok_initial:
  "system_unstarted_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_unstarted_ok_def system_initial_def replication_tracker_initial_def)

lemma system_step_preserves_unstarted_ok:
  assumes inv: "system_unstarted_ok st"
    and serving: "system_serving_in_sync_ok st"
    and step: "system_step st st'"
  shows "system_unstarted_ok st'"
proof (cases "rt_in_sync (srv_tracker (sys_routing st')) = {}")
  case False
  then show ?thesis by (simp add: system_unstarted_ok_def)
next
  case True
  then have empty: "rt_in_sync (srv_tracker (sys_routing st)) = {}"
    using system_step_master_in_sync_nonempty[OF step] by blast
  with inv have mode: "\<not> rt_primary_mode (sys_tracker st)"
    and none: "sys_promotion st = None" "sys_relocation st = None"
    and writes: "sys_replications st = Map.empty"
      "sys_accepted_writes st = {}" "sys_acked_writes st = {}"
    by (simp_all add: system_unstarted_ok_def)
  from serving empty have unserved: "srv_serving (sys_routing st) = {}"
    by (auto simp: system_serving_in_sync_ok_def)
  have "\<not> rt_primary_mode (sys_tracker st') \<and> sys_promotion st' = None
        \<and> sys_relocation st' = None \<and> sys_replications st' = Map.empty
        \<and> sys_accepted_writes st' = {} \<and> sys_acked_writes st' = {}"
    using step
  proof (cases rule: system_step.cases)
    case (sys_recovery_initiate_tracking aid rr tracker')
    then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
      using initiate_tracking_keeps(5) by blast
    with sys_recovery_initiate_tracking mode none writes show ?thesis by simp
  next
    case (sys_recovery_mark_in_sync aid rr tracker' waiting)
    then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
      using begin_mark_keeps_flags(1) by blast
    with sys_recovery_mark_in_sync mode none writes show ?thesis by simp
  next
    case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
    then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
      using notify_keeps_flags(1) by blast
    with sys_tracker_lcp_may_notify mode none writes show ?thesis by simp
  next
    case (sys_tracker_update_from_master version tracker')
    then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
      using update_from_master_keeps_flags by blast
    with sys_tracker_update_from_master mode none writes show ?thesis by simp
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    then show ?thesis
      using mode none writes
      by (simp add: system_apply_replica_permit_preserves_tracker
                    system_apply_steps_preserve_routing_promotion
                    system_apply_replica_permit_preserves_relocation
                    system_apply_replica_permit_preserves_replication
                    system_apply_replica_permit_preserves_receipts)
  qed (use mode none writes unserved empty in
         \<open>simp_all add: system_ack_ok_def system_set_cs_observer_def
                       system_recover_from_store_def system_restart_from_store_def
                       replication_tracker_initial_def
                       interrupt_keeps_flags remove_in_sync_def\<close>)
  with True show ?thesis by (simp add: system_unstarted_ok_def)
qed

lemma system_reachable_unstarted_ok:
  "system_reachable st \<Longrightarrow> system_unstarted_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_unstarted_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_unstarted_ok system_reachable_serving_in_sync by blast
qed

theorem unstarted_shard_has_no_writes:
  assumes "system_reachable st"
    and "rt_in_sync (srv_tracker (sys_routing st)) = {}"
  shows "\<not> rt_primary_mode (sys_tracker st)"
    and "sys_accepted_writes st = {}" and "sys_acked_writes st = {}"
    and "sys_replications st = Map.empty"
  using system_reachable_unstarted_ok[OF assms(1)] assms(2)
  by (simp_all add: system_unstarted_ok_def)

text \<open>
  M102: while no copy acts as primary, the node is not in primary mode and has
  no promotion, relocation, replication operation, accepted write or acked
  write. A crash of the acting primary clears them, and only an acting primary
  starts them. So a restart from the store discards no write.
\<close>

definition system_idle_ok :: "system_state \<Rightarrow> bool" where
  "system_idle_ok st \<longleftrightarrow>
     (sys_primary_aid st = None \<longrightarrow>
        \<not> rt_primary_mode (sys_tracker st)
        \<and> sys_promotion st = None \<and> sys_relocation st = None
        \<and> sys_replications st = Map.empty
        \<and> sys_accepted_writes st = {} \<and> sys_acked_writes st = {})"

lemma system_idle_ok_initial:
  "system_idle_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_idle_ok_def system_initial_def replication_tracker_initial_def)

lemma system_step_preserves_idle_ok:
  assumes inv: "system_idle_ok st" and step: "system_step st st'"
  shows "system_idle_ok st'"
proof (cases "sys_primary_aid st' = None")
  case False
  then show ?thesis unfolding system_idle_ok_def by blast
next
  case True
  show ?thesis
    using step
  proof (cases rule: system_step.cases)
    case (sys_crash_primary p)
    then show ?thesis by (simp add: system_idle_ok_def replication_tracker_initial_def)
  next
    case (sys_recovery_initiate_tracking aid rr tracker')
    then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
      using initiate_tracking_keeps(5) by blast
    with sys_recovery_initiate_tracking inv show ?thesis by (simp add: system_idle_ok_def)
  next
    case (sys_recovery_mark_in_sync aid rr tracker' waiting)
    then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
      using begin_mark_keeps_flags(1) by blast
    with sys_recovery_mark_in_sync inv show ?thesis by (simp add: system_idle_ok_def)
  next
    case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
    then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
      using notify_keeps_flags(1) by blast
    with sys_tracker_lcp_may_notify inv show ?thesis by (simp add: system_idle_ok_def)
  next
    case (sys_tracker_update_from_master version tracker')
    then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
      using update_from_master_keeps_flags by blast
    with sys_tracker_update_from_master inv show ?thesis by (simp add: system_idle_ok_def)
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have st': "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    with True have "sys_primary_aid st = None"
      by (simp add: system_apply_replica_permit_preserves_allocation_fields)
    with st' inv show ?thesis
      by (simp add: system_idle_ok_def system_apply_replica_permit_preserves_tracker
                    system_apply_steps_preserve_routing_promotion
                    system_apply_replica_permit_preserves_relocation
                    system_apply_replica_permit_preserves_replication
                    system_apply_replica_permit_preserves_receipts
                    system_apply_replica_permit_preserves_allocation_fields)
  qed (use True inv in
         \<open>auto simp: system_idle_ok_def system_ack_ok_def system_set_cs_observer_def
                    system_hand_over_primary_def system_recover_from_store_def
                    system_restart_from_store_def system_complete_relocation_handoff_def
                    system_apply_primary_write_preserves_allocation_fields
                    interrupt_keeps_flags remove_in_sync_def\<close>)
qed

lemma system_reachable_idle_ok:
  "system_reachable st \<Longrightarrow> system_idle_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_idle_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_idle_ok by blast
qed

text \<open>
  So when the node takes over as primary it keeps every accepted and acked
  write, unless it hands over to a promoted copy, where the engine's write sets
  restart (\<open>system_hand_over_primary\<close>).
\<close>

corollary takeover_keeps_writes:
  assumes reach: "system_reachable st"
    and step: "system_step st st'"
    and new: "sys_primary_aid st' = Some aid"
    and old: "sys_primary_aid st \<noteq> Some aid"
  shows "st' = system_hand_over_primary aid st
         \<or> sys_accepted_writes st \<subseteq> sys_accepted_writes st'
           \<and> sys_acked_writes st \<subseteq> sys_acked_writes st'"
proof -
  have "rt_in_sync (srv_tracker (sys_routing st)) = {} \<Longrightarrow>
          sys_accepted_writes st = {} \<and> sys_acked_writes st = {}"
    using unstarted_shard_has_no_writes(2,3)[OF reach] by blast
  moreover have "sys_primary_aid st = None \<Longrightarrow>
          sys_accepted_writes st = {} \<and> sys_acked_writes st = {}"
    using system_reachable_idle_ok[OF reach] by (simp add: system_idle_ok_def)
  ultimately show ?thesis
    using system_step_new_acting_primary[OF step new old]
    by (auto simp: system_complete_relocation_handoff_def)
qed

subsection \<open>Crashes and durable stores (M101, FIDELITY_GAPS A6)\<close>

text \<open>
  The translog a copy writes: the acting primary's engine translog, else the
  copy's own entry in \<open>sys_replicas\<close>.
\<close>

definition copy_translog :: "system_state \<Rightarrow> allocation_id \<Rightarrow> translog" where
  "copy_translog st aid =
     (if sys_primary_aid st = Some aid then pes_translog (sys_primary st)
      else res_translog (sys_replicas st aid))"

text \<open>
  What a copy has on disk. A crashed copy's store was written when it
  crashed. A live copy has its last commit and the synced part of the
  translog it writes.
\<close>

definition system_durable_store :: "system_state \<Rightarrow> allocation_id \<Rightarrow> durable_baseline" where
  "system_durable_store st aid =
     (if aid \<in> sys_crashed_copies st then sys_stores st aid
      else store_after_crash (sys_stores st aid) (copy_translog st aid))"

text \<open>
  The acting primary is live, and only copies the master assigned can have
  crashed, so a copy the master allocates afresh is live.
\<close>

definition system_crashed_ok :: "system_state \<Rightarrow> bool" where
  "system_crashed_ok st \<longleftrightarrow>
     (\<forall>p. sys_primary_aid st = Some p \<longrightarrow> p \<notin> sys_crashed_copies st)
     \<and> sys_crashed_copies st \<subseteq> sys_used_allocations st"

lemma system_crashed_ok_initial:
  "system_crashed_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_crashed_ok_def system_initial_def)

lemma system_apply_primary_write_preserves_crash_fields:
  "sys_crashed_copies (system_apply_primary_write req pt st) = sys_crashed_copies st"
  "sys_stores (system_apply_primary_write req pt st) = sys_stores st"
  "sys_replicas (system_apply_primary_write req pt st) = sys_replicas st"
  "sys_own_stores (system_apply_primary_write req pt st) = sys_own_stores st"
  "sys_kept_writes (system_apply_primary_write req pt st) = sys_kept_writes st"
  by (simp_all add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_apply_replica_permit_preserves_crash_fields:
  "sys_crashed_copies (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_crashed_copies st"
  "sys_stores (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_stores st"
  "sys_primary (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_primary st"
  by (simp_all add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_step_preserves_crashed_ok:
  assumes inv: "system_crashed_ok st" and used: "system_used_ok st"
    and step: "system_step st st'"
  shows "system_crashed_ok st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_crash_primary p)
  then have "p \<in> sys_used_allocations st"
    using used by (auto simp: system_used_ok_def system_allocation_ids_def)
  with sys_crash_primary inv show ?thesis
    by (auto simp: system_crashed_ok_def)
next
  case (sys_crash_replica r)
  with inv show ?thesis by (auto simp: system_crashed_ok_def)
next
  case (sys_start_promotion aid)
  have "set_option (sys_primary_aid st) \<subseteq> sys_used_allocations st"
    using used by (auto simp: system_used_ok_def system_allocation_ids_def)
  with sys_start_promotion inv show ?thesis
    by (auto simp: system_crashed_ok_def system_hand_over_primary_def closed_primary_copies_def)
next
  case (sys_recover_from_store aid)
  with inv show ?thesis
    by (auto simp: system_crashed_ok_def system_recover_from_store_def)
next
  case (sys_restart_from_store aid locs)
  with inv show ?thesis
    by (auto simp: system_crashed_ok_def system_restart_from_store_def)
next
  case (sys_relocation_complete_handoff rel source)
  with inv show ?thesis
    by (auto simp: system_crashed_ok_def system_complete_relocation_handoff_def)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  with inv show ?thesis
    by (simp add: system_crashed_ok_def system_apply_replica_permit_preserves_crash_fields
                  system_apply_replica_permit_preserves_allocation_fields)
next
  case (sys_primary_write_locked req pt)
  with inv show ?thesis
    by (simp add: system_crashed_ok_def system_apply_primary_write_preserves_crash_fields
                  system_apply_primary_write_preserves_allocation_fields)
qed (use inv in \<open>auto simp: system_crashed_ok_def system_set_cs_observer_def\<close>)

lemma system_reachable_crashed_ok:
  "system_reachable st \<Longrightarrow> system_crashed_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_crashed_ok_initial)
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_crashed_ok system_reachable_peer_recovery by blast
qed

text \<open>
  A crashed copy stays crashed, and no step changes its engine entry or its
  store, until it restarts from that store (M102).
\<close>

lemma system_step_crashed_inert:
  assumes ok: "system_crashed_ok st" and step: "system_step st st'"
    and dead: "aid \<in> sys_crashed_copies st"
  shows "aid \<in> sys_crashed_copies st' \<and> sys_replicas st' aid = sys_replicas st aid
         \<and> sys_stores st' aid = sys_stores st aid
         \<or> srv_primary (sys_routing st) = Some aid \<and> aid \<in> system_initializing_copies st
           \<and> sys_primary_aid st = None
           \<and> (\<exists>locs. distinct locs \<and> set locs = store_replay_locations (sys_stores st aid)
                \<and> st' = system_restart_from_store aid locs st)"
  using step
proof (cases rule: system_step.cases)
  case (sys_replica_permit_acquire aid' op_term gcp msu_marker outcome)
  then have st': "st' = snd (system_apply_replica_permit aid' op_term gcp msu_marker st)"
    by (metis snd_conv)
  from sys_replica_permit_acquire dead have "aid' \<noteq> aid" by auto
  with st' dead show ?thesis
    by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)
next
  case (sys_primary_write_locked req pt)
  with dead show ?thesis
    by (simp add: system_apply_primary_write_preserves_crash_fields)
next
  case (sys_relocation_complete_handoff rel source)
  with ok dead have "source \<noteq> aid" by (auto simp: system_crashed_ok_def)
  with sys_relocation_complete_handoff dead show ?thesis
    by (simp add: system_complete_relocation_handoff_def)
next
  case (sys_primary_flush p loc)
  with ok dead have "p \<noteq> aid" by (auto simp: system_crashed_ok_def)
  with sys_primary_flush dead show ?thesis by simp
next
  case (sys_crash_primary p)
  with ok dead have "p \<noteq> aid" by (auto simp: system_crashed_ok_def)
  with sys_crash_primary dead show ?thesis by simp
next
  case (sys_start_promotion aid')
  with ok dead have "sys_primary_aid st \<noteq> Some aid" by (auto simp: system_crashed_ok_def)
  with sys_start_promotion dead show ?thesis
    by (auto simp: system_hand_over_primary_def closed_primary_stores_def
                   closed_primary_copies_def split: option.splits)
next
  case (sys_recover_from_store aid')
  with dead have "aid' \<noteq> aid" by auto
  with sys_recover_from_store dead show ?thesis by (simp add: system_recover_from_store_def)
next
  case (sys_restart_from_store aid' locs)
  show ?thesis
  proof (cases "aid' = aid")
    case True
    with sys_restart_from_store show ?thesis by blast
  next
    case False
    with sys_restart_from_store dead show ?thesis by (simp add: system_restart_from_store_def)
  qed
qed (use dead in \<open>auto simp: system_set_cs_observer_def\<close>)

subsection \<open>The replay of a restart (M102)\<close>

text \<open>
  Each replayed operation is processed, and a processed seqno stays processed.
  The replay does not append to the translog, and it changes a document only
  when a replayed operation names it.
\<close>

abbreviation replay_fold ::
  "translog \<Rightarrow> translog_location list \<Rightarrow> replica_engine_state \<Rightarrow> replica_engine_state"
  where
  "replay_fold tr locs e \<equiv>
     fold (\<lambda>loc e. case tl_ops tr loc of None \<Rightarrow> e | Some tlop \<Rightarrow> replay_translog_op tlop e)
       locs e"

lemma restart_engine_replay_fold:
  "restart_engine db locs = replay_fold (db_translog db) locs (store_engine db locs)"
  by (simp add: restart_engine_def)

lemma replay_outcome_skip:
  "replay_outcome e op = Replica_skip_processed \<Longrightarrow> lcp_has_processed (res_lcp e) (ro_seq_no op)"
  by (auto simp: replay_outcome_def has_been_processed_before_def split: if_splits)

lemma replay_replica_op_keeps_processed:
  assumes "lcp_has_processed (res_lcp e) s"
  shows "lcp_has_processed (res_lcp (replay_replica_op op e)) s"
proof -
  have "lcp_has_processed (res_lcp (mark_replica_seq_processed n e')) s"
    if "res_lcp e' = res_lcp e" for n e'
    using mark_replica_seq_processed_keeps_processed[of e' s n] assms that by simp
  then show ?thesis
    using assms
    by (simp add: replay_replica_op_def apply_replica_op_lcp split: replica_apply_outcome.splits)
qed

lemma replay_replica_op_processes:
  assumes "ro_seq_no op = s"
  shows "lcp_has_processed (res_lcp (replay_replica_op op e)) s"
proof -
  have "lcp_has_processed (res_lcp (mark_replica_seq_processed (ro_seq_no op) e')) (ro_seq_no op)"
    for e'
    by (rule mark_replica_seq_processed_records)
  then show ?thesis
    using replay_outcome_skip[of e op] assms
    by (auto simp: replay_replica_op_def apply_replica_op_lcp split: replica_apply_outcome.splits)
qed

lemma replay_replica_op_translog:
  assumes "origin_is_from_translog (ro_origin op)"
  shows "res_translog (replay_replica_op op e) = res_translog e"
  using assms
  by (simp add: replay_replica_op_def apply_replica_op_def replica_add_to_translog_def Let_def
           split: replica_apply_outcome.splits)

lemma replay_replica_op_lucene_other:
  assumes "ro_id op \<noteq> d"
  shows "lucene_docs (res_lucene (replay_replica_op op e)) d = lucene_docs (res_lucene e) d
         \<and> lucene_meta (res_lucene (replay_replica_op op e)) d = lucene_meta (res_lucene e) d"
  using assms
  by (simp add: replay_replica_op_def apply_replica_op_def Let_def lucene_index_doc_def
                lucene_index_def lucene_delete_def
           split: replica_apply_outcome.splits replica_op_kind.splits)

lemma replay_translog_op_keeps_processed:
  "lcp_has_processed (res_lcp e) s \<Longrightarrow> lcp_has_processed (res_lcp (replay_translog_op tlop e)) s"
  by (cases tlop)
     (simp_all add: replay_translog_op_def replay_replica_op_keeps_processed
                    lcp_mark_processed_keeps_processed)

lemma replay_translog_op_processes:
  "lcp_has_processed (res_lcp (replay_translog_op tlop e)) (translog_op_seq_no tlop)"
  by (cases tlop)
     (simp_all add: replay_translog_op_def replay_replica_op_processes
                    lcp_mark_processed_records_or_below)

lemma replay_translog_op_translog:
  "res_translog (replay_translog_op tlop e) = res_translog e"
  by (cases tlop)
     (simp_all add: replay_translog_op_def replay_replica_op_translog origin_is_from_translog_def)

lemma replay_translog_op_lucene_other:
  assumes "translog_op_doc tlop \<noteq> Some d"
  shows "lucene_docs (res_lucene (replay_translog_op tlop e)) d = lucene_docs (res_lucene e) d
         \<and> lucene_meta (res_lucene (replay_translog_op tlop e)) d = lucene_meta (res_lucene e) d"
  using assms
  by (cases tlop) (simp_all add: replay_translog_op_def replay_replica_op_lucene_other)

lemma replay_fold_keeps_processed:
  "lcp_has_processed (res_lcp e) s \<Longrightarrow> lcp_has_processed (res_lcp (replay_fold tr locs e)) s"
  by (induction locs arbitrary: e)
     (auto simp: replay_translog_op_keeps_processed split: option.splits)

lemma replay_fold_processes:
  assumes "loc \<in> set locs" and "tl_ops tr loc = Some tlop"
  shows "lcp_has_processed (res_lcp (replay_fold tr locs e)) (translog_op_seq_no tlop)"
  using assms
proof (induction locs arbitrary: e)
  case Nil
  then show ?case by simp
next
  case (Cons l locs)
  show ?case
  proof (cases "loc \<in> set locs")
    case True
    then show ?thesis using Cons.IH Cons.prems(2) by simp
  next
    case False
    with Cons.prems have "l = loc" by simp
    with Cons.prems(2) show ?thesis
      by (simp add: replay_fold_keeps_processed replay_translog_op_processes)
  qed
qed

lemma replay_fold_translog:
  "res_translog (replay_fold tr locs e) = res_translog e"
  by (induction locs arbitrary: e) (auto simp: replay_translog_op_translog split: option.splits)

lemma replay_fold_lucene_other:
  assumes "\<forall>loc \<in> set locs. \<forall>tlop. tl_ops tr loc = Some tlop \<longrightarrow> translog_op_doc tlop \<noteq> Some d"
  shows "lucene_docs (res_lucene (replay_fold tr locs e)) d = lucene_docs (res_lucene e) d
         \<and> lucene_meta (res_lucene (replay_fold tr locs e)) d = lucene_meta (res_lucene e) d"
  using assms
  by (induction locs arbitrary: e) (auto simp: replay_translog_op_lucene_other split: option.splits)

subsection \<open>The write history across crashes (M103, FIDELITY_GAPS A6)\<close>

text \<open>
  Every accepted write joins \<open>sys_history\<close> and every ack joins
  \<open>sys_ack_history\<close>, and no step removes from either.
\<close>

definition system_history_sets_ok :: "system_state \<Rightarrow> bool" where
  "system_history_sets_ok st \<longleftrightarrow>
     sys_accepted_writes st \<subseteq> sys_history st
     \<and> sys_acked_writes st \<subseteq> sys_ack_history st
     \<and> sys_ack_history st \<subseteq> sys_history st"

lemma system_history_sets_ok_initial:
  "system_history_sets_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_history_sets_ok_def system_initial_def)

lemma system_step_history_mono:
  assumes "system_step st st'"
  shows "sys_history st \<subseteq> sys_history st'" and "sys_ack_history st \<subseteq> sys_ack_history st'"
proof -
  have "sys_history st \<subseteq> sys_history st' \<and> sys_ack_history st \<subseteq> sys_ack_history st'"
    using assms
  proof (cases rule: system_step.cases)
    case (sys_primary_write_locked req pt)
    then show ?thesis
      by (cases "primary_write_ok (sys_primary st) req")
         (auto simp: system_apply_primary_write_history)
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    then show ?thesis by (simp add: system_apply_replica_permit_preserves_receipts)
  qed (auto simp: system_set_cs_observer_def system_hand_over_primary_def
                  system_recover_from_store_def system_restart_from_store_def
                  system_complete_relocation_handoff_def)
  then show "sys_history st \<subseteq> sys_history st'" and "sys_ack_history st \<subseteq> sys_ack_history st'"
    by simp_all
qed

lemma system_step_preserves_history_sets_ok:
  assumes inv: "system_history_sets_ok st" and wr: "system_write_receipts_ok st"
    and step: "system_step st st'"
  shows "system_history_sets_ok st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_primary_write_locked req pt)
  show ?thesis
  proof (cases "primary_write_ok (sys_primary st) req")
    case True
    then show ?thesis
      using sys_primary_write_locked inv
      by (auto simp: system_history_sets_ok_def system_apply_primary_write_history
                     system_apply_primary_write_accept
                     system_apply_primary_write_preserves_receipt_fields)
  next
    case False
    then show ?thesis
      using sys_primary_write_locked inv
      by (simp add: system_history_sets_ok_def system_apply_primary_write_history
                    system_apply_primary_write_reject
                    system_apply_primary_write_preserves_receipt_fields)
  qed
next
  case (sys_ack_write w)
  then obtain rop where "sys_replications st w = Some rop"
    using system_ack_ok_operation by blast
  then have "w \<in> sys_accepted_writes st"
    using wr by (auto simp: system_write_receipts_ok_def)
  then show ?thesis using sys_ack_write inv by (auto simp: system_history_sets_ok_def)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using inv by (simp add: system_history_sets_ok_def system_apply_replica_permit_preserves_receipts)
qed (use inv in \<open>auto simp: system_history_sets_ok_def system_set_cs_observer_def
                           system_hand_over_primary_def system_recover_from_store_def
                           system_restart_from_store_def system_complete_relocation_handoff_def\<close>)

lemma system_reachable_history_sets_ok:
  "system_reachable st \<Longrightarrow> system_history_sets_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_history_sets_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_history_sets_ok system_reachable_write_receipts_ok by blast
qed

text \<open>
  The master raises the index's primary term when it initializes a primary
  and when an active primary fails
  (\<^verbatim>\<open>IndexMetadataUpdater.java:53-56, 90-97\<close>). A shard starts at the index's
  term (\<^verbatim>\<open>IndexShard.java:464-465\<close>), and a promoted replica bumps to the new
  term before it enters primary mode (\<^verbatim>\<open>IndexShard.java:727-741\<close>). So the
  node enters primary mode only at a term above every term in the history,
  and while it stays in primary mode each write takes the next seqno. No two
  writes in the history share a seqno and a term.
\<close>

definition history_unique :: "write_receipt set \<Rightarrow> bool" where
  "history_unique H \<longleftrightarrow>
     (\<forall>w \<in> H. \<forall>w' \<in> H. wr_seq_no w = wr_seq_no w' \<longrightarrow> wr_term w = wr_term w' \<longrightarrow> w = w')"

definition history_terms_below :: "write_receipt set \<Rightarrow> primary_term \<Rightarrow> bool" where
  "history_terms_below H t \<longleftrightarrow> (\<forall>w \<in> H. wr_term w < t)"

definition history_terms_at_most :: "write_receipt set \<Rightarrow> primary_term \<Rightarrow> bool" where
  "history_terms_at_most H t \<longleftrightarrow> (\<forall>w \<in> H. wr_term w \<le> t)"

definition history_seqs_at_term :: "write_receipt set \<Rightarrow> primary_term \<Rightarrow> seq_no \<Rightarrow> bool" where
  "history_seqs_at_term H t m \<longleftrightarrow> (\<forall>w \<in> H. wr_term w = t \<longrightarrow> wr_seq_no w \<le> m)"

lemma history_preds_empty [simp]:
  "history_unique {}" "history_terms_below {} t" "history_terms_at_most {} t"
  "history_seqs_at_term {} t m"
  by (simp_all add: history_unique_def history_terms_below_def history_terms_at_most_def
                    history_seqs_at_term_def)

lemma history_preds_insert [simp]:
  "history_terms_below (insert w H) t \<longleftrightarrow> wr_term w < t \<and> history_terms_below H t"
  "history_terms_at_most (insert w H) t \<longleftrightarrow> wr_term w \<le> t \<and> history_terms_at_most H t"
  "history_seqs_at_term (insert w H) t m \<longleftrightarrow>
     (wr_term w = t \<longrightarrow> wr_seq_no w \<le> m) \<and> history_seqs_at_term H t m"
  by (auto simp: history_terms_below_def history_terms_at_most_def history_seqs_at_term_def)

lemma history_terms_at_most_mono:
  "history_terms_at_most H t \<Longrightarrow> t \<le> t' \<Longrightarrow> history_terms_at_most H t'"
  by (auto simp: history_terms_at_most_def)

lemma history_terms_below_of_at_most:
  "history_terms_at_most H t \<Longrightarrow> t < t' \<Longrightarrow> history_terms_below H t'"
  by (auto simp: history_terms_at_most_def history_terms_below_def)

lemma history_terms_at_most_of_below:
  "history_terms_below H t \<Longrightarrow> history_terms_at_most H t"
  by (auto simp: history_terms_at_most_def history_terms_below_def)

lemma history_seqs_at_term_of_below:
  "history_terms_below H t \<Longrightarrow> history_seqs_at_term H t m"
  by (auto simp: history_terms_below_def history_seqs_at_term_def)

lemma history_seqs_at_term_mono:
  "history_seqs_at_term H t m \<Longrightarrow> m \<le> m' \<Longrightarrow> history_seqs_at_term H t m'"
  by (auto simp: history_seqs_at_term_def)

text \<open>
  Besides those bounds the invariant records why each entry to primary mode
  is at a fresh term: an idle promotion's term is above the history; an acting
  copy out of primary mode with no promotion has an operation term above the
  history; and while the master's primary is initializing, its term is above
  the history, the node's operation term in primary mode, and the term of an
  idle promotion.
\<close>

definition system_history_terms_ok :: "system_state \<Rightarrow> bool" where
  "system_history_terms_ok st \<longleftrightarrow>
     history_unique (sys_history st)
     \<and> history_terms_at_most (sys_history st) (srv_primary_term (sys_routing st))
     \<and> history_terms_at_most (sys_history st) (pts_operation (sys_terms st))
     \<and> (rt_primary_mode (sys_tracker st) \<longrightarrow>
          history_seqs_at_term (sys_history st) (pts_operation (sys_terms st))
            (lcp_max_seq_no (pes_lcp (sys_primary st))))
     \<and> (\<forall>pps. sys_promotion st = Some pps \<longrightarrow> pps_phase pps = Promotion_idle \<longrightarrow>
          \<not> rt_primary_mode (sys_tracker st)
          \<and> history_terms_below (sys_history st) (pps_primary_term pps))
     \<and> (sys_primary_aid st \<noteq> None \<longrightarrow> \<not> rt_primary_mode (sys_tracker st) \<longrightarrow>
          sys_promotion st = None \<longrightarrow>
          history_terms_below (sys_history st) (pts_operation (sys_terms st)))
     \<and> (\<forall>b. srv_primary (sys_routing st) = Some b \<longrightarrow> b \<in> system_initializing_copies st \<longrightarrow>
          history_terms_below (sys_history st) (srv_primary_term (sys_routing st))
          \<and> (rt_primary_mode (sys_tracker st) \<longrightarrow>
               pts_operation (sys_terms st) < srv_primary_term (sys_routing st))
          \<and> (\<forall>pps. sys_promotion st = Some pps \<longrightarrow> pps_phase pps = Promotion_idle \<longrightarrow>
               pps_primary_term pps < srv_primary_term (sys_routing st)))
     \<and> (rt_in_sync (srv_tracker (sys_routing st)) = {} \<longrightarrow> sys_history st = {})"

lemma system_history_terms_ok_initial:
  "system_history_terms_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_history_terms_ok_def system_initial_def replication_tracker_initial_def)

abbreviation routing_initializing :: "shard_routing_view \<Rightarrow> allocation_id set" where
  "routing_initializing R \<equiv> srv_assigned R - srv_serving R - srv_failed R"

lemma fail_shard_copy_initializing:
  "routing_initializing (fail_shard_copy aid modify_step outcome R) \<subseteq> routing_initializing R"
  by (auto simp: fail_shard_copy_def)

lemma fail_and_promote_initializing:
  "routing_initializing (fail_and_promote aid choice modify_step outcome R)
     \<subseteq> routing_initializing R"
  using fail_shard_copy_initializing[of aid modify_step outcome R] by simp

lemma fail_copies_in_turn_initializing:
  "routing_initializing (fail_copies_in_turn aids choice modify_step outcome R)
     \<subseteq> routing_initializing R"
proof (induction aids arbitrary: R)
  case Nil
  then show ?case by simp
next
  case (Cons a aids)
  have "routing_initializing (fail_copies_in_turn aids choice modify_step outcome
          (fail_and_promote a (choice a) modify_step outcome R))
        \<subseteq> routing_initializing (fail_and_promote a (choice a) modify_step outcome R)"
    by (rule Cons.IH)
  then show ?case
    using fail_and_promote_initializing[of a "choice a" modify_step outcome R] by auto
qed

lemma fail_node_copies_initializing:
  "routing_initializing (fail_node_copies aids choice modify_step outcome R)
     \<subseteq> routing_initializing R"
  using fail_copies_in_turn_initializing[where aids = aids and choice = choice
          and modify_step = modify_step and outcome = outcome and R = R]
  by (simp add: fail_node_copies_def Let_def)

lemma unassign_shard_copy_initializing:
  "routing_initializing (unassign_shard_copy aid modify_step outcome R)
     \<subseteq> routing_initializing R"
  by (auto simp: unassign_shard_copy_def)

text \<open>
  The master makes a copy its initializing primary only by raising the term;
  otherwise an initializing primary was already one, at the same term.
\<close>

lemma system_step_initializing_primary:
  assumes step: "system_step st st'"
    and prim: "srv_primary (sys_routing st') = Some b"
    and init: "b \<in> system_initializing_copies st'"
  shows "srv_primary_term (sys_routing st) < srv_primary_term (sys_routing st')
         \<or> srv_primary (sys_routing st) = Some b \<and> b \<in> system_initializing_copies st
           \<and> srv_primary_term (sys_routing st') = srv_primary_term (sys_routing st)"
  using step
proof (cases rule: system_step_routing_cases)
  case same
  then show ?thesis using prim init by (simp add: system_initializing_copies_def)
next
  case cluster
  then obtain c where "sys_routing st' = (sys_routing st)\<lparr>srv_cluster := c\<rparr>" by blast
  then show ?thesis using prim init by (simp add: system_initializing_copies_def)
next
  case (initialize_replica aid p)
  then show ?thesis using prim init by (auto simp: system_initializing_copies_def)
next
  case (initialize_primary aid)
  then show ?thesis by simp
next
  case (initialize_existing_primary aid)
  then show ?thesis by simp
next
  case (start aid)
  then show ?thesis using prim init by (auto simp: system_initializing_copies_def)
next
  case (start_relocation target source)
  then show ?thesis
    using prim init by (auto simp: system_initializing_copies_def start_primary_relocation_def)
next
  case complete_relocation
  then show ?thesis
    using prim init
    by (auto simp: system_initializing_copies_def complete_primary_relocation_def
             split: option.splits)
next
  case (fail aid choice modify_step outcome)
  show ?thesis
  proof (cases "srv_primary (sys_routing st) = Some b")
    case True
    have "b \<in> system_initializing_copies st"
      using init fail
        fail_and_promote_initializing[of aid choice modify_step outcome "sys_routing st"]
      by (auto simp: system_initializing_copies_def)
    moreover have "srv_primary_term (sys_routing st) \<le> srv_primary_term (sys_routing st')"
      using fail fail_and_promote_term(1) by simp
    ultimately show ?thesis
      using True
      by (cases "srv_primary_term (sys_routing st) = srv_primary_term (sys_routing st')") auto
  next
    case False
    have "srv_primary (fail_and_promote aid choice modify_step outcome (sys_routing st)) = Some b"
      using prim fail by simp
    from fail_and_promote_new_primary[OF this False] fail show ?thesis by simp
  qed
next
  case (fail_node aids choice modify_step outcome)
  show ?thesis
  proof (cases "srv_primary (sys_routing st) = Some b")
    case True
    have "b \<in> system_initializing_copies st"
      using init fail_node
        fail_node_copies_initializing[of aids choice modify_step outcome "sys_routing st"]
      by (auto simp: system_initializing_copies_def)
    moreover have "srv_primary_term (sys_routing st) \<le> srv_primary_term (sys_routing st')"
      using fail_node fail_node_copies_term(1) by simp
    ultimately show ?thesis
      using True
      by (cases "srv_primary_term (sys_routing st) = srv_primary_term (sys_routing st')") auto
  next
    case False
    have "srv_primary (fail_node_copies aids choice modify_step outcome (sys_routing st)) = Some b"
      using prim fail_node by simp
    from fail_node_copies_new_primary[OF this False] fail_node show ?thesis by simp
  qed
next
  case (unassign aid modify_step outcome)
  have "srv_primary (unassign_shard_copy aid modify_step outcome (sys_routing st)) = Some b"
    using prim unassign by simp
  then have "srv_primary (sys_routing st) = Some b" by (rule removal_keeps_primary(2))
  moreover have "b \<in> system_initializing_copies st"
    using init unassign
      unassign_shard_copy_initializing[of aid modify_step outcome "sys_routing st"]
    by (auto simp: system_initializing_copies_def)
  ultimately show ?thesis using unassign by simp
qed

text \<open>
  A step that leaves the history, the node's terms, its primary mode, its max
  seqno, the acting copy and any idle promotion alone keeps the invariant,
  whatever it does to the routing.
\<close>

lemma system_history_terms_ok_frame:
  assumes inv: "system_history_terms_ok st"
    and terms: "system_terms_ok st" and g: "system_guarantee_holds st"
    and step: "system_step st st'"
    and same: "sys_history st' = sys_history st" "sys_terms st' = sys_terms st"
      "rt_primary_mode (sys_tracker st') = rt_primary_mode (sys_tracker st)"
      "lcp_max_seq_no (pes_lcp (sys_primary st')) = lcp_max_seq_no (pes_lcp (sys_primary st))"
      "sys_primary_aid st' = sys_primary_aid st"
    and prom: "(sys_promotion st' = None \<longrightarrow> sys_promotion st = None)
      \<and> (\<forall>pps. sys_promotion st' = Some pps \<longrightarrow> pps_phase pps = Promotion_idle \<longrightarrow>
           sys_promotion st = Some pps)"
  shows "system_history_terms_ok st'"
proof -
  let ?H = "sys_history st"
  let ?R = "srv_primary_term (sys_routing st)"
  let ?R' = "srv_primary_term (sys_routing st')"
  have mono: "?R \<le> ?R'" by (rule system_step_routing_term_mono[OF step])
  have op_le: "pts_operation (sys_terms st) \<le> ?R"
    using terms g
    by (auto simp: system_terms_ok_def system_guarantee_holds_def primary_terms_well_formed_def)
  have pps_le: "pps_primary_term pps \<le> ?R" if "sys_promotion st = Some pps" for pps
    using terms that by (simp add: system_terms_ok_def)
  have at_most: "history_terms_at_most ?H ?R" using inv by (simp add: system_history_terms_ok_def)
  have c5: "history_terms_at_most ?H ?R'" using at_most mono by (rule history_terms_at_most_mono)
  have c10: "history_terms_below ?H ?R'
             \<and> (rt_primary_mode (sys_tracker st) \<longrightarrow> pts_operation (sys_terms st) < ?R')
             \<and> (\<forall>pps. sys_promotion st' = Some pps \<longrightarrow> pps_phase pps = Promotion_idle \<longrightarrow>
                  pps_primary_term pps < ?R')"
    if prim: "srv_primary (sys_routing st') = Some b"
      and init: "b \<in> system_initializing_copies st'" for b
    using system_step_initializing_primary[OF step prim init]
  proof
    assume lt: "?R < ?R'"
    have "pps_primary_term pps < ?R'"
      if "sys_promotion st' = Some pps" "pps_phase pps = Promotion_idle" for pps
    proof -
      from prom that have "sys_promotion st = Some pps" by blast
      from pps_le[OF this] lt show ?thesis by simp
    qed
    then show ?thesis using history_terms_below_of_at_most[OF at_most lt] op_le lt by auto
  next
    assume old: "srv_primary (sys_routing st) = Some b \<and> b \<in> system_initializing_copies st
                 \<and> ?R' = ?R"
    then show ?thesis using inv prom by (auto simp: system_history_terms_ok_def)
  qed
  have c11: "?H = {}" if "rt_in_sync (srv_tracker (sys_routing st')) = {}"
    using system_step_master_in_sync_nonempty[OF step] that inv
    by (auto simp: system_history_terms_ok_def)
  have c8: "\<not> rt_primary_mode (sys_tracker st) \<and> history_terms_below ?H (pps_primary_term pps)"
    if "sys_promotion st' = Some pps" "pps_phase pps = Promotion_idle" for pps
  proof -
    from prom that have "sys_promotion st = Some pps" by blast
    with that(2) inv show ?thesis by (simp add: system_history_terms_ok_def)
  qed
  have c9: "history_terms_below ?H (pts_operation (sys_terms st))"
    if "sys_primary_aid st \<noteq> None" "\<not> rt_primary_mode (sys_tracker st)"
      "sys_promotion st' = None"
  proof -
    from prom that(3) have "sys_promotion st = None" by blast
    with that(1,2) inv show ?thesis by (simp add: system_history_terms_ok_def)
  qed
  from inv have base: "history_unique ?H"
    "history_terms_at_most ?H (pts_operation (sys_terms st))"
    "rt_primary_mode (sys_tracker st) \<longrightarrow>
       history_seqs_at_term ?H (pts_operation (sys_terms st))
         (lcp_max_seq_no (pes_lcp (sys_primary st)))"
    by (simp_all add: system_history_terms_ok_def)
  show ?thesis
    unfolding system_history_terms_ok_def same
    apply (intro conjI)
           apply (rule base(1))
          apply (rule c5)
         apply (rule base(2))
        apply (rule base(3))
       apply (use c8 in blast)
      apply (use c9 in blast)
     apply (use c10 in blast)
    apply (use c11 in blast)
    done
qed

lemma bump_terms_under_block_operation:
  assumes "primary_terms_well_formed terms"
    and "bump_terms_under_block new_term terms permits = Some (terms', permits')"
  shows "pts_operation terms' = new_term"
  using assms
  by (auto simp: bump_terms_under_block_def begin_primary_term_bump_def
                 apply_operation_primary_term_def primary_terms_well_formed_def
           split: option.splits if_splits)

lemma activate_primary_mode_mode:
  assumes "activate_primary_mode aid lcp tracker = Some tracker'"
  shows "\<not> rt_primary_mode tracker" and "rt_primary_mode tracker'"
  using assms
  by (auto simp: activate_primary_mode_def update_local_checkpoint_def add_in_sync_def
                 clear_pending_in_sync_def advance_global_checkpoint_def Let_def
           split: if_splits)

lemma activate_with_primary_context_mode:
  "rt_primary_mode (activate_with_primary_context tracker)"
  by (simp add: activate_with_primary_context_def advance_global_checkpoint_def Let_def)

lemma handoff_keeps_primary_mode:
  "start_relocation_handoff tracker = Some tracker' \<Longrightarrow>
   rt_primary_mode tracker' = rt_primary_mode tracker"
  "abort_relocation_handoff tracker = Some tracker' \<Longrightarrow>
   rt_primary_mode tracker' = rt_primary_mode tracker"
  by (auto simp: start_relocation_handoff_def abort_relocation_handoff_def split: if_splits)

lemma resync_steps_not_idle:
  "pps_phase pps = Promotion_resyncing \<Longrightarrow> pps_phase (resync_send_one pps) \<noteq> Promotion_idle"
  "pps_phase pps = Promotion_resyncing \<Longrightarrow> pps_phase (resync_ack_one sn pps) \<noteq> Promotion_idle"
  "pps_phase pps = Promotion_resyncing \<Longrightarrow>
   pps_phase (complete_primary_replica_sync pps) \<noteq> Promotion_idle"
  by (auto simp: resync_send_one_def resync_ack_one_def complete_primary_replica_sync_def
           split: list.splits)

lemma system_apply_primary_write_preserves_promotion:
  "sys_promotion (system_apply_primary_write req pt st) = sys_promotion st"
  by (simp add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_step_preserves_history_terms_ok:
  assumes inv: "system_history_terms_ok st"
    and terms: "system_terms_ok st" and g: "system_guarantee_holds st"
    and unstarted: "system_unstarted_ok st" and reloc: "system_relocation_ok st"
    and step: "system_step st st'"
  shows "system_history_terms_ok st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_start_promotion aid)
  have f: "sys_history st' = sys_history st" "sys_routing st' = sys_routing st"
    "sys_terms st' = sys_terms st" "\<not> rt_primary_mode (sys_tracker st')"
    "sys_promotion st' = Some (primary_promotion_initial (srv_primary_term (sys_routing st)))"
    "sys_primary_aid st' = Some aid"
    using sys_start_promotion by (simp_all add: system_hand_over_primary_def)
  have serving: "srv_primary (sys_routing st) = Some aid" "aid \<in> srv_serving (sys_routing st)"
    using sys_start_promotion by simp_all
  have "pts_operation (sys_terms st) < srv_primary_term (sys_routing st)"
    using sys_start_promotion g
    by (auto simp: system_guarantee_holds_def primary_terms_well_formed_def)
  moreover have "history_terms_at_most (sys_history st) (pts_operation (sys_terms st))"
    using inv by (simp add: system_history_terms_ok_def)
  ultimately have below: "history_terms_below (sys_history st) (srv_primary_term (sys_routing st))"
    using history_terms_below_of_at_most by blast
  show ?thesis
    using inv f serving below
    by (auto simp: system_history_terms_ok_def system_initializing_copies_def
                   primary_promotion_initial_def)
next
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  have wf: "primary_terms_well_formed (sys_terms st)"
    using g by (simp add: system_guarantee_holds_def)
  from sys_promotion_activate have bump:
    "bump_terms_under_block (pps_primary_term pps) (sys_terms st) (sys_permits st) =
       Some (terms', permits')"
    and act: "activate_primary_mode aid (lcp_processed_checkpoint (pes_lcp (sys_primary st)))
                (sys_tracker st) = Some tracker1"
    and notif: "update_local_checkpoint_may_notify aid
                  (lcp_processed_checkpoint (fill_seq_no_gaps_lcp (pes_lcp (sys_primary st))))
                  tracker1 = Some tracker'"
    and prom: "sys_promotion st = Some pps" "pps_phase pps = Promotion_idle"
    by simp_all
  have op': "pts_operation terms' = pps_primary_term pps"
    by (rule bump_terms_under_block_operation[OF wf bump])
  have pm': "rt_primary_mode tracker'"
    using activate_primary_mode_mode(2)[OF act] notify_keeps_flags(1)[OF notif] by simp
  have f: "sys_history st' = sys_history st" "sys_routing st' = sys_routing st"
    "sys_terms st' = terms'" "sys_tracker st' = tracker'"
    "lcp_max_seq_no (pes_lcp (sys_primary st')) = lcp_max_seq_no (pes_lcp (sys_primary st))"
    "sys_promotion st' = Some (start_primary_replica_sync (rt_global_checkpoint tracker' + 1)
                                 (lcp_max_seq_no (pes_lcp (sys_primary st))) pps)"
    "sys_primary_aid st' = sys_primary_aid st"
    using sys_promotion_activate by simp_all
  have phase': "pps_phase (start_primary_replica_sync (rt_global_checkpoint tracker' + 1)
                  (lcp_max_seq_no (pes_lcp (sys_primary st))) pps) = Promotion_resyncing"
    by (rule start_resync_from_idle(1)[OF prom(2)])
  have below: "history_terms_below (sys_history st) (pps_primary_term pps)"
    using inv prom by (simp add: system_history_terms_ok_def)
  show ?thesis
    using inv f op' pm' phase' prom below
      history_terms_at_most_of_below[OF below] history_seqs_at_term_of_below[OF below]
    by (auto simp: system_history_terms_ok_def system_initializing_copies_def)
next
  case (sys_relocation_complete_handoff rel source)
  have pm: "rt_primary_mode (sys_tracker st)"
    using reloc sys_relocation_complete_handoff by (auto simp: system_relocation_ok_def)
  have f: "sys_history st' = sys_history st" "sys_routing st' = sys_routing st"
    "sys_terms st' = sys_terms st" "rt_primary_mode (sys_tracker st')"
    "sys_primary st' = sys_primary st" "sys_promotion st' = None"
    "sys_primary_aid st' = Some (rel_target rel)"
    using sys_relocation_complete_handoff
    by (simp_all add: system_complete_relocation_handoff_def activate_with_primary_context_mode)
  show ?thesis
    using inv f pm by (auto simp: system_history_terms_ok_def system_initializing_copies_def)
next
  case (sys_recover_from_store aid)
  have "sys_history st = {}"
    using inv sys_recover_from_store by (simp add: system_history_terms_ok_def)
  then have f: "sys_history st' = {}" "\<not> rt_primary_mode (sys_tracker st')"
    "sys_promotion st' = None"
    using sys_recover_from_store
    by (simp_all add: system_recover_from_store_def replication_tracker_initial_def)
  then show ?thesis by (simp add: system_history_terms_ok_def)
next
  case (sys_restart_from_store aid locs)
  have below: "history_terms_below (sys_history st) (srv_primary_term (sys_routing st))"
    using inv sys_restart_from_store by (auto simp: system_history_terms_ok_def)
  have f: "sys_history st' = sys_history st" "sys_routing st' = sys_routing st"
    "pts_operation (sys_terms st') = srv_primary_term (sys_routing st)"
    "\<not> rt_primary_mode (sys_tracker st')" "sys_promotion st' = None"
    using sys_restart_from_store
    by (simp_all add: system_restart_from_store_def replication_tracker_initial_def
                      primary_terms_initial_def)
  show ?thesis
    using inv f below history_terms_at_most_of_below[OF below]
    by (auto simp: system_history_terms_ok_def system_initializing_copies_def)
next
  case (sys_crash_primary p)
  have f: "sys_history st' = sys_history st" "sys_routing st' = sys_routing st"
    "sys_terms st' = sys_terms st" "\<not> rt_primary_mode (sys_tracker st')"
    "sys_promotion st' = None" "sys_primary_aid st' = None"
    using sys_crash_primary by (simp_all add: replication_tracker_initial_def)
  show ?thesis
    using inv f by (auto simp: system_history_terms_ok_def system_initializing_copies_def)
next
  case (sys_primary_write_locked req pt)
  have pm: "rt_primary_mode (sys_tracker st)" and pt: "pt = pts_operation (sys_terms st)"
    and st': "st' = system_apply_primary_write req pt st"
    using sys_primary_write_locked by simp_all
  show ?thesis
  proof (cases "primary_write_ok (sys_primary st) req")
    case False
    show ?thesis
      by (rule system_history_terms_ok_frame[OF inv terms g step])
         (simp_all add: st' False system_apply_primary_write_history
                        system_apply_primary_write_reject
                        system_apply_primary_write_preserves_terms
                        system_apply_primary_write_preserves_tracker
                        system_apply_primary_write_preserves_promotion
                        system_apply_primary_write_preserves_allocation_fields)
  next
    case True
    let ?m = "lcp_max_seq_no (pes_lcp (sys_primary st))"
    let ?w = "write_receipt_of req pt (?m + 1) (primary_assigned_version req (sys_primary st))"
    have f: "sys_history st' = insert ?w (sys_history st)" "sys_routing st' = sys_routing st"
      "sys_terms st' = sys_terms st" "sys_tracker st' = sys_tracker st"
      "lcp_max_seq_no (pes_lcp (sys_primary st')) = ?m + 1"
      "sys_promotion st' = sys_promotion st" "sys_primary_aid st' = sys_primary_aid st"
      using True
      by (simp_all add: st' system_apply_primary_write_history system_apply_primary_write_accept
                        apply_primary_accept_max_seq_no
                        system_apply_primary_write_preserves_terms
                        system_apply_primary_write_preserves_tracker
                        system_apply_primary_write_preserves_promotion
                        system_apply_primary_write_preserves_allocation_fields)
    have w: "wr_seq_no ?w = ?m + 1" "wr_term ?w = pts_operation (sys_terms st)"
      using pt by (simp_all add: write_receipt_of_def)
    have seqs: "history_seqs_at_term (sys_history st) (pts_operation (sys_terms st)) ?m"
      using inv pm by (simp add: system_history_terms_ok_def)
    then have seqs': "history_seqs_at_term (sys_history st) (pts_operation (sys_terms st)) (?m + 1)"
      by (rule history_seqs_at_term_mono) simp
    have unique: "history_unique (insert ?w (sys_history st))"
      using inv seqs w
      by (auto simp: system_history_terms_ok_def history_unique_def history_seqs_at_term_def)
    have op_le: "pts_operation (sys_terms st) \<le> srv_primary_term (sys_routing st)"
      using terms g
      by (auto simp: system_terms_ok_def system_guarantee_holds_def primary_terms_well_formed_def)
    have in_sync: "rt_in_sync (srv_tracker (sys_routing st)) \<noteq> {}"
      using unstarted pm by (auto simp: system_unstarted_ok_def)
    show ?thesis
      using inv f pm w seqs' op_le unique in_sync
      by (auto simp: system_history_terms_ok_def system_initializing_copies_def)
  qed
next
  case (sys_tracker_activate_primary primary_aid local_checkpoint tracker')
  then have act: "activate_primary_mode primary_aid local_checkpoint (sys_tracker st) =
                    Some tracker'" by simp
  have below: "history_terms_below (sys_history st) (pts_operation (sys_terms st))"
    using inv sys_tracker_activate_primary activate_primary_mode_mode(1)[OF act]
    by (simp add: system_history_terms_ok_def)
  have f: "sys_history st' = sys_history st" "sys_routing st' = sys_routing st"
    "sys_terms st' = sys_terms st" "sys_primary st' = sys_primary st"
    "sys_promotion st' = None" "sys_primary_aid st' = Some primary_aid"
    using sys_tracker_activate_primary by simp_all
  have serving: "srv_primary (sys_routing st) = Some primary_aid"
    "primary_aid \<in> srv_serving (sys_routing st)"
    using sys_tracker_activate_primary by simp_all
  show ?thesis
    using inv f serving below history_seqs_at_term_of_below[OF below]
    by (auto simp: system_history_terms_ok_def system_initializing_copies_def)
next
  case (sys_recovery_initiate_tracking aid rr tracker')
  then have pm: "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using initiate_tracking_keeps(5) by blast
  show ?thesis
    by (rule system_history_terms_ok_frame[OF inv terms g step])
       (use sys_recovery_initiate_tracking pm in simp_all)
next
  case (sys_recovery_mark_in_sync aid rr tracker' waiting)
  then have pm: "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using begin_mark_keeps_flags(1) by blast
  show ?thesis
    by (rule system_history_terms_ok_frame[OF inv terms g step])
       (use sys_recovery_mark_in_sync pm in simp_all)
next
  case (sys_relocation_start_handoff rel source tracker')
  then have pm: "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using handoff_keeps_primary_mode(1) by blast
  show ?thesis
    by (rule system_history_terms_ok_frame[OF inv terms g step])
       (use sys_relocation_start_handoff pm in simp_all)
next
  case (sys_relocation_abort_handoff rel tracker' permits')
  then have pm: "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using handoff_keeps_primary_mode(2) by blast
  show ?thesis
    by (rule system_history_terms_ok_frame[OF inv terms g step])
       (use sys_relocation_abort_handoff pm in simp_all)
next
  case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
  then have pm: "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using notify_keeps_flags(1) by blast
  show ?thesis
    by (rule system_history_terms_ok_frame[OF inv terms g step])
       (use sys_tracker_lcp_may_notify pm in simp_all)
next
  case (sys_tracker_update_from_master version tracker')
  then have pm: "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using update_from_master_keeps_flags by blast
  show ?thesis
    by (rule system_history_terms_ok_frame[OF inv terms g step])
       (use sys_tracker_update_from_master pm in simp_all)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have st': "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  show ?thesis
    by (rule system_history_terms_ok_frame[OF inv terms g step])
       (simp_all add: st' system_apply_replica_permit_preserves_receipts
                      system_apply_replica_permit_preserves_terms
                      system_apply_replica_permit_preserves_tracker
                      system_apply_steps_preserve_routing_promotion
                      system_apply_replica_permit_preserves_allocation_fields)
qed (rule system_history_terms_ok_frame[OF inv terms g step];
     simp add: system_set_cs_observer_def interrupt_keeps_flags remove_in_sync_def
               resync_steps_not_idle)+

lemma system_reachable_history_terms_ok:
  "system_reachable st \<Longrightarrow> system_history_terms_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_history_terms_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_history_terms_ok system_reachable_terms_ok
      system_reachable_guarantee system_reachable_unstarted_ok system_reachable_relocation_ok
    by blast
qed

text \<open>
  A copy starts taking writes when its tracker enters primary mode: a promoted
  copy at the promotion's term, a restarted or recovered copy at its operation
  term (\<^verbatim>\<open>IndexShard.java:727-741\<close>, \<^verbatim>\<open>:464-465\<close>).
\<close>

lemma system_step_enters_primary_mode:
  assumes g: "system_guarantee_holds st" and reloc: "system_relocation_ok st"
    and step: "system_step st st'"
    and before: "\<not> rt_primary_mode (sys_tracker st)"
    and after: "rt_primary_mode (sys_tracker st')"
  shows "sys_history st' = sys_history st
         \<and> ((\<exists>pps. sys_promotion st = Some pps \<and> pps_phase pps = Promotion_idle
               \<and> pts_operation (sys_terms st') = pps_primary_term pps)
            \<or> (sys_primary_aid st \<noteq> None \<and> sys_promotion st = None
               \<and> sys_terms st' = sys_terms st))"
  using step
proof (cases rule: system_step.cases)
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  have wf: "primary_terms_well_formed (sys_terms st)"
    using g by (simp add: system_guarantee_holds_def)
  have "pts_operation terms' = pps_primary_term pps"
    using sys_promotion_activate by (simp add: bump_terms_under_block_operation[OF wf])
  then show ?thesis using sys_promotion_activate by simp
next
  case (sys_tracker_activate_primary primary_aid local_checkpoint tracker')
  then show ?thesis by simp
next
  case (sys_recovery_initiate_tracking aid rr tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using initiate_tracking_keeps(5) by blast
  with sys_recovery_initiate_tracking before after show ?thesis by simp
next
  case (sys_recovery_mark_in_sync aid rr tracker' waiting)
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using begin_mark_keeps_flags(1) by blast
  with sys_recovery_mark_in_sync before after show ?thesis by simp
next
  case (sys_relocation_start_handoff rel source tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using handoff_keeps_primary_mode(1) by blast
  with sys_relocation_start_handoff before after show ?thesis by simp
next
  case (sys_relocation_complete_handoff rel source)
  then show ?thesis using before reloc by (auto simp: system_relocation_ok_def)
next
  case (sys_relocation_abort_handoff rel tracker' permits')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using handoff_keeps_primary_mode(2) by blast
  with sys_relocation_abort_handoff before after show ?thesis by simp
next
  case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using notify_keeps_flags(1) by blast
  with sys_tracker_lcp_may_notify before after show ?thesis by simp
next
  case (sys_tracker_update_from_master version tracker')
  then have "rt_primary_mode tracker' = rt_primary_mode (sys_tracker st)"
    using update_from_master_keeps_flags by blast
  with sys_tracker_update_from_master before after show ?thesis by simp
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using before after by (simp add: system_apply_replica_permit_preserves_tracker)
next
  case (sys_primary_write_locked req pt)
  then show ?thesis using before by simp
qed (use before after in \<open>simp_all add: system_set_cs_observer_def interrupt_keeps_flags
                                    remove_in_sync_def system_hand_over_primary_def
                                    system_recover_from_store_def system_restart_from_store_def
                                    replication_tracker_initial_def\<close>)

subsection \<open>Every version a copy holds names a write in the history (M103)\<close>

text \<open>
  Each version in a version map, each Lucene doc value and each index or
  delete operation in a translog, on the acting primary, on every replica
  engine and in every store, is the version or the operation of a write in the
  history. The primary writes them from the write's own receipt
  (\<^verbatim>\<open>InternalEngine.index\<close>, \<^verbatim>\<open>delete\<close>), a replica applies a replicated
  write's own operation, and a restart replays the operations of its store.
  The other steps copy, sync, filter or reopen what a copy holds. A no-op
  names no document.
\<close>

definition version_in_history ::
  "write_receipt set \<Rightarrow> document_id \<Rightarrow> live_version_value \<Rightarrow> bool"
  where
  "version_in_history H d v \<longleftrightarrow> (\<exists>w \<in> H. wr_id w = d \<and> receipt_version w = v)"

definition versions_in_history ::
  "write_receipt set \<Rightarrow> (document_id \<Rightarrow> live_version_value option) \<Rightarrow> bool"
  where
  "versions_in_history H f \<longleftrightarrow> (\<forall>d v. f d = Some v \<longrightarrow> version_in_history H d v)"

definition translog_in_history :: "write_receipt set \<Rightarrow> translog \<Rightarrow> bool" where
  "translog_in_history H tr \<longleftrightarrow>
     (\<forall>loc tlop. tl_ops tr loc = Some tlop \<longrightarrow>
        (\<exists>s t. tlop = Translog_no_op s t) \<or> (\<exists>w \<in> H. tlop = receipt_translog_op w))"

definition lvm_in_history :: "write_receipt set \<Rightarrow> live_version_map \<Rightarrow> bool" where
  "lvm_in_history H m \<longleftrightarrow>
     versions_in_history H (vl_map (lvm_current m))
     \<and> versions_in_history H (vl_map (lvm_old m))
     \<and> versions_in_history H (lvm_tombstones m)"

definition lucene_in_history :: "write_receipt set \<Rightarrow> lucene_store \<Rightarrow> bool" where
  "lucene_in_history H s \<longleftrightarrow> versions_in_history H (lucene_version_of s)"

definition replica_in_history :: "write_receipt set \<Rightarrow> replica_engine_state \<Rightarrow> bool" where
  "replica_in_history H e \<longleftrightarrow>
     lvm_in_history H (res_version_map e) \<and> lucene_in_history H (res_lucene e)
     \<and> translog_in_history H (res_translog e)"

definition engine_in_history :: "write_receipt set \<Rightarrow> primary_engine_state \<Rightarrow> bool" where
  "engine_in_history H pes \<longleftrightarrow>
     lvm_in_history H (pes_version_map pes) \<and> lucene_in_history H (pes_lucene pes)
     \<and> translog_in_history H (pes_translog pes)"

definition store_in_history :: "write_receipt set \<Rightarrow> durable_baseline \<Rightarrow> bool" where
  "store_in_history H db \<longleftrightarrow>
     lucene_in_history H (db_lucene db) \<and> translog_in_history H (db_translog db)"

definition system_provenance_ok :: "system_state \<Rightarrow> bool" where
  "system_provenance_ok st \<longleftrightarrow>
     engine_in_history (sys_history st) (sys_primary st)
     \<and> (\<forall>aid. replica_in_history (sys_history st) (sys_replicas st aid))
     \<and> (\<forall>aid. store_in_history (sys_history st) (sys_stores st aid))"

lemma in_history_mono:
  assumes "H \<subseteq> H'"
  shows "versions_in_history H f \<Longrightarrow> versions_in_history H' f"
    and "translog_in_history H tr \<Longrightarrow> translog_in_history H' tr"
    and "lvm_in_history H m \<Longrightarrow> lvm_in_history H' m"
    and "lucene_in_history H s \<Longrightarrow> lucene_in_history H' s"
    and "replica_in_history H e \<Longrightarrow> replica_in_history H' e"
    and "engine_in_history H pes \<Longrightarrow> engine_in_history H' pes"
    and "store_in_history H db \<Longrightarrow> store_in_history H' db"
proof -
  have v: "versions_in_history H g \<Longrightarrow> versions_in_history H' g" for g
    using assms unfolding versions_in_history_def version_in_history_def by blast
  have t: "translog_in_history H x \<Longrightarrow> translog_in_history H' x" for x
    using assms unfolding translog_in_history_def by blast
  show "versions_in_history H f \<Longrightarrow> versions_in_history H' f" by (rule v)
  show "translog_in_history H tr \<Longrightarrow> translog_in_history H' tr" by (rule t)
  show "lvm_in_history H m \<Longrightarrow> lvm_in_history H' m"
    by (simp add: lvm_in_history_def v)
  show "lucene_in_history H s \<Longrightarrow> lucene_in_history H' s"
    by (simp add: lucene_in_history_def v)
  show "replica_in_history H e \<Longrightarrow> replica_in_history H' e"
    by (simp add: replica_in_history_def lvm_in_history_def lucene_in_history_def v t)
  show "engine_in_history H pes \<Longrightarrow> engine_in_history H' pes"
    by (simp add: engine_in_history_def lvm_in_history_def lucene_in_history_def v t)
  show "store_in_history H db \<Longrightarrow> store_in_history H' db"
    by (simp add: store_in_history_def lucene_in_history_def v t)
qed

lemma in_history_initial [simp]:
  "translog_in_history H translog_initial"
  "lvm_in_history H lvm_initial"
  "lucene_in_history H lucene_initial"
  "replica_in_history H replica_engine_initial"
  "engine_in_history H primary_engine_initial"
  "store_in_history H empty_store"
  by (simp_all add: translog_in_history_def translog_initial_def lvm_in_history_def
                    versions_in_history_def lvm_initial_def version_lookup_empty_def
                    lucene_in_history_def lucene_version_of_def lucene_initial_def
                    replica_in_history_def replica_engine_initial_def engine_in_history_def
                    primary_engine_initial_def store_in_history_def empty_store_def)

lemma translog_in_history_sync [simp]:
  "translog_in_history H (translog_sync_up_to loc tr) = translog_in_history H tr"
  by (simp add: translog_in_history_def translog_sync_up_to_def)

lemma translog_in_history_reopen [simp]:
  "translog_in_history H (translog_reopen tr) = translog_in_history H tr"
  by (simp add: translog_in_history_def)

lemma translog_in_history_durable:
  "translog_in_history H tr \<Longrightarrow> translog_in_history H (translog_durable tr)"
  by (auto simp: translog_in_history_def translog_durable_ops)

lemma translog_in_history_append:
  assumes "translog_in_history H tr"
    and "(\<exists>s t. tlop = Translog_no_op s t) \<or> (\<exists>w \<in> H. tlop = receipt_translog_op w)"
  shows "translog_in_history H (snd (translog_append tlop n tr))"
  using assms by (auto simp: translog_in_history_def translog_append_def Let_def)

lemma lucene_in_history_iff:
  "lucene_in_history H s \<longleftrightarrow>
     (\<forall>d m. lucene_meta s d = Some m \<longrightarrow>
        version_in_history H d (Index_version (ldm_seq_no m) (ldm_primary_term m) (ldm_version m)))"
proof
  assume l: "lucene_in_history H s"
  show "\<forall>d m. lucene_meta s d = Some m \<longrightarrow>
          version_in_history H d (Index_version (ldm_seq_no m) (ldm_primary_term m) (ldm_version m))"
  proof (intro allI impI)
    fix d m
    assume "lucene_meta s d = Some m"
    then have "lucene_version_of s d =
                 Some (Index_version (ldm_seq_no m) (ldm_primary_term m) (ldm_version m))"
      by (simp add: lucene_version_of_def)
    with l show "version_in_history H d
                   (Index_version (ldm_seq_no m) (ldm_primary_term m) (ldm_version m))"
      unfolding lucene_in_history_def versions_in_history_def by blast
  qed
next
  assume r: "\<forall>d m. lucene_meta s d = Some m \<longrightarrow>
               version_in_history H d
                 (Index_version (ldm_seq_no m) (ldm_primary_term m) (ldm_version m))"
  show "lucene_in_history H s"
    unfolding lucene_in_history_def versions_in_history_def
  proof (intro allI impI)
    fix d v
    assume "lucene_version_of s d = Some v"
    then obtain m where "lucene_meta s d = Some m"
      and "v = Index_version (ldm_seq_no m) (ldm_primary_term m) (ldm_version m)"
      by (auto simp: lucene_version_of_def split: option.splits)
    with r show "version_in_history H d v" by simp
  qed
qed

lemma lucene_in_history_index_doc:
  assumes "lucene_in_history H s"
    and "version_in_history H d (Index_version (ldm_seq_no m) (ldm_primary_term m) (ldm_version m))"
  shows "lucene_in_history H (lucene_index_doc d c m s)"
  using assms by (auto simp: lucene_in_history_iff lucene_index_doc_def lucene_index_def)

lemma lucene_in_history_delete:
  "lucene_in_history H s \<Longrightarrow> lucene_in_history H (lucene_delete d s)"
  by (auto simp: lucene_in_history_iff lucene_delete_def)

lemma lucene_in_history_same_meta:
  "lucene_meta s' = lucene_meta s \<Longrightarrow> lucene_in_history H s' = lucene_in_history H s"
  by (simp add: lucene_in_history_iff)

lemma lvm_in_history_put:
  assumes "lvm_in_history H m" and "version_in_history H d v"
  shows "lvm_in_history H (lvm_put_index d v m)"
    and "lvm_in_history H (lvm_put_delete d v m)"
    and "lvm_in_history H (lvm_maybe_put_index d v m)"
  using assms
  by (auto simp: lvm_in_history_def versions_in_history_def lvm_put_index_def
                 lvm_put_delete_def lvm_maybe_put_index_def)

lemma engine_in_history_fields [simp]:
  "engine_in_history H (pes\<lparr>pes_lcp := l\<rparr>) = engine_in_history H pes"
  "engine_in_history H (pes\<lparr>pes_auto_id := a\<rparr>) = engine_in_history H pes"
  "engine_in_history H (pes\<lparr>pes_translog := tr\<rparr>) \<longleftrightarrow>
     lvm_in_history H (pes_version_map pes) \<and> lucene_in_history H (pes_lucene pes)
     \<and> translog_in_history H tr"
  by (simp_all add: engine_in_history_def)

lemma replica_in_history_fields [simp]:
  "replica_in_history H (e\<lparr>res_msu := a, res_global_checkpoint := b\<rparr>) = replica_in_history H e"
  "replica_in_history H (replica_sync_translog loc e) = replica_in_history H e"
  by (simp_all add: replica_in_history_def)

lemma replica_in_history_of_primary [simp]:
  "replica_in_history H (replica_engine_of_primary pes gcp tr) \<longleftrightarrow>
     lvm_in_history H (pes_version_map pes) \<and> lucene_in_history H (pes_lucene pes)
     \<and> translog_in_history H tr"
  by (simp add: replica_in_history_def replica_engine_of_primary_def)

lemma engine_in_history_of_replica [simp]:
  "engine_in_history H (engine_of_replica e) \<longleftrightarrow> replica_in_history H e"
  by (simp add: engine_in_history_def replica_in_history_def engine_of_replica_def)

lemma store_in_history_translog_update [simp]:
  "store_in_history H (db\<lparr>db_translog := tr\<rparr>) \<longleftrightarrow>
     lucene_in_history H (db_lucene db) \<and> translog_in_history H tr"
  by (simp add: store_in_history_def)

lemma store_in_history_commit:
  assumes "engine_in_history H pes"
  shows "lucene_in_history H (db_lucene (primary_commit pes))"
    and "store_in_history H (primary_commit pes)"
proof -
  have meta: "lucene_meta (db_lucene (primary_commit pes)) = lucene_meta (pes_lucene pes)"
    by (simp add: primary_commit_def capture_baseline_def lucene_flush_def Let_def)
  have tr: "db_translog (primary_commit pes) = translog_durable (pes_translog pes)"
    by (simp add: primary_commit_def capture_baseline_def)
  show l: "lucene_in_history H (db_lucene (primary_commit pes))"
    using assms lucene_in_history_same_meta[OF meta]
    by (simp add: engine_in_history_def)
  show "store_in_history H (primary_commit pes)"
    using assms l translog_in_history_durable
    by (simp add: store_in_history_def engine_in_history_def tr)
qed

lemma store_in_history_after_crash:
  "store_in_history H db \<Longrightarrow> translog_in_history H tr \<Longrightarrow>
   store_in_history H (store_after_crash db tr)"
  by (simp add: store_in_history_def translog_in_history_durable)

lemma replica_op_version_in_history:
  assumes "w \<in> H" and "translog_op_of_replica_op op = receipt_translog_op w"
  shows "version_in_history H (ro_id op)
           (case ro_kind op of
              Replica_index \<Rightarrow>
                Index_version (ro_seq_no op) (ro_primary_term op) (ro_doc_version op)
            | Replica_delete \<Rightarrow>
                Delete_version (ro_seq_no op) (ro_primary_term op) (ro_doc_version op))"
proof -
  have "wr_id w = ro_id op \<and> receipt_version w =
          (case ro_kind op of
             Replica_index \<Rightarrow>
               Index_version (ro_seq_no op) (ro_primary_term op) (ro_doc_version op)
           | Replica_delete \<Rightarrow>
               Delete_version (ro_seq_no op) (ro_primary_term op) (ro_doc_version op))"
    using assms(2)
    by (cases "ro_kind op"; cases "wr_kind w")
       (simp_all add: translog_op_of_replica_op_def receipt_translog_op_def
                      replica_op_of_receipt_def receipt_version_def)
  with assms(1) show ?thesis by (auto simp: version_in_history_def)
qed

lemma replica_add_to_translog_in_history:
  assumes "translog_in_history H (res_translog e)" and "w \<in> H"
    and "translog_op_of_replica_op op = receipt_translog_op w"
  shows "translog_in_history H (res_translog (replica_add_to_translog op e))"
  using assms translog_in_history_append[OF assms(1), of "translog_op_of_replica_op op" 1]
  by (auto simp: replica_add_to_translog_def)

lemma apply_replica_op_in_history:
  assumes e: "replica_in_history H e" and w: "w \<in> H"
    and op: "translog_op_of_replica_op op = receipt_translog_op w"
  shows "replica_in_history H (apply_replica_op op e)"
proof -
  have v: "version_in_history H (ro_id op)
             (case ro_kind op of
                Replica_index \<Rightarrow>
                  Index_version (ro_seq_no op) (ro_primary_term op) (ro_doc_version op)
              | Replica_delete \<Rightarrow>
                  Delete_version (ro_seq_no op) (ro_primary_term op) (ro_doc_version op))"
    by (rule replica_op_version_in_history[OF w op])
  have tr: "translog_in_history H (res_translog (replica_add_to_translog op (e\<lparr>res_lucene := L\<rparr>)))"
    for L
    using replica_add_to_translog_in_history[of H "e\<lparr>res_lucene := L\<rparr>", OF _ w op] e
    by (simp add: replica_in_history_def)
  have m: "lvm_in_history H (res_version_map e)" and l: "lucene_in_history H (res_lucene e)"
    using e by (simp_all add: replica_in_history_def)
  show ?thesis
  proof (cases "ro_kind op")
    case Replica_index
    then show ?thesis
      using m l v tr
      by (simp add: apply_replica_op_def Let_def replica_in_history_def lvm_in_history_put
                    lucene_in_history_index_doc)
  next
    case Replica_delete
    then show ?thesis
      using m l v tr
      by (simp add: apply_replica_op_def Let_def replica_in_history_def lvm_in_history_put
                    lucene_in_history_delete)
  qed
qed

lemma replica_apply_step_in_history:
  assumes e: "replica_in_history H e" and w: "w \<in> H"
    and op: "translog_op_of_replica_op op = receipt_translog_op w"
  shows "replica_in_history H (snd (replica_apply_step op e))"
proof -
  have tr: "translog_in_history H (res_translog (replica_add_to_translog op e))"
    using replica_add_to_translog_in_history[OF _ w op] e by (simp add: replica_in_history_def)
  show ?thesis
    using e tr apply_replica_op_in_history[OF e w op]
    by (simp add: replica_apply_step_def replica_in_history_def
             split: replica_apply_outcome.split)
qed

lemma replay_replica_op_in_history:
  assumes e: "replica_in_history H e" and w: "w \<in> H"
    and op: "translog_op_of_replica_op op = receipt_translog_op w"
  shows "replica_in_history H (replay_replica_op op e)"
proof -
  have tr: "translog_in_history H (res_translog (replica_add_to_translog op e))"
    using replica_add_to_translog_in_history[OF _ w op] e by (simp add: replica_in_history_def)
  show ?thesis
    using e tr apply_replica_op_in_history[OF e w op]
    by (simp add: replay_replica_op_def replica_in_history_def
             split: replica_apply_outcome.split)
qed

lemma replay_translog_op_in_history:
  assumes e: "replica_in_history H e"
    and tlop: "(\<exists>s t. tlop = Translog_no_op s t) \<or> (\<exists>w \<in> H. tlop = receipt_translog_op w)"
  shows "replica_in_history H (replay_translog_op tlop e)"
proof (cases tlop)
  case (Translog_index d s t v c)
  then obtain w where w: "w \<in> H" and eq: "receipt_translog_op w = Translog_index d s t v c"
    using tlop by auto
  have "translog_op_of_replica_op
          \<lparr>ro_id = d, ro_kind = Replica_index, ro_seq_no = s, ro_primary_term = t,
           ro_origin = Origin_local_translog_recovery, ro_doc_version = v,
           ro_content = c\<rparr> = receipt_translog_op w"
    using eq by (simp add: translog_op_of_replica_op_def)
  from replay_replica_op_in_history[OF e w this] Translog_index show ?thesis
    by (simp add: replay_translog_op_def)
next
  case (Translog_delete d s t v)
  then obtain w where w: "w \<in> H" and eq: "receipt_translog_op w = Translog_delete d s t v"
    using tlop by auto
  have "translog_op_of_replica_op
          \<lparr>ro_id = d, ro_kind = Replica_delete, ro_seq_no = s, ro_primary_term = t,
           ro_origin = Origin_local_translog_recovery, ro_doc_version = v,
           ro_content = Doc_deleted\<rparr> = receipt_translog_op w"
    using eq by (simp add: translog_op_of_replica_op_def)
  from replay_replica_op_in_history[OF e w this] Translog_delete show ?thesis
    by (simp add: replay_translog_op_def)
next
  case (Translog_no_op s t)
  then show ?thesis using e by (simp add: replay_translog_op_def replica_in_history_def)
qed

lemma replay_fold_in_history:
  assumes tr: "translog_in_history H tr"
  shows "replica_in_history H e \<Longrightarrow> replica_in_history H (replay_fold tr locs e)"
proof (induction locs arbitrary: e)
  case Nil
  then show ?case by simp
next
  case (Cons loc locs)
  have "replica_in_history H
          (case tl_ops tr loc of None \<Rightarrow> e | Some tlop \<Rightarrow> replay_translog_op tlop e)"
  proof (cases "tl_ops tr loc")
    case None
    then show ?thesis using Cons.prems by simp
  next
    case (Some tlop)
    then have "(\<exists>s t. tlop = Translog_no_op s t) \<or> (\<exists>w \<in> H. tlop = receipt_translog_op w)"
      using tr unfolding translog_in_history_def by blast
    from replay_translog_op_in_history[OF Cons.prems this] Some show ?thesis by simp
  qed
  then show ?case using Cons.IH by simp
qed

lemma restart_engine_in_history:
  assumes "store_in_history H db"
  shows "replica_in_history H (restart_engine db locs)"
proof -
  have "replica_in_history H (store_engine db locs)"
    using assms by (simp add: store_in_history_def replica_in_history_def store_engine_def)
  then show ?thesis
    using replay_fold_in_history[of H "db_translog db"] assms
    by (simp add: restart_engine_replay_fold store_in_history_def)
qed

lemma restarted_primary_in_history:
  "store_in_history H db \<Longrightarrow> engine_in_history H (restarted_primary db locs)"
  by (simp add: restarted_primary_def restart_engine_in_history)

lemma engine_in_history_accept:
  assumes inv: "engine_in_history H pes"
  shows "engine_in_history
           (insert (write_receipt_of req pt (lcp_max_seq_no (pes_lcp pes) + 1)
                      (primary_assigned_version req pes)) H)
           (snd (apply_primary_accept req pt pes))"
proof -
  let ?n = "lcp_max_seq_no (pes_lcp pes) + 1"
  let ?ver = "primary_assigned_version req pes"
  let ?w = "write_receipt_of req pt ?n ?ver"
  let ?H = "insert ?w H"
  have old: "engine_in_history ?H pes"
    by (rule in_history_mono(6)[OF _ inv]) auto
  have m: "lvm_in_history ?H (pes_version_map pes)" and l: "lucene_in_history ?H (pes_lucene pes)"
    and t: "translog_in_history ?H (pes_translog pes)"
    using old by (simp_all add: engine_in_history_def)
  have v: "version_in_history ?H (pwr_id req) (receipt_version ?w)"
    unfolding version_in_history_def by (rule bexI[of _ ?w]) (simp_all add: write_receipt_of_def)
  have vm: "lvm_in_history ?H (pes_version_map (snd (apply_primary_accept req pt pes)))"
    using m v
    by (cases "pwr_kind req")
       (auto simp: apply_primary_accept_def Let_def lcp_generate_seq_no_def receipt_version_def
                   write_receipt_of_def lvm_in_history_put split: prod.splits)
  have lu: "lucene_in_history ?H (pes_lucene (snd (apply_primary_accept req pt pes)))"
    using l v
    by (cases "pwr_kind req")
       (auto simp: apply_primary_accept_def Let_def lcp_generate_seq_no_def receipt_version_def
                   write_receipt_of_def lucene_in_history_index_doc lucene_in_history_delete
             split: prod.splits)
  have op: "(case pwr_kind req of
               Primary_index \<Rightarrow> Translog_index (pwr_id req) ?n pt ?ver (pwr_content req)
             | Primary_delete \<Rightarrow> Translog_delete (pwr_id req) ?n pt ?ver) = receipt_translog_op ?w"
    by (cases "pwr_kind req")
       (simp_all add: receipt_translog_op_def translog_op_of_replica_op_def
                      replica_op_of_receipt_def write_receipt_of_def)
  have tl: "translog_in_history ?H (pes_translog (snd (apply_primary_accept req pt pes)))"
    unfolding apply_primary_accept_translog op
    by (rule translog_in_history_append[OF t]) blast
  show ?thesis
    using vm lu tl by (simp add: engine_in_history_def)
qed

lemma engine_in_history_current_version:
  assumes "engine_in_history H pes" and "primary_current_version pes d = Some v"
  shows "version_in_history H d v"
  using assms
  by (auto simp: engine_in_history_def lvm_in_history_def versions_in_history_def
                 lucene_in_history_def primary_current_version_def resolve_doc_version_def
                 lvm_get_def lvm_get_for_write_def split: option.splits)

lemma system_provenance_ok_initial:
  "system_provenance_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_provenance_ok_def system_initial_def)

lemma system_step_preserves_provenance_ok:
  assumes inv: "system_provenance_ok st"
    and sets: "system_history_sets_ok st" and wr: "system_write_receipts_ok st"
    and step: "system_step st st'"
  shows "system_provenance_ok st'"
proof -
  have eng: "engine_in_history (sys_history st) (sys_primary st)"
    and rep: "\<And>aid. replica_in_history (sys_history st) (sys_replicas st aid)"
    and sto: "\<And>aid. store_in_history (sys_history st) (sys_stores st aid)"
    using inv by (simp_all add: system_provenance_ok_def)
  have rep_tl: "\<And>aid. translog_in_history (sys_history st) (res_translog (sys_replicas st aid))"
    and eng_tl: "translog_in_history (sys_history st) (pes_translog (sys_primary st))"
    and eng_vm: "lvm_in_history (sys_history st) (pes_version_map (sys_primary st))"
    and eng_lu: "lucene_in_history (sys_history st) (pes_lucene (sys_primary st))"
    using rep eng by (simp_all add: replica_in_history_def engine_in_history_def)
  show ?thesis
    using step
  proof (cases rule: system_step.cases)
    case (sys_recovery_initiate_tracking aid rr tracker')
    then show ?thesis
      using eng eng_vm eng_lu rep rep_tl sto store_in_history_commit(1)[OF eng]
      by (simp add: system_provenance_ok_def translog_in_history_durable)
  next
    case (sys_start_promotion aid)
    have "store_in_history (sys_history st) (closed_primary_stores st q)" for q
      using sto eng_tl
      by (auto simp: closed_primary_stores_def store_in_history_after_crash split: option.split)
    then show ?thesis
      using sys_start_promotion rep
      by (simp add: system_provenance_ok_def system_hand_over_primary_def)
  next
    case (sys_relocation_complete_handoff rel source)
    then show ?thesis
      using eng eng_vm eng_lu rep rep_tl sto
      by (simp add: system_provenance_ok_def system_complete_relocation_handoff_def)
  next
    case (sys_recover_from_store aid)
    then show ?thesis
      using rep sto by (simp add: system_provenance_ok_def system_recover_from_store_def)
  next
    case (sys_restart_from_store aid locs)
    have e: "engine_in_history (sys_history st) (restarted_primary (sys_stores st aid) locs)"
      by (rule restarted_primary_in_history[OF sto])
    then show ?thesis
      using sys_restart_from_store rep sto store_in_history_commit(2)[OF e]
      by (simp add: system_provenance_ok_def system_restart_from_store_def)
  next
    case (sys_primary_flush p loc)
    have "engine_in_history (sys_history st)
            ((sys_primary st)\<lparr>pes_translog := translog_sync_up_to loc (pes_translog (sys_primary st))\<rparr>)"
      using eng_vm eng_lu eng_tl by simp
    from store_in_history_commit(2)[OF this] show ?thesis
      using sys_primary_flush eng_vm eng_lu eng_tl rep sto
      by (simp add: system_provenance_ok_def)
  next
    case (sys_primary_translog_sync loc)
    then show ?thesis
      using eng_vm eng_lu eng_tl rep sto by (simp add: system_provenance_ok_def)
  next
    case (sys_after_write_sync w awa loc)
    then show ?thesis
      using eng_vm eng_lu eng_tl rep sto by (simp add: system_provenance_ok_def)
  next
    case (sys_crash_primary p)
    then show ?thesis
      using rep sto eng_tl by (simp add: system_provenance_ok_def store_in_history_after_crash)
  next
    case (sys_crash_replica r)
    then show ?thesis
      using eng rep sto rep_tl by (simp add: system_provenance_ok_def store_in_history_after_crash)
  next
    case (sys_primary_write_locked req pt)
    then have st': "st' = system_apply_primary_write req pt st" by simp
    show ?thesis
    proof (cases "primary_write_ok (sys_primary st) req")
      case False
      then show ?thesis
        using inv
        by (simp add: st' system_provenance_ok_def system_apply_primary_write_reject
                      system_apply_primary_write_history
                      system_apply_primary_write_preserves_crash_fields)
    next
      case True
      let ?w = "write_receipt_of req pt (lcp_max_seq_no (pes_lcp (sys_primary st)) + 1)
                  (primary_assigned_version req (sys_primary st))"
      have H': "sys_history st' = insert ?w (sys_history st)"
        using True by (simp add: st' system_apply_primary_write_history)
      have sub: "sys_history st \<subseteq> sys_history st'"
        using H' by auto
      have "engine_in_history (sys_history st') (sys_primary st')"
        using engine_in_history_accept[OF eng, of req pt] True H'
        by (simp add: st' system_apply_primary_write_accept)
      moreover have "replica_in_history (sys_history st') (sys_replicas st' aid)" for aid
        using in_history_mono(5)[OF sub rep]
        by (simp add: st' system_apply_primary_write_preserves_crash_fields)
      moreover have "store_in_history (sys_history st') (sys_stores st' aid)" for aid
        using in_history_mono(7)[OF sub sto]
        by (simp add: st' system_apply_primary_write_preserves_crash_fields)
      ultimately show ?thesis by (simp add: system_provenance_ok_def)
    qed
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    then show ?thesis
      using eng rep sto
      by (simp add: system_provenance_ok_def system_apply_replica_permit_def Let_def
               split: prod.splits)
  next
    case (sys_replica_write w rop aid needs_refresh)
    have hw: "w \<in> sys_history st"
      using sys_replica_write sets wr
      by (auto simp: system_history_sets_ok_def system_write_receipts_ok_def)
    have adv: "replica_in_history (sys_history st)
                 (replica_advance_msu (rop_msu rop) (sys_replicas st aid))"
      using rep by (simp add: replica_in_history_def)
    have "replica_in_history (sys_history st)
            (snd (replica_apply_step (replica_op_of_receipt w)
                    (replica_advance_msu (rop_msu rop) (sys_replicas st aid))))"
      by (rule replica_apply_step_in_history[OF adv hw]) (simp add: receipt_translog_op_def)
    then show ?thesis
      using sys_replica_write eng rep sto by (simp add: system_provenance_ok_def)
  next
    case (sys_replica_translog_sync aid loc)
    then show ?thesis using eng rep sto by (simp add: system_provenance_ok_def)
  next
    case (sys_replica_after_write_sync aid w awa loc)
    then show ?thesis using eng rep sto by (simp add: system_provenance_ok_def)
  qed (use eng rep sto in \<open>simp_all add: system_provenance_ok_def system_set_cs_observer_def\<close>)
qed

lemma system_reachable_provenance_ok:
  "system_reachable st \<Longrightarrow> system_provenance_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_provenance_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_provenance_ok system_reachable_history_sets_ok
      system_reachable_write_receipts_ok
    by blast
qed

lemma system_current_version_in_history:
  assumes "system_reachable st" and "system_current_version st d = Some v"
  shows "\<exists>w \<in> sys_history st. wr_id w = d \<and> receipt_version w = v"
  using engine_in_history_current_version[of "sys_history st" "sys_primary st" d v]
    system_reachable_provenance_ok[OF assms(1)] assms(2)
  by (simp add: system_provenance_ok_def system_current_version_def version_in_history_def)

end










