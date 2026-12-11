theory Safety
  imports System Restart_Durability Failover Line_Copies Started_Copies Acked_Copies
    Predicates_System Safe_Commit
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
  accepted-write history is \<open>seqno_occ_correct_on_reachable\<close>. Over the whole
  run's history, across crashes and restarts, it is \<open>seqno_occ_on_history\<close>
  (M103).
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

subsection \<open>A4 — index creation (M97)\<close>

lemma advance_gcp_stays:
  assumes "\<And>a cp. a \<in> rt_in_sync tracker \<Longrightarrow> rt_local_checkpoints tracker a = Some cp \<Longrightarrow>
             cp = unassigned_seq_no \<or> cp = rt_global_checkpoint tracker"
  shows "rt_global_checkpoint (advance_global_checkpoint tracker) = rt_global_checkpoint tracker"
proof -
  have "assigned_in_sync_checkpoints tracker \<subseteq> {rt_global_checkpoint tracker}"
    using assms by (auto simp: assigned_in_sync_checkpoints_def)
  then have "assigned_in_sync_checkpoints tracker = {}
             \<or> assigned_in_sync_checkpoints tracker = {rt_global_checkpoint tracker}"
    by (rule subset_singletonD)
  then show ?thesis
    by (auto simp: advance_global_checkpoint_def compute_global_checkpoint_def
                   min_assigned_in_sync_checkpoint_def)
qed

text \<open>
  Non-vacuity of the M97 primary allocation (FIDELITY_GAPS A4), and the shared
  start of the witnesses below. From the initial state at term \<open>t\<close>, the
  master allocates \<open>p\<close> as the primary of the new index, which bumps the
  routing term to \<open>t + 1\<close>. The node recovers \<open>p\<close> from its empty store,
  taking its term from the routing, and the post-recovery enables reads. The
  master starts \<open>p\<close>; \<open>p\<close> sees itself started and activates primary mode.
  Since M98 every witness that writes starts here: a shard writes only in
  primary mode.
\<close>

definition one_copy_state :: "allocation_id \<Rightarrow> primary_term \<Rightarrow> system_state \<Rightarrow> bool"
  where
  "one_copy_state p t st \<longleftrightarrow>
     rt_in_sync (sys_tracker st) = {p} \<and> rt_tracked (sys_tracker st) = {p}
     \<and> rt_local_checkpoints (sys_tracker st) = [p \<mapsto> no_ops_performed]
     \<and> rt_global_checkpoint (sys_tracker st) = no_ops_performed
     \<and> rt_pending_in_sync (sys_tracker st) = {}
     \<and> rt_primary_mode (sys_tracker st) \<and> \<not> rt_handoff_in_progress (sys_tracker st)
     \<and> \<not> rt_relocated (sys_tracker st)
     \<and> rt_applied_cluster_state_version (sys_tracker st) = 0
     \<and> srv_assigned (sys_routing st) = {p} \<and> srv_serving (sys_routing st) = {p}
     \<and> srv_primary (sys_routing st) = Some p \<and> srv_failed (sys_routing st) = {}
     \<and> rt_in_sync (srv_tracker (sys_routing st)) = {p}
     \<and> srv_primary_term (sys_routing st) = t
     \<and> srv_relocation_target (sys_routing st) = None
     \<and> sys_used_allocations st = {p} \<and> sys_peer_allocations st = {}
     \<and> sys_recoveries st = Map.empty \<and> sys_retired_allocations st = {}
     \<and> sys_primary st = primary_engine_initial \<and> sys_primary_aid st = Some p
     \<and> sys_promotion st = None \<and> sys_relocation st = None
     \<and> sys_permits st = operation_permits_initial \<and> sys_held_doc_ids st = {}
     \<and> sys_terms st = primary_terms_initial t \<and> sys_replications st = Map.empty
     \<and> sys_replicas st = (\<lambda>aid. replica_engine_initial)
     \<and> sys_primary_after_writes st = Map.empty \<and> sys_durability st = Durability_async
     \<and> sys_accepted_writes st = {} \<and> sys_acked_writes st = {}
     \<and> sys_crashed_copies st = {} \<and> sys_stores st p = empty_store
     \<and> rls_allowed (sys_listeners st) \<and> sys_own_stores st = {p}"

lemma index_created_witness:
  fixes t :: primary_term and p :: allocation_id
  shows "\<exists>st. system_reachable st \<and> one_copy_state p (Suc t) st"
proof -
  define s0 where "s0 = system_initial 0 no_ops_performed t undefined"
  have r0: "system_reachable s0"
    unfolding s0_def
    by (rule document_write_system.reachable_initial) (auto simp: system_is_initial_def)
  text \<open>The master allocates \<open>p\<close> as the primary and bumps the term.\<close>
  define s1 where "s1 =
    s0\<lparr>sys_routing := initialize_primary p (sys_routing s0),
        sys_used_allocations := insert p (sys_used_allocations s0)\<rparr>"
  have "system_step s0 s1"
    unfolding s1_def
    by (rule sys_master_initialize_primary)
       (simp_all add: s0_def system_initial_def shard_routing_initial_def
                      replication_tracker_initial_def)
  with r0 have r1: "system_reachable s1"
    by (rule document_write_system.reachable_step)
  have routing1: "srv_assigned (sys_routing s1) = {p}" "srv_serving (sys_routing s1) = {}"
    "srv_primary (sys_routing s1) = Some p" "srv_failed (sys_routing s1) = {}"
    "rt_in_sync (srv_tracker (sys_routing s1)) = {}"
    "srv_primary_term (sys_routing s1) = Suc t"
    "srv_relocation_target (sys_routing s1) = None"
    by (simp_all add: s1_def s0_def system_initial_def shard_routing_initial_def
                      replication_tracker_initial_def)
  have init1: "system_initializing_copies s1 = {p}"
    by (simp add: system_initializing_copies_def routing1)
  have s1_simps: "sys_primary_aid s1 = None" "sys_used_allocations s1 = {p}"
    "sys_peer_allocations s1 = {}" "sys_recoveries s1 = Map.empty"
    "sys_retired_allocations s1 = {}" "sys_replicas s1 = (\<lambda>aid. replica_engine_initial)"
    "sys_durability s1 = Durability_async" "sys_crashed_copies s1 = {}"
    "sys_own_stores s1 = {}"
    by (simp_all add: s1_def s0_def system_initial_def)
  text \<open>The node recovers \<open>p\<close> from its empty store and runs the post-recovery.\<close>
  define s2 where "s2 = system_recover_from_store p s1"
  have "system_step s1 s2"
    unfolding s2_def
    by (rule sys_recover_from_store) (simp_all add: routing1 init1 s1_simps)
  with r1 have r2: "system_reachable s2"
    by (rule document_write_system.reachable_step)
  define s3 where "s3 =
    s2\<lparr>sys_listeners := public_shard_refresh (enable_refresh_listeners (sys_listeners s2)),
        sys_refreshed_writes := sys_accepted_writes s2\<rparr>"
  have "system_step s2 s3"
    unfolding s3_def
    by (rule sys_primary_post_recovery)
       (simp add: s2_def system_recover_from_store_def refresh_listeners_initial_def)
  with r2 have r3: "system_reachable s3"
    by (rule document_write_system.reachable_step)
  have s3_simps: "sys_routing s3 = sys_routing s1" "sys_primary_aid s3 = Some p"
    "sys_tracker s3 = replication_tracker_initial no_ops_performed"
    "sys_terms s3 = primary_terms_initial (Suc t)" "sys_primary s3 = primary_engine_initial"
    "rls_allowed (sys_listeners s3)" "sys_promotion s3 = None" "sys_relocation s3 = None"
    "sys_retired_allocations s3 = {}" "sys_used_allocations s3 = {p}"
    "sys_peer_allocations s3 = {}" "sys_recoveries s3 = Map.empty"
    "sys_permits s3 = operation_permits_initial" "sys_held_doc_ids s3 = {}"
    "sys_replications s3 = Map.empty" "sys_replicas s3 = (\<lambda>aid. replica_engine_initial)"
    "sys_primary_after_writes s3 = Map.empty" "sys_durability s3 = Durability_async"
    "sys_accepted_writes s3 = {}" "sys_acked_writes s3 = {}" "sys_crashed_copies s3 = {}"
    "sys_stores s3 p = empty_store" "sys_own_stores s3 = {p}"
    by (simp_all add: s3_def s2_def system_recover_from_store_def routing1 s1_simps
                      public_shard_refresh_preserves_allowed enable_refresh_listeners_def)
  text \<open>The master starts \<open>p\<close>.\<close>
  define s4 where "s4 = s3\<lparr>sys_routing := start_replica p (sys_routing s3)\<rparr>"
  have "system_step s3 s4"
    unfolding s4_def
    by (rule sys_master_start_primary)
       (simp_all add: s3_simps routing1 system_initializing_copies_def primary_terms_initial_def)
  with r3 have r4: "system_reachable s4"
    by (rule document_write_system.reachable_step)
  have routing4: "srv_assigned (sys_routing s4) = {p}" "srv_serving (sys_routing s4) = {p}"
    "srv_primary (sys_routing s4) = Some p" "srv_failed (sys_routing s4) = {}"
    "rt_in_sync (srv_tracker (sys_routing s4)) = {p}"
    "srv_primary_term (sys_routing s4) = Suc t"
    "srv_relocation_target (sys_routing s4) = None"
    by (simp_all add: s4_def s3_simps routing1)
  have s4_simps: "sys_tracker s4 = replication_tracker_initial no_ops_performed"
    "sys_primary_aid s4 = Some p" "sys_terms s4 = primary_terms_initial (Suc t)"
    "sys_primary s4 = primary_engine_initial" "sys_promotion s4 = None"
    "sys_retired_allocations s4 = {}"
    by (simp_all add: s4_def s3_simps)
  text \<open>\<open>p\<close> sees itself started and activates primary mode.\<close>
  have "\<exists>T. activate_primary_mode p no_ops_performed (sys_tracker s4) = Some T"
    by (simp add: activate_primary_mode_def s4_simps replication_tracker_initial_def)
  then obtain T1 where T1: "activate_primary_mode p no_ops_performed (sys_tracker s4) = Some T1"
    by blast
  define X1 where "X1 =
    update_local_checkpoint p no_ops_performed
      (add_in_sync p ((sys_tracker s4)\<lparr>rt_primary_mode := True,
                         rt_tracked := insert p (rt_tracked (sys_tracker s4))\<rparr>))"
  have T1_eq: "T1 = advance_global_checkpoint X1"
    using T1 unfolding activate_primary_mode_def X1_def[symmetric] by (auto split: if_splits)
  have X1_fields: "rt_in_sync X1 = {p}" "rt_tracked X1 = {p}"
    "rt_local_checkpoints X1 = [p \<mapsto> no_ops_performed]"
    "rt_global_checkpoint X1 = no_ops_performed" "rt_pending_in_sync X1 = {}"
    "rt_primary_mode X1" "\<not> rt_handoff_in_progress X1" "\<not> rt_relocated X1"
    "rt_applied_cluster_state_version X1 = 0"
    by (simp_all add: X1_def s4_simps replication_tracker_initial_def
                      update_local_checkpoint_def add_in_sync_def clear_pending_in_sync_def)
  have "rt_global_checkpoint (advance_global_checkpoint X1) = rt_global_checkpoint X1"
    by (rule advance_gcp_stays) (auto simp: X1_fields split: if_splits)
  then have T1_gcp: "rt_global_checkpoint T1 = no_ops_performed"
    by (simp add: T1_eq X1_fields)
  have T1_fields: "rt_in_sync T1 = {p}" "rt_tracked T1 = {p}"
    "rt_local_checkpoints T1 = [p \<mapsto> no_ops_performed]" "rt_pending_in_sync T1 = {}"
    "rt_primary_mode T1" "\<not> rt_handoff_in_progress T1" "\<not> rt_relocated T1"
    "rt_applied_cluster_state_version T1 = 0"
    by (simp_all add: T1_eq advance_global_checkpoint_def X1_fields)
  define s5 where "s5 = s4\<lparr>sys_tracker := T1\<rparr>"
  have "system_step s4 s5"
    unfolding s5_def
    by (rule sys_tracker_activate_primary[OF T1])
       (simp_all add: s4_simps routing4 primary_engine_initial_def lcp_initial_def
                      primary_terms_initial_def)
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  have s5_simps: "sys_tracker s5 = T1" "sys_routing s5 = sys_routing s4"
    "sys_used_allocations s5 = {p}" "sys_peer_allocations s5 = {}"
    "sys_recoveries s5 = Map.empty" "sys_retired_allocations s5 = {}"
    "sys_primary s5 = primary_engine_initial" "sys_primary_aid s5 = Some p"
    "sys_promotion s5 = None" "sys_relocation s5 = None"
    "sys_permits s5 = operation_permits_initial" "sys_held_doc_ids s5 = {}"
    "sys_terms s5 = primary_terms_initial (Suc t)" "sys_replications s5 = Map.empty"
    "sys_replicas s5 = (\<lambda>aid. replica_engine_initial)"
    "sys_primary_after_writes s5 = Map.empty" "sys_durability s5 = Durability_async"
    "sys_accepted_writes s5 = {}" "sys_acked_writes s5 = {}"
    "sys_crashed_copies s5 = {}" "sys_stores s5 p = empty_store"
    "rls_allowed (sys_listeners s5)" "sys_own_stores s5 = {p}"
    by (simp_all add: s5_def s4_def s3_simps)
  have "one_copy_state p (Suc t) s5"
    by (simp add: one_copy_state_def s5_simps T1_fields T1_gcp routing4)
  with r5 show ?thesis by blast
qed

subsection \<open>T2 — acked \<Rightarrow> realtime-get-visible\<close>

text \<open>
  M90 (FIDELITY_GAPS A1), M93 (A3). An ack names a write:
  \<open>sys_mark_primary_applied\<close> creates the replication operation of an accepted
  write receipt, and \<open>sys_ack_write\<close> records that receipt once
  \<open>system_ack_ok\<close> holds for it. On every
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
    and "system_ack_ok st w"
  shows "\<exists>w' \<in> sys_accepted_writes st.
           wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> system_realtime_get st (wr_id w) = write_get_result w'"
proof -
  have inv: "system_write_receipts_ok st"
    using assms(1) by (rule system_reachable_write_receipts_ok)
  obtain rop where "sys_replications st w = Some rop"
    using system_ack_ok_operation[OF assms(2)] by blast
  then have "w \<in> dom (sys_replications st)" by (rule domI)
  with inv have "w \<in> sys_accepted_writes st"
    by (auto simp: system_write_receipts_ok_def)
  with inv show ?thesis
    unfolding system_write_receipts_ok_def by blast
qed

text \<open>
  Non-vacuity: once the index is created (\<open>index_created_witness\<close>), a doc
  lock, an operation permit, one plain index write, mark-primary and the ack
  step reach a state with an acked write, whose realtime get returns its
  content.
\<close>

lemma acked_write_witness:
  fixes t :: primary_term and p :: allocation_id
    and d :: document_id and c :: document_content and orig :: operation_origin
  shows "\<exists>st w. system_reachable st \<and> w \<in> sys_acked_writes st
                \<and> sys_accepted_writes st = {w}
                \<and> rls_allowed (sys_listeners st)
                \<and> wr_id w = d \<and> wr_kind w = Primary_index \<and> wr_content w = c
                \<and> wr_seq_no w = 0 \<and> wr_term w = Suc t"
proof -
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c, pwr_refresh_policy = Refresh_none\<rparr>"
  define w where
    "w = write_receipt_of req (Suc t) 0 (primary_assigned_version req primary_engine_initial)"
  have pol: "wr_refresh_policy w = Refresh_none"
    by (simp add: w_def write_receipt_of_def req_def)
  obtain s0 where r0: "system_reachable s0" and oc: "one_copy_state p (Suc t) s0"
    using index_created_witness by blast
  note facts = oc[unfolded one_copy_state_def]
  define s1 where "s1 = s0\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s0)\<rparr>"
  define s2 where "s2 =
    s1\<lparr>sys_permits := (sys_permits s1)\<lparr>op_active := op_active (sys_permits s1) + 1\<rparr>\<rparr>"
  define s3 where "s3 = system_apply_primary_write req (Suc t) s2"
  define s4 where "s4 =
    s3\<lparr>sys_replications :=
          (sys_replications s3)(w \<mapsto>
            mark_primary_applied (system_replication_targets s3)
              (system_unavailable_in_sync s3)
              (sampled_replication_operation (pes_msu (sys_primary s3))))\<rparr>"
  define s5 where "s5 = s4\<lparr>sys_acked_writes := insert w (sys_acked_writes s4),
                              sys_ack_history := insert w (sys_ack_history s4)\<rparr>"
  have "system_step s0 s1"
    unfolding s1_def
    by (rule sys_acquire_doc_lock) (simp add: facts holds_doc_id_lock_def)
  with r0 have r1: "system_reachable s1"
    by (rule document_write_system.reachable_step)
  have "system_step s1 s2"
    unfolding s2_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s1_def facts operation_permits_initial_def try_acquire_permit_def)
  with r1 have r2: "system_reachable s2"
    by (rule document_write_system.reachable_step)
  have s2_simps:
    "sys_held_doc_ids s2 = {d}" "op_active (sys_permits s2) = 1"
    "rt_primary_mode (sys_tracker s2)"
    "sys_terms s2 = primary_terms_initial (Suc t)" "sys_primary s2 = primary_engine_initial"
    "sys_replications s2 = Map.empty" "rt_in_sync (sys_tracker s2) = {p}"
    "rt_tracked (sys_tracker s2) = {p}" "srv_assigned (sys_routing s2) = {p}"
    "sys_primary_aid s2 = Some p"
    "sys_primary_after_writes s2 = Map.empty" "sys_durability s2 = Durability_async"
    "sys_accepted_writes s2 = {}" "sys_acked_writes s2 = {}"
    "rls_allowed (sys_listeners s2)"
    by (simp_all add: s2_def s1_def facts operation_permits_initial_def)
  have "system_step s2 s3"
    unfolding s3_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s2) (pwr_id req)"
      by (simp add: s2_simps req_def holds_doc_id_lock_def)
    show "op_active (sys_permits s2) > 0"
      by (simp add: s2_simps)
    show "rt_primary_mode (sys_tracker s2)"
      by (simp add: s2_simps)
    show "Suc t = pts_operation (sys_terms s2)"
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
    using system_apply_primary_write_accept(2)[OF occ, of "Suc t"]
    by (simp add: s3_def w_def s2_simps primary_engine_initial_def lcp_initial_def
                  no_ops_performed_def)
  have s3_simps:
    "sys_replications s3 = Map.empty" "rt_in_sync (sys_tracker s3) = {p}"
    "rt_tracked (sys_tracker s3) = {p}" "srv_assigned (sys_routing s3) = {p}"
    "sys_primary_aid s3 = Some p"
    "sys_primary_after_writes s3 = Map.empty" "sys_durability s3 = Durability_async"
    "sys_acked_writes s3 = {}"
    by (simp_all add: s3_def s2_simps system_apply_primary_write_preserves_replication
                      system_apply_primary_write_preserves_receipt_fields
                      system_apply_primary_write_preserves_after_write
                      system_apply_primary_write_preserves_durability
                      system_apply_primary_write_preserves_tracker
                      system_apply_primary_write_preserves_allocation_fields)
  have "system_step s3 s4"
    unfolding s4_def
    by (rule sys_mark_primary_applied) (simp_all add: acc3 s3_simps)
  with r3 have r4: "system_reachable s4"
    by (rule document_write_system.reachable_step)
  have ack4: "system_ack_ok s4 w"
    by (simp add: s4_def s3_simps pol system_ack_ok_def mark_primary_applied_may_ack_iff
                  system_replication_targets_def system_unavailable_in_sync_def
                  replication_operation_initial_def)
  have "system_step s4 s5"
    unfolding s5_def
    by (rule sys_ack_write[OF ack4])
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  have acked5: "w \<in> sys_acked_writes s5"
    by (simp add: s5_def)
  have acc5: "sys_accepted_writes s5 = {w}"
    by (simp add: s5_def s4_def acc3)
  have "rls_allowed (sys_listeners s5)"
    by (simp add: s5_def s4_def s3_def system_apply_primary_write_preserves_allowed s2_simps)
  moreover have "wr_id w = d" "wr_kind w = Primary_index" "wr_content w = c"
    "wr_seq_no w = 0" "wr_term w = Suc t"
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
  Non-vacuity: after the acked write of \<open>acked_write_witness\<close>, a refresh of
  the primary's shard covers the write, which search then returns.
\<close>

lemma acked_refreshed_write_reachable:
  "\<exists>st w. system_reachable st \<and> w \<in> sys_acked_writes st \<and> w \<in> sys_refreshed_writes st
          \<and> wr_id w = d \<and> wr_kind w = Primary_index \<and> wr_content w = c
          \<and> system_search_visible st d c"
proof -
  obtain s w where r: "system_reachable s" and acked: "w \<in> sys_acked_writes s"
    and acc: "sys_accepted_writes s = {w}"
    and allowed: "rls_allowed (sys_listeners s)"
    and w: "wr_id w = d" "wr_kind w = Primary_index" "wr_content w = c"
    using acked_write_witness[of d c] by blast
  define s' where "s' =
    s\<lparr>sys_listeners := public_shard_refresh (sys_listeners s),
      sys_refreshed_writes :=
        (if rls_allowed (sys_listeners s) then sys_accepted_writes s
         else sys_refreshed_writes s)\<rparr>"
  have "system_step s s'"
    unfolding s'_def by (rule sys_public_shard_refresh)
  with r have r': "system_reachable s'"
    by (rule document_write_system.reachable_step)
  have acked': "w \<in> sys_acked_writes s'" and refr': "w \<in> sys_refreshed_writes s'"
    and acc': "sys_accepted_writes s' = {w}"
    using acked acc allowed by (simp_all add: s'_def)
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
  "system_primary_occ_ok (st\<lparr>sys_recoveries := recoveries\<rparr>) req =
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
  writes and crash leave the resolved current version alone. Since M101 a
  crash ends the primary (\<open>sys_crash_primary\<close>) and leaves only its store,
  so a crashed copy serves no OCC check until a store restart brings it back.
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

lemma system_primary_occ_ok_stable_under_stores:
  "system_primary_occ_ok (st\<lparr>sys_stores := b\<rparr>) req = system_primary_occ_ok st req"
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

lemma seqno_occ_correct_on_reachable_witness:
  fixes t t' :: primary_term and d :: document_id
  assumes t: "0 < t" and "t' \<noteq> t"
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
  obtain t0 where t0: "t = Suc t0" using t by (cases t) simp_all
  obtain st w where r: "system_reachable st" and acc: "sys_accepted_writes st = {w}"
    and w: "wr_id w = d" "wr_kind w = Primary_index" "wr_seq_no w = 0" "wr_term w = t"
    using acked_write_witness[of d _ t0] unfolding t0 by blast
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
  fixes t :: primary_term and p :: allocation_id
    and d :: document_id and c :: document_content and orig :: operation_origin
  assumes t: "0 < t"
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
     pwr_content = c, pwr_refresh_policy = Refresh_none\<rparr>"
  define w where
    "w = write_receipt_of req t 0 (primary_assigned_version req primary_engine_initial)"
  obtain t0 where t0: "t = Suc t0" using t by (cases t) simp_all
  obtain s0 where r0: "system_reachable s0" and oc: "one_copy_state p t s0"
    using index_created_witness[of p t0] unfolding t0 by blast
  note facts = oc[unfolded one_copy_state_def]
  define s1 where "s1 = s0\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s0)\<rparr>"
  define s2 where "s2 =
    s1\<lparr>sys_permits := (sys_permits s1)\<lparr>op_active := op_active (sys_permits s1) + 1\<rparr>\<rparr>"
  define s3 where "s3 = system_apply_primary_write req t s2"
  have req_simps: "pwr_id req = d" "pwr_kind req = Primary_index"
    by (simp_all add: req_def)
  have "system_step s0 s1"
    unfolding s1_def
    by (rule sys_acquire_doc_lock) (simp add: facts holds_doc_id_lock_def)
  with r0 have r1: "system_reachable s1"
    by (rule document_write_system.reachable_step)
  have "system_step s1 s2"
    unfolding s2_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s1_def facts operation_permits_initial_def try_acquire_permit_def)
  with r1 have r2: "system_reachable s2"
    by (rule document_write_system.reachable_step)
  have s2_simps:
    "sys_held_doc_ids s2 = {d}" "op_active (sys_permits s2) = 1"
    "rt_primary_mode (sys_tracker s2)"
    "sys_terms s2 = primary_terms_initial t" "sys_primary s2 = primary_engine_initial"
    "sys_accepted_writes s2 = {}"
    by (simp_all add: s2_def s1_def facts operation_permits_initial_def)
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
    show "rt_primary_mode (sys_tracker s2)"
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

subsection \<open>Crashes keep durable state (M101, M102, FIDELITY_GAPS A6)\<close>

text \<open>
  A crash may happen in any state. The acting primary's node and the node of
  any other live copy the master assigned can crash. A crash leaves what every
  copy has on disk in place: the crashed copy keeps its last commit and the
  synced part of its translog. It resets the crashed primary's in-memory
  state. A promotion closes the copy it replaces in the same way (M102). A
  crashed or closed copy takes no step until the master allocates it as
  primary from its store and it restarts from that store.
\<close>

lemma crash_enabled:
  "sys_primary_aid st = Some p \<Longrightarrow>
     \<exists>st'. system_step st st' \<and> p \<in> sys_crashed_copies st'"
  "r \<in> sys_used_allocations st \<Longrightarrow> r \<notin> sys_crashed_copies st \<Longrightarrow>
     sys_primary_aid st \<noteq> Some r \<Longrightarrow>
     \<exists>st'. system_step st st' \<and> r \<in> sys_crashed_copies st'"
  by (fastforce intro: sys_crash_primary sys_crash_replica)+

theorem crash_keeps_durable_stores:
  assumes step: "system_step st st'"
    and old: "aid \<notin> sys_crashed_copies st" and new: "aid \<in> sys_crashed_copies st'"
  shows "sys_crashed_copies st' = insert aid (sys_crashed_copies st)
         \<and> system_durable_store st' = system_durable_store st"
  using step
proof (cases rule: system_step.cases)
  case (sys_crash_primary p)
  with old new have "p = aid" by auto
  with sys_crash_primary old show ?thesis
    by (auto simp: system_durable_store_def copy_translog_def fun_eq_iff)
next
  case (sys_crash_replica r)
  with old new have "r = aid" by auto
  with sys_crash_replica old show ?thesis
    by (auto simp: system_durable_store_def copy_translog_def fun_eq_iff)
next
  case (sys_start_promotion a)
  have p: "sys_primary_aid st = Some aid"
    using sys_start_promotion old new
    by (auto simp: system_hand_over_primary_def closed_primary_copies_def)
  have "system_durable_store st' x = system_durable_store st x" for x
    using sys_start_promotion p old
    by (auto simp: system_durable_store_def copy_translog_def system_hand_over_primary_def
                   closed_primary_stores_def closed_primary_copies_def engine_of_replica_def)
  with sys_start_promotion p show ?thesis
    by (auto simp: system_hand_over_primary_def closed_primary_copies_def)
next
  case (sys_restart_from_store a locs)
  with old new show ?thesis by (simp add: system_restart_from_store_def)
next
  case (sys_replica_permit_acquire aid' op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid' op_term gcp msu_marker st)"
    by (metis snd_conv)
  with old new show ?thesis
    by (simp add: system_apply_replica_permit_preserves_crash_fields)
next
  case (sys_primary_write_locked req pt)
  with old new show ?thesis
    by (simp add: system_apply_primary_write_preserves_crash_fields)
qed (use old new in \<open>auto simp: system_set_cs_observer_def system_recover_from_store_def
                                 system_complete_relocation_handoff_def\<close>)

text \<open>
  The acting primary's copy becomes crashed in two ways. Its node crashes,
  and every in-memory part of the primary resets. Or the master promotes
  another started copy, which takes over the shard with its own engine
  (\<open>system_hand_over_primary\<close>), and the replaced copy is closed.
\<close>

theorem crash_resets_primary_node:
  assumes step: "system_step st st'" and p: "sys_primary_aid st = Some aid"
    and old: "aid \<notin> sys_crashed_copies st" and new: "aid \<in> sys_crashed_copies st'"
  shows "sys_primary_aid st' = None \<and> sys_primary st' = primary_engine_initial
         \<and> sys_tracker st' = replication_tracker_initial no_ops_performed
         \<and> sys_permits st' = operation_permits_initial \<and> sys_held_doc_ids st' = {}
         \<and> sys_promotion st' = None \<and> sys_relocation st' = None
         \<and> sys_realtime st' = realtime_get_initial
         \<and> sys_listeners st' = refresh_listeners_initial \<and> sys_msu st' = msu_initial
         \<and> sys_primary_after_writes st' = Map.empty \<and> sys_replications st' = Map.empty
         \<and> sys_replica_after_writes st' = (\<lambda>_. Map.empty)
       \<or> (\<exists>a. a \<noteq> aid \<and> srv_primary (sys_routing st) = Some a
              \<and> a \<in> srv_serving (sys_routing st) \<and> a \<notin> sys_crashed_copies st
              \<and> st' = system_hand_over_primary a st)"
  using step
proof (cases rule: system_step.cases)
  case (sys_crash_primary p')
  then show ?thesis by simp
next
  case (sys_crash_replica r)
  with old new p show ?thesis by auto
next
  case (sys_start_promotion a)
  with p show ?thesis by auto
next
  case (sys_restart_from_store a locs)
  with old new show ?thesis by (simp add: system_restart_from_store_def)
next
  case (sys_replica_permit_acquire aid' op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid' op_term gcp msu_marker st)"
    by (metis snd_conv)
  with old new show ?thesis
    by (simp add: system_apply_replica_permit_preserves_crash_fields)
next
  case (sys_primary_write_locked req pt)
  with old new show ?thesis
    by (simp add: system_apply_primary_write_preserves_crash_fields)
qed (use old new in \<open>auto simp: system_set_cs_observer_def system_recover_from_store_def
                                 system_complete_relocation_handoff_def\<close>)

text \<open>
  A crashed copy comes back only by a restart: the master has allocated it
  as the primary from its store, no copy acts as primary, and the restart
  replays each store operation above the commit's local checkpoint once.
\<close>

theorem crashed_copy_inert:
  assumes r: "system_reachable st" and step: "system_step st st'"
    and dead: "aid \<in> sys_crashed_copies st"
  shows "aid \<in> sys_crashed_copies st' \<and> sys_primary_aid st' \<noteq> Some aid
         \<and> sys_replicas st' aid = sys_replicas st aid
         \<and> system_durable_store st' aid = system_durable_store st aid
       \<or> srv_primary (sys_routing st) = Some aid \<and> aid \<in> system_initializing_copies st
         \<and> sys_primary_aid st = None
         \<and> (\<exists>locs. distinct locs \<and> set locs = store_replay_locations (sys_stores st aid)
              \<and> st' = system_restart_from_store aid locs st)"
proof -
  have ok: "system_crashed_ok st" by (rule system_reachable_crashed_ok[OF r])
  have r': "system_reachable st'"
    using r step by (rule document_write_system.reachable_step)
  from system_step_crashed_inert[OF ok step dead] show ?thesis
  proof
    assume inert: "aid \<in> sys_crashed_copies st' \<and> sys_replicas st' aid = sys_replicas st aid
                   \<and> sys_stores st' aid = sys_stores st aid"
    have "sys_primary_aid st' \<noteq> Some aid"
      using system_reachable_crashed_ok[OF r'] inert by (auto simp: system_crashed_ok_def)
    with inert dead show ?thesis
      by (simp add: system_durable_store_def)
  next
    assume "srv_primary (sys_routing st) = Some aid \<and> aid \<in> system_initializing_copies st
            \<and> sys_primary_aid st = None
            \<and> (\<exists>locs. distinct locs \<and> set locs = store_replay_locations (sys_stores st aid)
                 \<and> st' = system_restart_from_store aid locs st)"
    then show ?thesis by blast
  qed
qed

text \<open>
  Non-vacuity (FIDELITY_GAPS A6). With one copy \<open>p\<close> and translog durability
  ASYNC, \<open>p\<close> indexes \<open>d\<close> and the write is acked before any translog sync. If
  \<open>p\<close>'s node then crashes, \<open>p\<close>'s store has neither the operation nor the
  document, so the acked write is gone from disk, as Java allows under
  \<^verbatim>\<open>index.translog.durability: async\<close>. If \<open>p\<close> first syncs its translog (the
  scheduled sync of \<^verbatim>\<open>IndexShard.maybeSyncTranslog\<close>), the crash keeps the
  operation in \<open>p\<close>'s store.
\<close>

lemma a6_crash_durability_witness:
  fixes p :: allocation_id and t :: primary_term and d :: document_id
    and c :: document_content and orig :: operation_origin
  shows "\<exists>st st' w. system_reachable st \<and> system_step st st'
           \<and> sys_durability st = Durability_async \<and> w \<in> sys_acked_writes st
           \<and> sys_primary_aid st = Some p \<and> p \<in> sys_crashed_copies st'
           \<and> \<not> store_has_op (system_durable_store st' p)
                 (translog_op_of_replica_op (replica_op_of_receipt w))
           \<and> lucene_docs (db_lucene (system_durable_store st' p)) (wr_id w) = None"
    and "\<exists>st st' w. system_reachable st \<and> system_step st st'
           \<and> sys_durability st = Durability_async \<and> w \<in> sys_acked_writes st
           \<and> sys_primary_aid st = Some p \<and> p \<in> sys_crashed_copies st'
           \<and> store_has_op (system_durable_store st' p)
               (translog_op_of_replica_op (replica_op_of_receipt w))"
proof -
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c, pwr_refresh_policy = Refresh_none\<rparr>"
  define v where "v = primary_assigned_version req primary_engine_initial"
  define w where "w = write_receipt_of req (Suc t) 0 v"
  have pol: "wr_refresh_policy w = Refresh_none"
    by (simp add: w_def write_receipt_of_def req_def)
  obtain s0 where r0: "system_reachable s0" and oc: "one_copy_state p (Suc t) s0"
    using index_created_witness by blast
  note facts = oc[unfolded one_copy_state_def]
  define s1 where "s1 = s0\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s0)\<rparr>"
  define s2 where "s2 =
    s1\<lparr>sys_permits := (sys_permits s1)\<lparr>op_active := op_active (sys_permits s1) + 1\<rparr>\<rparr>"
  define s3 where "s3 = system_apply_primary_write req (Suc t) s2"
  define s4 where "s4 =
    s3\<lparr>sys_replications :=
          (sys_replications s3)(w \<mapsto>
            mark_primary_applied (system_replication_targets s3)
              (system_unavailable_in_sync s3)
              (sampled_replication_operation (pes_msu (sys_primary s3))))\<rparr>"
  define s5 where "s5 = s4\<lparr>sys_acked_writes := insert w (sys_acked_writes s4),
                              sys_ack_history := insert w (sys_ack_history s4)\<rparr>"
  have "system_step s0 s1"
    unfolding s1_def
    by (rule sys_acquire_doc_lock) (simp add: facts holds_doc_id_lock_def)
  with r0 have r1: "system_reachable s1"
    by (rule document_write_system.reachable_step)
  have "system_step s1 s2"
    unfolding s2_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s1_def facts operation_permits_initial_def try_acquire_permit_def)
  with r1 have r2: "system_reachable s2"
    by (rule document_write_system.reachable_step)
  have s2_simps:
    "sys_held_doc_ids s2 = {d}" "op_active (sys_permits s2) = 1"
    "rt_primary_mode (sys_tracker s2)"
    "sys_terms s2 = primary_terms_initial (Suc t)" "sys_primary s2 = primary_engine_initial"
    "sys_replications s2 = Map.empty" "rt_in_sync (sys_tracker s2) = {p}"
    "rt_tracked (sys_tracker s2) = {p}" "srv_assigned (sys_routing s2) = {p}"
    "sys_primary_aid s2 = Some p"
    "sys_primary_after_writes s2 = Map.empty" "sys_durability s2 = Durability_async"
    "sys_accepted_writes s2 = {}" "sys_acked_writes s2 = {}"
    "sys_crashed_copies s2 = {}" "sys_stores s2 p = empty_store"
    by (simp_all add: s2_def s1_def facts operation_permits_initial_def)
  have "system_step s2 s3"
    unfolding s3_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s2) (pwr_id req)"
      by (simp add: s2_simps req_def holds_doc_id_lock_def)
    show "op_active (sys_permits s2) > 0"
      by (simp add: s2_simps)
    show "rt_primary_mode (sys_tracker s2)"
      by (simp add: s2_simps)
    show "Suc t = pts_operation (sys_terms s2)"
      by (simp add: s2_simps primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s2)"
      by (simp add: s2_simps primary_append_only_fresh_def req_def primary_auto_id_step_def
                    plan_auto_id_index_mode_def can_optimize_add_document_def
                    has_auto_generated_id_def)
  qed
  with r2 have r3: "system_reachable s3"
    by (rule document_write_system.reachable_step)
  have occ: "primary_write_ok (sys_primary s2) req"
    by (simp add: s2_simps req_def primary_write_ok_def primary_occ_ok_def
                  primary_if_seq_ok_def primary_version_ok_def
                  is_version_conflict_for_writes_def)
  have acc3: "sys_accepted_writes s3 = {w}"
    using system_apply_primary_write_accept(2)[OF occ, of "Suc t"]
    by (simp add: s3_def w_def v_def s2_simps primary_engine_initial_def lcp_initial_def
                  no_ops_performed_def)
  define op where "op = Translog_index d 0 (Suc t) v c"
  define loc1 where "loc1 = Translog_location 1 0 1"
  define tr3 where "tr3 = pes_translog (sys_primary s3)"
  have tr3: "tr3 = snd (translog_append op 1 translog_initial)"
    using system_apply_primary_write_accept(1)[OF occ, of "Suc t"]
    by (simp add: tr3_def s3_def s2_simps apply_primary_accept_translog op_def v_def req_def
                  primary_engine_initial_def lcp_initial_def no_ops_performed_def)
  have tr3_fields: "tl_ops tr3 = [loc1 \<mapsto> op]" "tl_synced tr3 = None"
    by (simp_all add: tr3 translog_append_fields loc1_def translog_initial_def)
  have op_w: "translog_op_of_replica_op (replica_op_of_receipt w) = op"
    by (simp add: translog_op_of_replica_op_def replica_op_of_receipt_def w_def
                  write_receipt_of_def req_def op_def)
  have s3_simps:
    "sys_replications s3 = Map.empty" "rt_in_sync (sys_tracker s3) = {p}"
    "rt_tracked (sys_tracker s3) = {p}" "srv_assigned (sys_routing s3) = {p}"
    "sys_primary_aid s3 = Some p"
    "sys_primary_after_writes s3 = Map.empty" "sys_durability s3 = Durability_async"
    "sys_acked_writes s3 = {}"
    "sys_crashed_copies s3 = {}" "sys_stores s3 p = empty_store"
    by (simp_all add: s3_def s2_simps system_apply_primary_write_preserves_replication
                      system_apply_primary_write_preserves_receipt_fields
                      system_apply_primary_write_preserves_after_write
                      system_apply_primary_write_preserves_durability
                      system_apply_primary_write_preserves_tracker
                      system_apply_primary_write_preserves_allocation_fields
                      system_apply_primary_write_preserves_crash_fields)
  have "system_step s3 s4"
    unfolding s4_def
    by (rule sys_mark_primary_applied) (simp_all add: acc3 s3_simps)
  with r3 have r4: "system_reachable s4"
    by (rule document_write_system.reachable_step)
  have ack4: "system_ack_ok s4 w"
    by (simp add: s4_def s3_simps pol system_ack_ok_def mark_primary_applied_may_ack_iff
                  system_replication_targets_def system_unavailable_in_sync_def
                  replication_operation_initial_def)
  have "system_step s4 s5"
    unfolding s5_def
    by (rule sys_ack_write[OF ack4])
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  have s5_simps: "w \<in> sys_acked_writes s5" "sys_durability s5 = Durability_async"
    "sys_primary_aid s5 = Some p" "sys_crashed_copies s5 = {}"
    "sys_stores s5 p = empty_store" "pes_translog (sys_primary s5) = tr3"
    by (simp_all add: s5_def s4_def s3_simps tr3_def)
  have last: "translog_last_location tr3 loc1"
    by (simp add: translog_last_location_def tr3_fields translog_location_le_refl)
  text \<open>Unsynced: the crash loses \<open>w\<close> from \<open>p\<close>'s store.\<close>
  obtain s6 where st6: "system_step s5 s6" and dead6: "p \<in> sys_crashed_copies s6"
    using crash_enabled(1)[OF s5_simps(3)] by blast
  have store6: "system_durable_store s6 p = store_after_crash empty_store tr3"
    using crash_keeps_durable_stores[OF st6 _ dead6] s5_simps
    by (simp add: system_durable_store_def copy_translog_def)
  have "\<not> store_has_op (system_durable_store s6 p)
           (translog_op_of_replica_op (replica_op_of_receipt w))"
    using translog_durable_unsynced[OF tr3_fields(2)]
    by (simp add: store6 store_has_op_def)
  moreover have "lucene_docs (db_lucene (system_durable_store s6 p)) (wr_id w) = None"
    by (simp add: store6 empty_store_def lucene_initial_def)
  ultimately show "\<exists>st st' w. system_reachable st \<and> system_step st st'
           \<and> sys_durability st = Durability_async \<and> w \<in> sys_acked_writes st
           \<and> sys_primary_aid st = Some p \<and> p \<in> sys_crashed_copies st'
           \<and> \<not> store_has_op (system_durable_store st' p)
                 (translog_op_of_replica_op (replica_op_of_receipt w))
           \<and> lucene_docs (db_lucene (system_durable_store st' p)) (wr_id w) = None"
    using r5 st6 s5_simps dead6 by blast
  text \<open>Synced first: the crash keeps \<open>w\<close>'s operation in \<open>p\<close>'s store.\<close>
  define s5y where "s5y =
    s5\<lparr>
      sys_primary := (sys_primary s5)\<lparr>
        pes_translog := translog_sync_up_to loc1 (pes_translog (sys_primary s5)),
        pes_lcp :=
          lcp_mark_persisted (lcp_processed_checkpoint (pes_lcp (sys_primary s5)))
            (pes_lcp (sys_primary s5))\<rparr>
    \<rparr>"
  have "system_step s5 s5y"
    unfolding s5y_def
    by (rule sys_primary_translog_sync) (simp_all add: s5_simps last)
  with r5 have r5y: "system_reachable s5y"
    by (rule document_write_system.reachable_step)
  have s5y_simps: "w \<in> sys_acked_writes s5y" "sys_durability s5y = Durability_async"
    "sys_primary_aid s5y = Some p" "sys_crashed_copies s5y = {}"
    "sys_stores s5y p = empty_store"
    "pes_translog (sys_primary s5y) = translog_sync_up_to loc1 tr3"
    by (simp_all add: s5y_def s5_simps)
  obtain s6y where st6y: "system_step s5y s6y" and dead6y: "p \<in> sys_crashed_copies s6y"
    using crash_enabled(1)[OF s5y_simps(3)] by blast
  have store6y: "system_durable_store s6y p =
                   store_after_crash empty_store (translog_sync_up_to loc1 tr3)"
    using crash_keeps_durable_stores[OF st6y _ dead6y] s5y_simps
    by (simp add: system_durable_store_def copy_translog_def)
  have "store_has_op (system_durable_store s6y p)
          (translog_op_of_replica_op (replica_op_of_receipt w))"
    using translog_durable_sync_last[OF last] tr3_fields(1)
    by (auto simp: store6y store_has_op_def op_w)
  then show "\<exists>st st' w. system_reachable st \<and> system_step st st'
           \<and> sys_durability st = Durability_async \<and> w \<in> sys_acked_writes st
           \<and> sys_primary_aid st = Some p \<and> p \<in> sys_crashed_copies st'
           \<and> store_has_op (system_durable_store st' p)
               (translog_op_of_replica_op (replica_op_of_receipt w))"
    using r5y st6y s5y_simps dead6y by blast
qed

subsection \<open>Restart from the store (M102, FIDELITY_GAPS A6)\<close>

text \<open>
  With no primary and no started copy, the master allocates an in-sync copy as
  primary from its own store (\<^verbatim>\<open>PrimaryShardAllocator\<close>, EXISTING_STORE), under
  the same allocation id and a higher term.
\<close>

lemma existing_store_primary_enabled:
  assumes "srv_primary (sys_routing st) = None" and "srv_serving (sys_routing st) = {}"
    and "aid \<in> rt_in_sync (srv_tracker (sys_routing st))"
  shows "\<exists>st'. system_step st st' \<and> srv_primary (sys_routing st') = Some aid
           \<and> aid \<in> system_initializing_copies st'
           \<and> srv_primary_term (sys_routing st') = Suc (srv_primary_term (sys_routing st))
           \<and> rt_in_sync (srv_tracker (sys_routing st')) = rt_in_sync (srv_tracker (sys_routing st))"
proof -
  let ?st' = "st\<lparr>sys_routing := initialize_existing_primary aid (sys_routing st)\<rparr>"
  have "system_step st ?st'"
    using assms by (rule sys_master_initialize_existing_primary)
  then show ?thesis
    using assms by (auto simp: system_initializing_copies_def)
qed

text \<open>
  A crashed copy that the master allocated this way restarts while no copy
  acts as primary. The step lists the store's operations above its local
  checkpoint, so it needs that set to be finite.
\<close>

lemma restart_from_store_enabled:
  assumes "srv_primary (sys_routing st) = Some aid" and "aid \<in> system_initializing_copies st"
    and "rt_in_sync (srv_tracker (sys_routing st)) \<noteq> {}" and "sys_primary_aid st = None"
    and "aid \<in> sys_crashed_copies st"
    and "finite (store_replay_locations (sys_stores st aid))"
  shows "\<exists>st'. system_step st st' \<and> sys_primary_aid st' = Some aid
           \<and> aid \<notin> sys_crashed_copies st'"
proof -
  obtain locs where "set locs = store_replay_locations (sys_stores st aid)" "distinct locs"
    using finite_distinct_list[OF assms(6)] by blast
  with assms have "system_step st (system_restart_from_store aid locs st)"
    by (intro sys_restart_from_store) auto
  then show ?thesis by (auto simp: system_restart_from_store_def)
qed

text \<open>
  A step that brings a crashed copy back on a reachable state is a restart
  from that copy's store, which the master allocated as primary while no copy
  acted as primary. Afterwards the copy acts as primary at the routing's term.
  Its translog holds the store's operations in a new generation. It has
  processed every operation in its store. A document that no replayed
  operation names is the commit's, and the flush commits the replayed
  documents.
\<close>

theorem restart_replays_store:
  assumes r: "system_reachable st" and step: "system_step st st'"
    and dead: "aid \<in> sys_crashed_copies st" and live: "aid \<notin> sys_crashed_copies st'"
  shows "srv_primary (sys_routing st) = Some aid \<and> aid \<in> system_initializing_copies st
         \<and> sys_primary_aid st = None
         \<and> sys_primary_aid st' = Some aid \<and> sys_routing st' = sys_routing st
         \<and> sys_terms st' = primary_terms_initial (srv_primary_term (sys_routing st))
         \<and> tl_ops (pes_translog (sys_primary st')) = tl_ops (db_translog (sys_stores st aid))
         \<and> tl_generation (pes_translog (sys_primary st'))
             = Suc (tl_generation (db_translog (sys_stores st aid)))
         \<and> (\<forall>loc tlop. tl_ops (db_translog (sys_stores st aid)) loc = Some tlop \<longrightarrow>
              lcp_has_processed (pes_lcp (sys_primary st')) (translog_op_seq_no tlop))
         \<and> (\<forall>d. (\<forall>loc tlop. tl_ops (db_translog (sys_stores st aid)) loc = Some tlop
                   \<and> db_local_checkpoint (sys_stores st aid) < translog_op_seq_no tlop
                   \<longrightarrow> translog_op_doc tlop \<noteq> Some d)
              \<longrightarrow> lucene_docs (pes_lucene (sys_primary st')) d
                    = lucene_docs (db_lucene (sys_stores st aid)) d
                \<and> lucene_meta (pes_lucene (sys_primary st')) d
                    = lucene_meta (db_lucene (sys_stores st aid)) d)
         \<and> lucene_docs (db_lucene (sys_stores st' aid)) = lucene_docs (pes_lucene (sys_primary st'))"
proof -
  from crashed_copy_inert[OF r step dead] live
  obtain locs where g: "srv_primary (sys_routing st) = Some aid"
      "aid \<in> system_initializing_copies st" "sys_primary_aid st = None"
    and locs: "set locs = store_replay_locations (sys_stores st aid)"
    and st': "st' = system_restart_from_store aid locs st"
    by blast
  let ?db = "sys_stores st aid"
  define e where "e = restart_engine ?db locs"
  have e_fold: "e = replay_fold (db_translog ?db) locs (store_engine ?db locs)"
    by (simp add: e_def restart_engine_replay_fold)
  have fields: "pes_translog (sys_primary st') = res_translog e"
    "pes_lucene (sys_primary st') = res_lucene e"
    "pes_lcp (sys_primary st') = fill_seq_no_gaps_lcp (res_lcp e)"
    "lucene_docs (db_lucene (sys_stores st' aid)) = lucene_docs (res_lucene e)"
    by (simp_all add: st' system_restart_from_store_def restarted_primary_def
                      engine_of_replica_def e_def primary_commit_def capture_baseline_def
                      lucene_flush_def Let_def)
  have st'_fields: "sys_primary_aid st' = Some aid" "sys_routing st' = sys_routing st"
    "sys_terms st' = primary_terms_initial (srv_primary_term (sys_routing st))"
    by (simp_all add: st' system_restart_from_store_def)
  have tr: "res_translog e = translog_reopen (db_translog ?db)"
    by (simp add: e_fold replay_fold_translog store_engine_def)
  have processed: "lcp_has_processed (pes_lcp (sys_primary st')) (translog_op_seq_no tlop)"
    if op: "tl_ops (db_translog ?db) loc = Some tlop" for loc tlop
  proof (cases "db_local_checkpoint ?db < translog_op_seq_no tlop")
    case True
    with op locs have "loc \<in> set locs" by (auto simp: store_replay_locations_def)
    then have "lcp_has_processed (res_lcp e) (translog_op_seq_no tlop)"
      using op by (simp add: e_fold replay_fold_processes)
    then show ?thesis by (simp add: fields fill_seq_no_gaps_keeps_processed)
  next
    case False
    then have "lcp_has_processed (res_lcp (store_engine ?db locs)) (translog_op_seq_no tlop)"
      by (simp add: store_engine_def store_lcp_def lcp_has_processed_def)
    then have "lcp_has_processed (res_lcp e) (translog_op_seq_no tlop)"
      by (simp add: e_fold replay_fold_keeps_processed)
    then show ?thesis by (simp add: fields fill_seq_no_gaps_keeps_processed)
  qed
  have docs: "lucene_docs (pes_lucene (sys_primary st')) d = lucene_docs (db_lucene ?db) d
              \<and> lucene_meta (pes_lucene (sys_primary st')) d = lucene_meta (db_lucene ?db) d"
    if untouched: "\<forall>loc tlop. tl_ops (db_translog ?db) loc = Some tlop
                     \<and> db_local_checkpoint ?db < translog_op_seq_no tlop
                     \<longrightarrow> translog_op_doc tlop \<noteq> Some d" for d
  proof -
    have "\<forall>loc \<in> set locs. \<forall>tlop. tl_ops (db_translog ?db) loc = Some tlop
            \<longrightarrow> translog_op_doc tlop \<noteq> Some d"
      using untouched locs by (auto simp: store_replay_locations_def)
    from replay_fold_lucene_other[OF this, of "store_engine ?db locs"]
    show ?thesis by (simp add: fields e_fold store_engine_def)
  qed
  have translog: "tl_ops (pes_translog (sys_primary st')) = tl_ops (db_translog ?db)"
    "tl_generation (pes_translog (sys_primary st')) = Suc (tl_generation (db_translog ?db))"
    by (simp_all add: fields tr)
  have commit: "lucene_docs (db_lucene (sys_stores st' aid)) = lucene_docs (pes_lucene (sys_primary st'))"
    by (simp add: fields)
  from g st'_fields translog processed docs commit show ?thesis
    by blast
qed

text \<open>
  The run of the durability witness above, up to the ack: \<open>p\<close> acks a write
  of \<open>d\<close> at term \<open>Suc t\<close> under ASYNC before any translog sync.
\<close>

lemma a6_ack_state:
  fixes p :: allocation_id and t :: primary_term and d :: document_id
    and c :: document_content
  obtains st w where "system_reachable st" "w \<in> sys_acked_writes st"
    "w \<in> sys_ack_history st"
    "wr_id w = d" "wr_kind w = Primary_index" "wr_seq_no w = 0" "wr_term w = Suc t"
    "wr_content w = c"
    "sys_primary_aid st = Some p" "sys_crashed_copies st = {}" "sys_stores st p = empty_store"
    "sys_durability st = Durability_async"
    "tl_ops (pes_translog (sys_primary st)) =
       [Translog_location 1 0 1 \<mapsto> translog_op_of_replica_op (replica_op_of_receipt w)]"
    "tl_synced (pes_translog (sys_primary st)) = None"
    "srv_assigned (sys_routing st) = {p}" "srv_serving (sys_routing st) = {p}"
    "srv_primary (sys_routing st) = Some p" "srv_failed (sys_routing st) = {}"
    "rt_in_sync (srv_tracker (sys_routing st)) = {p}"
    "srv_primary_term (sys_routing st) = Suc t"
    "srv_relocation_target (sys_routing st) = None"
    "sys_used_allocations st = {p}" "sys_retired_allocations st = {}"
    "sys_own_stores st = {p}"
proof -
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = Origin_primary,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c, pwr_refresh_policy = Refresh_none\<rparr>"
  define v where "v = primary_assigned_version req primary_engine_initial"
  define w where "w = write_receipt_of req (Suc t) 0 v"
  have pol: "wr_refresh_policy w = Refresh_none"
    by (simp add: w_def write_receipt_of_def req_def)
  obtain s0 where r0: "system_reachable s0" and oc: "one_copy_state p (Suc t) s0"
    using index_created_witness by blast
  note facts = oc[unfolded one_copy_state_def]
  define s1 where "s1 = s0\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s0)\<rparr>"
  define s2 where "s2 =
    s1\<lparr>sys_permits := (sys_permits s1)\<lparr>op_active := op_active (sys_permits s1) + 1\<rparr>\<rparr>"
  define s3 where "s3 = system_apply_primary_write req (Suc t) s2"
  define s4 where "s4 =
    s3\<lparr>sys_replications :=
          (sys_replications s3)(w \<mapsto>
            mark_primary_applied (system_replication_targets s3)
              (system_unavailable_in_sync s3)
              (sampled_replication_operation (pes_msu (sys_primary s3))))\<rparr>"
  define s5 where "s5 = s4\<lparr>sys_acked_writes := insert w (sys_acked_writes s4),
                              sys_ack_history := insert w (sys_ack_history s4)\<rparr>"
  have "system_step s0 s1"
    unfolding s1_def
    by (rule sys_acquire_doc_lock) (simp add: facts holds_doc_id_lock_def)
  with r0 have r1: "system_reachable s1"
    by (rule document_write_system.reachable_step)
  have "system_step s1 s2"
    unfolding s2_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s1_def facts operation_permits_initial_def try_acquire_permit_def)
  with r1 have r2: "system_reachable s2"
    by (rule document_write_system.reachable_step)
  have s2_simps:
    "sys_held_doc_ids s2 = {d}" "op_active (sys_permits s2) = 1"
    "rt_primary_mode (sys_tracker s2)"
    "sys_terms s2 = primary_terms_initial (Suc t)" "sys_primary s2 = primary_engine_initial"
    "sys_replications s2 = Map.empty" "rt_in_sync (sys_tracker s2) = {p}"
    "rt_tracked (sys_tracker s2) = {p}" "srv_assigned (sys_routing s2) = {p}"
    "sys_primary_aid s2 = Some p"
    "sys_primary_after_writes s2 = Map.empty" "sys_durability s2 = Durability_async"
    "sys_accepted_writes s2 = {}" "sys_acked_writes s2 = {}"
    "sys_crashed_copies s2 = {}" "sys_stores s2 p = empty_store"
    by (simp_all add: s2_def s1_def facts operation_permits_initial_def)
  have "system_step s2 s3"
    unfolding s3_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s2) (pwr_id req)"
      by (simp add: s2_simps req_def holds_doc_id_lock_def)
    show "op_active (sys_permits s2) > 0"
      by (simp add: s2_simps)
    show "rt_primary_mode (sys_tracker s2)"
      by (simp add: s2_simps)
    show "Suc t = pts_operation (sys_terms s2)"
      by (simp add: s2_simps primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s2)"
      by (simp add: s2_simps primary_append_only_fresh_def req_def primary_auto_id_step_def
                    plan_auto_id_index_mode_def can_optimize_add_document_def
                    has_auto_generated_id_def)
  qed
  with r2 have r3: "system_reachable s3"
    by (rule document_write_system.reachable_step)
  have occ: "primary_write_ok (sys_primary s2) req"
    by (simp add: s2_simps req_def primary_write_ok_def primary_occ_ok_def
                  primary_if_seq_ok_def primary_version_ok_def
                  is_version_conflict_for_writes_def)
  have acc3: "sys_accepted_writes s3 = {w}"
    using system_apply_primary_write_accept(2)[OF occ, of "Suc t"]
    by (simp add: s3_def w_def v_def s2_simps primary_engine_initial_def lcp_initial_def
                  no_ops_performed_def)
  define op where "op = Translog_index d 0 (Suc t) v c"
  define loc1 where "loc1 = Translog_location 1 0 1"
  define tr3 where "tr3 = pes_translog (sys_primary s3)"
  have tr3: "tr3 = snd (translog_append op 1 translog_initial)"
    using system_apply_primary_write_accept(1)[OF occ, of "Suc t"]
    by (simp add: tr3_def s3_def s2_simps apply_primary_accept_translog op_def v_def req_def
                  primary_engine_initial_def lcp_initial_def no_ops_performed_def)
  have tr3_fields: "tl_ops tr3 = [loc1 \<mapsto> op]" "tl_synced tr3 = None"
    by (simp_all add: tr3 translog_append_fields loc1_def translog_initial_def)
  have op_w: "translog_op_of_replica_op (replica_op_of_receipt w) = op"
    by (simp add: translog_op_of_replica_op_def replica_op_of_receipt_def w_def
                  write_receipt_of_def req_def op_def)
  have s3_simps:
    "sys_replications s3 = Map.empty" "rt_in_sync (sys_tracker s3) = {p}"
    "rt_tracked (sys_tracker s3) = {p}" "srv_assigned (sys_routing s3) = {p}"
    "sys_primary_aid s3 = Some p"
    "sys_primary_after_writes s3 = Map.empty" "sys_durability s3 = Durability_async"
    "sys_acked_writes s3 = {}"
    "sys_crashed_copies s3 = {}" "sys_stores s3 p = empty_store"
    by (simp_all add: s3_def s2_simps system_apply_primary_write_preserves_replication
                      system_apply_primary_write_preserves_receipt_fields
                      system_apply_primary_write_preserves_after_write
                      system_apply_primary_write_preserves_durability
                      system_apply_primary_write_preserves_tracker
                      system_apply_primary_write_preserves_allocation_fields
                      system_apply_primary_write_preserves_crash_fields)
  have "system_step s3 s4"
    unfolding s4_def
    by (rule sys_mark_primary_applied) (simp_all add: acc3 s3_simps)
  with r3 have r4: "system_reachable s4"
    by (rule document_write_system.reachable_step)
  have ack4: "system_ack_ok s4 w"
    by (simp add: s4_def s3_simps pol system_ack_ok_def mark_primary_applied_may_ack_iff
                  system_replication_targets_def system_unavailable_in_sync_def
                  replication_operation_initial_def)
  have "system_step s4 s5"
    unfolding s5_def
    by (rule sys_ack_write[OF ack4])
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  have s5_simps: "w \<in> sys_acked_writes s5" "w \<in> sys_ack_history s5"
    "sys_primary_aid s5 = Some p" "sys_crashed_copies s5 = {}"
    "sys_stores s5 p = empty_store" "sys_durability s5 = Durability_async"
    "pes_translog (sys_primary s5) = tr3"
    by (simp_all add: s5_def s4_def s3_simps tr3_def)
  have routing: "sys_routing s5 = sys_routing s0"
    "sys_used_allocations s5 = sys_used_allocations s0"
    "sys_retired_allocations s5 = sys_retired_allocations s0"
    "sys_own_stores s5 = sys_own_stores s0"
    by (simp_all add: s5_def s4_def s3_def s2_def s1_def
                      system_apply_primary_write_preserves_allocation_fields
                      system_apply_primary_write_preserves_receipt_fields
                      system_apply_primary_write_preserves_crash_fields)
  have w_fields: "wr_id w = d" "wr_kind w = Primary_index" "wr_seq_no w = 0"
    "wr_term w = Suc t" "wr_content w = c"
    by (simp_all add: w_def write_receipt_of_def req_def)
  show ?thesis
  proof (rule that[of s5 w])
    show "tl_ops (pes_translog (sys_primary s5)) =
       [Translog_location 1 0 1 \<mapsto> translog_op_of_replica_op (replica_op_of_receipt w)]"
      using tr3_fields(1) by (simp add: s5_simps op_w loc1_def)
  qed (simp_all add: r5 s5_simps routing facts w_fields tr3_fields)
qed

text \<open>
  The same run, up to the sync: \<open>p\<close> acks a write of \<open>d\<close> at term \<open>Suc t\<close> and
  syncs its translog.
\<close>

lemma a6_synced_ack_state:
  fixes p :: allocation_id and t :: primary_term and d :: document_id
    and c :: document_content
  obtains st w where "system_reachable st" "w \<in> sys_acked_writes st"
    "wr_id w = d" "wr_kind w = Primary_index" "wr_seq_no w = 0" "wr_term w = Suc t"
    "wr_content w = c"
    "sys_primary_aid st = Some p" "sys_crashed_copies st = {}" "sys_stores st p = empty_store"
    "tl_ops (translog_durable (pes_translog (sys_primary st))) =
       [Translog_location 1 0 1 \<mapsto> translog_op_of_replica_op (replica_op_of_receipt w)]"
    "srv_assigned (sys_routing st) = {p}" "srv_serving (sys_routing st) = {p}"
    "srv_primary (sys_routing st) = Some p" "srv_failed (sys_routing st) = {}"
    "rt_in_sync (srv_tracker (sys_routing st)) = {p}"
    "srv_primary_term (sys_routing st) = Suc t"
    "srv_relocation_target (sys_routing st) = None"
    "sys_used_allocations st = {p}" "sys_retired_allocations st = {}"
    "w \<in> sys_ack_history st" "sys_own_stores st = {p}"
proof -
  obtain s5 w where r5: "system_reachable s5" and acked: "w \<in> sys_acked_writes s5"
    and ackh: "w \<in> sys_ack_history s5"
    and w_fields: "wr_id w = d" "wr_kind w = Primary_index" "wr_seq_no w = 0"
      "wr_term w = Suc t" "wr_content w = c"
    and s5: "sys_primary_aid s5 = Some p" "sys_crashed_copies s5 = {}"
      "sys_stores s5 p = empty_store" "sys_durability s5 = Durability_async"
    and tl5: "tl_ops (pes_translog (sys_primary s5)) =
       [Translog_location 1 0 1 \<mapsto> translog_op_of_replica_op (replica_op_of_receipt w)]"
      "tl_synced (pes_translog (sys_primary s5)) = None"
    and routing: "srv_assigned (sys_routing s5) = {p}" "srv_serving (sys_routing s5) = {p}"
      "srv_primary (sys_routing s5) = Some p" "srv_failed (sys_routing s5) = {}"
      "rt_in_sync (srv_tracker (sys_routing s5)) = {p}"
      "srv_primary_term (sys_routing s5) = Suc t"
      "srv_relocation_target (sys_routing s5) = None"
    and alloc: "sys_used_allocations s5 = {p}" "sys_retired_allocations s5 = {}"
    and own5: "sys_own_stores s5 = {p}"
    by (rule a6_ack_state)
  define loc1 where "loc1 = Translog_location 1 0 1"
  have last: "translog_last_location (pes_translog (sys_primary s5)) loc1"
    by (simp add: translog_last_location_def tl5(1) loc1_def translog_location_le_refl)
  define s5y where "s5y =
    s5\<lparr>
      sys_primary := (sys_primary s5)\<lparr>
        pes_translog := translog_sync_up_to loc1 (pes_translog (sys_primary s5)),
        pes_lcp :=
          lcp_mark_persisted (lcp_processed_checkpoint (pes_lcp (sys_primary s5)))
            (pes_lcp (sys_primary s5))\<rparr>
    \<rparr>"
  have "system_step s5 s5y"
    unfolding s5y_def
    by (rule sys_primary_translog_sync) (simp_all add: s5 last)
  with r5 have r5y: "system_reachable s5y"
    by (rule document_write_system.reachable_step)
  have s5y_simps: "w \<in> sys_acked_writes s5y"
    "sys_primary_aid s5y = Some p" "sys_crashed_copies s5y = {}"
    "sys_stores s5y p = empty_store" "sys_routing s5y = sys_routing s5"
    "sys_used_allocations s5y = sys_used_allocations s5"
    "sys_retired_allocations s5y = sys_retired_allocations s5"
    "w \<in> sys_ack_history s5y" "sys_own_stores s5y = {p}"
    by (simp_all add: s5y_def acked s5 ackh own5)
  have tl: "tl_ops (translog_durable (pes_translog (sys_primary s5y))) =
              [Translog_location 1 0 1 \<mapsto> translog_op_of_replica_op (replica_op_of_receipt w)]"
    using translog_durable_sync_last[OF last] tl5(1) by (simp add: s5y_def)
  show ?thesis
  proof (rule that[of s5y w])
    show "tl_ops (translog_durable (pes_translog (sys_primary s5y))) =
       [Translog_location 1 0 1 \<mapsto> translog_op_of_replica_op (replica_op_of_receipt w)]"
      by (rule tl)
  qed (simp_all add: r5y s5y_simps w_fields routing alloc)
qed

text \<open>
  Non-vacuity of the restart (FIDELITY_GAPS A6). \<open>p\<close> acks a write of \<open>d\<close> and
  syncs its translog, and its node crashes. The master fails \<open>p\<close>, which stays
  in the in-sync set as the last active copy, and allocates \<open>p\<close> again from
  its store at a higher term. \<open>p\<close> restarts from its store, which has no
  commit but has the synced operation. The replay puts the write back, so a
  realtime get of \<open>d\<close> returns it again. \<open>p\<close> then finishes its recovery, the
  master starts it, and it accepts a new write at a higher term than the
  write before the crash.
\<close>

lemma a6_restart_witness:
  fixes p :: allocation_id and t :: primary_term and d :: document_id
    and c c2 :: document_content
  shows "\<exists>st0 st1 st2 st3 w w2.
           system_reachable st0 \<and> w \<in> sys_acked_writes st0 \<and> sys_primary_aid st0 = Some p
           \<and> system_step st0 st1 \<and> p \<in> sys_crashed_copies st1 \<and> sys_primary_aid st1 = None
           \<and> system_step\<^sup>*\<^sup>* st1 st2 \<and> sys_primary_aid st2 = Some p
           \<and> p \<notin> sys_crashed_copies st2
           \<and> system_realtime_get st2 (wr_id w) = write_get_result w
           \<and> system_step\<^sup>*\<^sup>* st2 st3 \<and> w2 \<in> sys_accepted_writes st3 \<and> wr_term w < wr_term w2"
      (is ?restart)
    and "\<exists>st st' st'' w.
           system_reachable st \<and> system_step st st' \<and> p \<in> sys_crashed_copies st
           \<and> p \<notin> sys_crashed_copies st' \<and> sys_primary_aid st' = Some p
           \<and> p \<in> sys_own_stores st \<and> w \<in> sys_ack_history st
           \<and> store_has_op (sys_stores st p) (receipt_translog_op w)
           \<and> sys_acked_writes st' = {} \<and> w \<in> sys_kept_writes st'
           \<and> system_realtime_get st' (wr_id w) = write_get_result w
           \<and> system_step st' st'' \<and> rls_allowed (sys_listeners st'')
           \<and> w \<in> sys_kept_writes st''
           \<and> system_search_get st'' (wr_id w) = write_search_result w"
      (is ?kept)
proof -
  obtain s0 w where r0: "system_reachable s0" and acked: "w \<in> sys_acked_writes s0"
    and w: "wr_id w = d" "wr_kind w = Primary_index" "wr_seq_no w = 0" "wr_term w = Suc t"
      "wr_content w = c"
    and s0: "sys_primary_aid s0 = Some p" "sys_crashed_copies s0 = {}"
      "sys_stores s0 p = empty_store"
    and tl0: "tl_ops (translog_durable (pes_translog (sys_primary s0))) =
       [Translog_location 1 0 1 \<mapsto> translog_op_of_replica_op (replica_op_of_receipt w)]"
    and routing0: "srv_assigned (sys_routing s0) = {p}" "srv_serving (sys_routing s0) = {p}"
      "srv_primary (sys_routing s0) = Some p" "srv_failed (sys_routing s0) = {}"
      "rt_in_sync (srv_tracker (sys_routing s0)) = {p}"
      "srv_primary_term (sys_routing s0) = Suc t"
      "srv_relocation_target (sys_routing s0) = None"
    and alloc0: "sys_used_allocations s0 = {p}" "sys_retired_allocations s0 = {}"
    and ackh0: "w \<in> sys_ack_history s0" and own0: "sys_own_stores s0 = {p}"
    by (rule a6_synced_ack_state)
  text \<open>\<open>p\<close>'s node crashes.\<close>
  define s1 where "s1 =
    s0\<lparr>
      sys_stores := (sys_stores s0)(p :=
        store_after_crash (sys_stores s0 p) (pes_translog (sys_primary s0))),
      sys_crashed_copies := insert p (sys_crashed_copies s0),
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
      sys_line_copies := line_start_copies primary_engine_initial {} s0
    \<rparr>"
  have st1: "system_step s0 s1"
    unfolding s1_def by (rule sys_crash_primary[OF s0(1)])
  text \<open>The master fails \<open>p\<close>; as the last active copy it stays in-sync.\<close>
  define cv where "cv = cluster_state_value (srv_cluster (sys_routing s1))"
  define s2 where "s2 =
    s1\<lparr>sys_routing :=
          fail_and_promote p None (\<lambda>x. Some x) (Cluster_state_success cv) (sys_routing s1)\<rparr>"
  have st2: "system_step s1 s2"
    unfolding s2_def by (rule sys_fail_shard_copy)
  have routing2: "srv_primary (sys_routing s2) = None" "srv_serving (sys_routing s2) = {}"
    "srv_failed (sys_routing s2) = {p}" "srv_assigned (sys_routing s2) = {p}"
    "rt_in_sync (srv_tracker (sys_routing s2)) = {p}"
    "srv_primary_term (sys_routing s2) = Suc (Suc t)"
    by (simp_all add: s2_def s1_def cv_def fail_and_promote_def active_primary_fails_def
                      copy_failure_applies_def promoted_copy_def promotion_candidates_def
                      fail_shard_copy_def routing0 cluster_state_rmw_allowed_def
                      in_sync_after_removal_def copies_failed_with_def)
  text \<open>The master allocates \<open>p\<close> from its store at the next term.\<close>
  define s3 where "s3 = s2\<lparr>sys_routing := initialize_existing_primary p (sys_routing s2)\<rparr>"
  have st3: "system_step s2 s3"
    unfolding s3_def by (rule sys_master_initialize_existing_primary) (simp_all add: routing2)
  have routing3: "srv_primary (sys_routing s3) = Some p" "srv_serving (sys_routing s3) = {}"
    "srv_failed (sys_routing s3) = {}" "srv_assigned (sys_routing s3) = {p}"
    "rt_in_sync (srv_tracker (sys_routing s3)) = {p}"
    "srv_primary_term (sys_routing s3) = Suc (Suc (Suc t))"
    "p \<in> system_initializing_copies s3"
    by (simp_all add: s3_def routing2 system_initializing_copies_def)
  define db where "db = sys_stores s3 p"
  define op where "op = translog_op_of_replica_op (replica_op_of_receipt w)"
  define loc1 where "loc1 = Translog_location 1 0 1"
  have s3_simps: "sys_primary_aid s3 = None" "p \<in> sys_crashed_copies s3"
    "sys_stores s3 p = db" "sys_crashed_copies s3 = {p}" "sys_retired_allocations s3 = {}"
    by (simp_all add: s3_def s2_def s1_def s0 alloc0 db_def)
  have db: "db = store_after_crash empty_store (pes_translog (sys_primary s0))"
    by (simp add: db_def s3_def s2_def s1_def s0)
  have op_eq: "op = Translog_index d 0 (Suc t) (wr_version w) c"
    by (simp add: op_def translog_op_of_replica_op_def replica_op_of_receipt_def w)
  have db_fields: "tl_ops (db_translog db) = [loc1 \<mapsto> op]"
    "db_local_checkpoint db = no_ops_performed" "db_max_seq_no db = no_ops_performed"
    "db_lucene db = lucene_initial"
    by (simp_all add: db tl0 op_def loc1_def empty_store_def)
  have replay_locs: "store_replay_locations db = {loc1}"
    by (auto simp: store_replay_locations_def db_fields op_eq no_ops_performed_def)
  text \<open>\<open>p\<close> restarts from its store and replays the synced operation.\<close>
  define s4 where "s4 = system_restart_from_store p [loc1] s3"
  have st4: "system_step s3 s4"
    unfolding s4_def
    by (rule sys_restart_from_store) (simp_all add: routing3 s3_simps replay_locs)
  define rop where "rop =
    \<lparr>ro_id = d, ro_kind = Replica_index, ro_seq_no = 0, ro_primary_term = Suc t,
     ro_origin = Origin_local_translog_recovery, ro_doc_version = wr_version w,
     ro_content = c\<rparr>"
  define e0 where "e0 = store_engine db [loc1]"
  have e0_fields: "res_version_map e0 = lvm_initial" "res_lcp e0 = store_lcp db"
    "res_msu e0 = 0" "res_lucene e0 = lucene_initial"
    by (simp_all add: e0_def store_engine_def replay_max_seq_no_def db_fields op_eq
                      no_ops_performed_def)
  have outcome: "replay_outcome e0 rop = Replica_apply"
    by (simp add: replay_outcome_def e0_fields rop_def has_been_processed_before_def
                  lcp_has_processed_def store_lcp_def db_fields no_ops_performed_def
                  msu_allows_append_only_def replay_compare_def resolve_doc_version_def
                  lvm_get_def lvm_get_for_write_def lvm_initial_def version_lookup_empty_def
                  lucene_version_of_def lucene_initial_def)
  have e_eq: "restart_engine db [loc1] = apply_replica_op rop e0"
    by (simp add: restart_engine_def db_fields e0_def[symmetric] replay_translog_op_def op_eq
                  rop_def[symmetric] replay_replica_op_def outcome)
  have e_vm: "lvm_get (res_version_map (restart_engine db [loc1])) d =
                Some (Index_version 0 (Suc t) (wr_version w))"
    by (simp add: e_eq apply_replica_op_def rop_def Let_def e0_fields lvm_get_def
                  lvm_get_for_write_def lvm_put_index_def)
  have e_lucene: "lucene_docs (res_lucene (restart_engine db [loc1])) d = Some c"
    by (simp add: e_eq apply_replica_op_def rop_def Let_def e0_fields lucene_index_doc_def
                  lucene_index_def)
  have get4: "system_realtime_get s4 (wr_id w) = write_get_result w"
    by (simp add: s4_def system_restart_from_store_def s3_simps system_realtime_get_def
                  restarted_primary_def engine_of_replica_def primary_realtime_get_def e_vm
                  e_lucene is_delete_version_def internal_searcher_get_def write_get_result_def
                  w)
  have lcp4: "0 \<le> lcp_processed_checkpoint (res_lcp (restart_engine db [loc1]))"
    by (simp add: e_eq apply_replica_op_lcp mark_replica_seq_processed_def e0_fields rop_def
                  store_lcp_def db_fields lcp_mark_processed_def advance_processed_checkpoint_def
                  no_ops_performed_def Let_def replica_mark_persisted_from_translog_def
                  origin_is_from_translog_def One_nat_def)
  have fill_mono: "lcp_processed_checkpoint X \<le> lcp_processed_checkpoint (fill_seq_no_gaps_lcp X)"
    for X
    by (simp add: fill_seq_no_gaps_lcp_def lcp_apply_gap_noops_def
                  lcp_set_processed_checkpoint_def Let_def)
  have s4_simps: "sys_routing s4 = sys_routing s3" "sys_primary_aid s4 = Some p"
    "sys_terms s4 = primary_terms_initial (Suc (Suc (Suc t)))"
    "sys_tracker s4 = replication_tracker_initial no_ops_performed"
    "sys_promotion s4 = None" "sys_retired_allocations s4 = {}"
    "\<not> rls_allowed (sys_listeners s4)" "sys_held_doc_ids s4 = {}"
    "sys_permits s4 = operation_permits_initial" "sys_crashed_copies s4 = {}"
    "0 \<le> lcp_processed_checkpoint (pes_lcp (sys_primary s4))"
    using order_trans[OF lcp4 fill_mono]
    by (simp_all add: s4_def system_restart_from_store_def routing3 s3_simps
                      restarted_primary_def engine_of_replica_def refresh_listeners_initial_def)
  text \<open>\<open>p\<close> finishes its recovery, the master starts it and it activates.\<close>
  define s5 where "s5 =
    s4\<lparr>sys_listeners := public_shard_refresh (enable_refresh_listeners (sys_listeners s4)),
        sys_refreshed_writes := sys_accepted_writes s4\<rparr>"
  have st5: "system_step s4 s5"
    unfolding s5_def
    by (rule sys_primary_post_recovery) (simp add: s4_simps)
  define s6 where "s6 = s5\<lparr>sys_routing := start_replica p (sys_routing s5)\<rparr>"
  have st6: "system_step s5 s6"
    unfolding s6_def
    by (rule sys_master_start_primary)
       (simp_all add: s5_def s4_simps routing3 system_initializing_copies_def
                      primary_terms_initial_def public_shard_refresh_preserves_allowed
                      enable_refresh_listeners_def)
  define lc where "lc = lcp_processed_checkpoint (pes_lcp (sys_primary s6))"
  have lc: "0 \<le> lc"
    using s4_simps(11) by (simp add: lc_def s6_def s5_def)
  have "\<exists>T. activate_primary_mode p lc (sys_tracker s6) = Some T"
    using lc
    by (simp add: activate_primary_mode_def s6_def s5_def s4_simps
                  replication_tracker_initial_def no_ops_performed_def)
  then obtain T where T: "activate_primary_mode p lc (sys_tracker s6) = Some T"
    by blast
  have modeT: "rt_primary_mode T"
    using T
    by (auto simp: activate_primary_mode_def advance_global_checkpoint_def
                   update_local_checkpoint_def add_in_sync_def clear_pending_in_sync_def
             split: if_splits)
  define s7 where "s7 = s6\<lparr>sys_tracker := T\<rparr>"
  have st7: "system_step s6 s7"
    unfolding s7_def
    by (rule sys_tracker_activate_primary[OF T])
       (simp_all add: lc_def s6_def s5_def s4_simps routing3 primary_terms_initial_def)
  text \<open>\<open>p\<close> takes the uid lock and a permit, and accepts a new write of \<open>d\<close>.\<close>
  define req2 where "req2 =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = Origin_primary,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c2, pwr_refresh_policy = Refresh_none\<rparr>"
  define s8 where "s8 = s7\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s7)\<rparr>"
  have st8: "system_step s7 s8"
    unfolding s8_def
    by (rule sys_acquire_doc_lock)
       (simp add: s7_def s6_def s5_def s4_simps holds_doc_id_lock_def)
  define s9 where "s9 =
    s8\<lparr>sys_permits := (sys_permits s8)\<lparr>op_active := op_active (sys_permits s8) + 1\<rparr>\<rparr>"
  have st9: "system_step s8 s9"
    unfolding s9_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s8_def s7_def s6_def s5_def s4_simps modeT operation_permits_initial_def
                      try_acquire_permit_def)
  have s9_simps: "sys_held_doc_ids s9 = {d}" "op_active (sys_permits s9) = 1"
    "rt_primary_mode (sys_tracker s9)"
    "sys_terms s9 = primary_terms_initial (Suc (Suc (Suc t)))"
    by (simp_all add: s9_def s8_def s7_def s6_def s5_def s4_simps modeT
                      operation_permits_initial_def)
  define s10 where "s10 = system_apply_primary_write req2 (Suc (Suc (Suc t))) s9"
  have st10: "system_step s9 s10"
    unfolding s10_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s9) (pwr_id req2)"
      by (simp add: s9_simps req2_def holds_doc_id_lock_def)
    show "op_active (sys_permits s9) > 0"
      by (simp add: s9_simps)
    show "rt_primary_mode (sys_tracker s9)"
      by (simp add: s9_simps)
    show "Suc (Suc (Suc t)) = pts_operation (sys_terms s9)"
      by (simp add: s9_simps primary_terms_initial_def)
    show "primary_append_only_fresh req2 (sys_primary s9)"
      by (simp add: primary_append_only_fresh_def req2_def primary_auto_id_step_def
                    plan_auto_id_index_mode_def can_optimize_add_document_def
                    has_auto_generated_id_def)
  qed
  have occ2: "primary_write_ok (sys_primary s9) req2"
    by (simp add: req2_def primary_write_ok_def primary_occ_ok_def primary_if_seq_ok_def
                  primary_version_ok_def is_version_conflict_for_writes_def)
  define w2 where "w2 =
    write_receipt_of req2 (Suc (Suc (Suc t))) (lcp_max_seq_no (pes_lcp (sys_primary s9)) + 1)
      (primary_assigned_version req2 (sys_primary s9))"
  have acc10: "w2 \<in> sys_accepted_writes s10"
    using system_apply_primary_write_accept(2)[OF occ2, of "Suc (Suc (Suc t))"]
    by (simp add: s10_def w2_def)
  have term2: "wr_term w < wr_term w2"
    by (simp add: w w2_def write_receipt_of_def)
  have run1: "system_step\<^sup>*\<^sup>* s1 s4"
    using st2 st3 st4 by (meson converse_rtranclp_into_rtranclp r_into_rtranclp)
  have run2: "system_step\<^sup>*\<^sup>* s4 s10"
    using st5 st6 st7 st8 st9 st10
    by (meson converse_rtranclp_into_rtranclp r_into_rtranclp)
  have s1_simps: "p \<in> sys_crashed_copies s1" "sys_primary_aid s1 = None"
    by (simp_all add: s1_def)
  have live4: "p \<notin> sys_crashed_copies s4"
    using s4_simps(10) by simp
  show ?restart
    using r0 acked s0(1) st1 s1_simps run1 s4_simps(2) live4 get4 run2 acc10 term2 by blast
  text \<open>
    M104: the store \<open>p\<close> restarts from is of its own line and holds the
    synced operation, so the restart keeps the acked write, and the
    post-recovery refresh shows it to searches.
  \<close>
  have r3: "system_reachable s3"
    using r0 st1 st2 st3 by (meson document_write_system.reachable_step)
  have r5: "system_reachable s5"
    using r3 st4 st5 by (meson document_write_system.reachable_step)
  have own3: "p \<in> sys_own_stores s3" and ackh3: "w \<in> sys_ack_history s3"
    by (simp_all add: s3_def s2_def s1_def own0 ackh0)
  have hist3: "w \<in> sys_history s3"
    using system_reachable_history_sets_ok[OF r3] ackh3 by (auto simp: system_history_sets_ok_def)
  have rop_w: "receipt_translog_op w = op"
    by (simp add: receipt_translog_op_def op_def)
  have has3: "store_has_op (sys_stores s3 p) (receipt_translog_op w)"
    using db_fields(1) by (auto simp: store_has_op_def s3_simps(3) rop_w intro!: exI[of _ loc1])
  have kept4: "sys_kept_writes s4 = restart_kept_writes p s3"
    by (simp add: s4_def system_restart_from_store_def)
  have w4: "w \<in> sys_kept_writes s4"
    using hist3 has3 own3 by (simp add: kept4 restart_kept_writes_def)
  have acked4: "sys_acked_writes s4 = {}"
    by (simp add: s4_def system_restart_from_store_def)
  have seq4: "wr_seq_no w' = 0" if "w' \<in> sys_kept_writes s4" for w'
  proof -
    have "store_has_op db (receipt_translog_op w')"
      using that own3 by (simp add: kept4 restart_kept_writes_def s3_simps(3))
    then have "receipt_translog_op w' = op"
      using db_fields(1) by (auto simp: store_has_op_def split: if_splits)
    then show ?thesis
      using receipt_translog_op_simps(2)[of w'] by (simp add: op_eq)
  qed
  have s5_fields: "sys_kept_writes s5 = sys_kept_writes s4" "sys_accepted_writes s5 = {}"
    "rls_allowed (sys_listeners s5)"
    by (simp_all add: s5_def s4_def system_restart_from_store_def
                      public_shard_refresh_preserves_allowed enable_refresh_listeners_def)
  have ref5: "searcher_refreshed (rls_searcher (sys_listeners s5))"
    by (simp add: s5_def rls_searcher_public_shard_refresh)
  have w5: "w \<in> sys_kept_writes s5"
    using w4 s5_fields(1) by simp
  have nsup: "\<not> receipt_superseded (sys_kept_writes s5 \<union> sys_accepted_writes s5) w"
    using seq4 w(3) s5_fields(1,2) by (auto simp: receipt_superseded_def)
  have "w \<in> {w \<in> sys_kept_writes s5. searcher_refreshed (rls_searcher (sys_listeners s5))}
            \<union> sys_refreshed_writes s5"
    using w5 ref5 by simp
  with system_reachable_kept_search_ok[OF r5]
  have "receipt_superseded (sys_kept_writes s5 \<union> sys_accepted_writes s5) w
        \<or> engine_visible_in_scope (rls_searcher (sys_listeners s5)) Searcher_external (wr_id w) =
            write_search_result w"
    unfolding system_kept_search_ok_def search_receipts_ok_def by blast
  with nsup have search5: "system_search_get s5 (wr_id w) = write_search_result w"
    by (simp add: system_search_get_def)
  show ?kept
    using r3 st4 s3_simps(2) live4 s4_simps(2) own3 ackh3 has3 acked4 w4 get4 st5 s5_fields(3)
      w5 search5
    by blast
qed

subsection \<open>The write history across crashes (M103, FIDELITY_GAPS A6)\<close>

text \<open>
  \<open>sys_history\<close> records every write a primary accepted and
  \<open>sys_ack_history\<close> every write a client saw acked. They are not a node's
  state: no crash, restart, recovery or change of primary clears them, while
  \<open>sys_accepted_writes\<close> and \<open>sys_acked_writes\<close> keep only the writes of the
  acting primary's engine. A copy takes writes only in primary mode, at its
  operation term, and it enters primary mode only at a term above every write
  in the history: the master raises the index's term whenever it initializes a
  primary or promotes one (\<^verbatim>\<open>IndexMetadataUpdater.java:53-56\<close>,
  \<^verbatim>\<open>:90-97\<close>), a primary that recovers from its store starts at that term
  (\<^verbatim>\<open>IndexShard.java:464-465\<close>), and a promoted replica bumps to it before
  it activates (\<^verbatim>\<open>IndexShard.java:727-741\<close>). So no seqno and term name two
  writes in the history, also when a crash lost writes and the restarted
  primary hands out their seqnos again.
\<close>

theorem history_keeps_writes:
  assumes "system_step\<^sup>*\<^sup>* st st'"
  shows "sys_history st \<subseteq> sys_history st' \<and> sys_ack_history st \<subseteq> sys_ack_history st'"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  show ?case by simp
next
  case (step y z)
  show ?case
    using step(3) system_step_history_mono[OF step(2)] by blast
qed

theorem ack_record_in_history:
  assumes "system_reachable st"
  shows "sys_accepted_writes st \<subseteq> sys_history st"
    and "sys_acked_writes st \<subseteq> sys_ack_history st"
    and "sys_ack_history st \<subseteq> sys_history st"
  using system_reachable_history_sets_ok[OF assms]
  by (simp_all add: system_history_sets_ok_def)

theorem history_seqno_term_unique:
  assumes "system_reachable st" and "w \<in> sys_history st" and "w' \<in> sys_history st"
    and "wr_seq_no w = wr_seq_no w'" and "wr_term w = wr_term w'"
  shows "w = w'"
  using system_reachable_history_terms_ok[OF assms(1)] assms(2-5)
  by (simp add: system_history_terms_ok_def history_unique_def)

theorem primary_mode_entry_above_history:
  assumes r: "system_reachable st" and step: "system_step st st'"
    and before: "\<not> rt_primary_mode (sys_tracker st)"
    and after: "rt_primary_mode (sys_tracker st')"
  shows "\<forall>w \<in> sys_history st'. wr_term w < pts_operation (sys_terms st')"
proof -
  have inv: "system_history_terms_ok st"
    by (rule system_reachable_history_terms_ok[OF r])
  have entry: "sys_history st' = sys_history st
      \<and> ((\<exists>pps. sys_promotion st = Some pps \<and> pps_phase pps = Promotion_idle
            \<and> pts_operation (sys_terms st') = pps_primary_term pps)
         \<or> (sys_primary_aid st \<noteq> None \<and> sys_promotion st = None
            \<and> sys_terms st' = sys_terms st))"
    by (rule system_step_enters_primary_mode[OF system_reachable_guarantee[OF r]
               system_reachable_relocation_ok[OF r] step before after])
  then have h: "sys_history st' = sys_history st" by blast
  from entry show ?thesis
  proof (elim conjE disjE exE)
    fix pps
    assume pps: "sys_promotion st = Some pps" "pps_phase pps = Promotion_idle"
      and op: "pts_operation (sys_terms st') = pps_primary_term pps"
    have "history_terms_below (sys_history st) (pps_primary_term pps)"
      using inv pps by (simp add: system_history_terms_ok_def)
    with h op show ?thesis by (simp add: history_terms_below_def)
  next
    assume a: "sys_primary_aid st \<noteq> None" "sys_promotion st = None"
      "sys_terms st' = sys_terms st"
    have "history_terms_below (sys_history st) (pts_operation (sys_terms st))"
      using inv before a by (simp add: system_history_terms_ok_def)
    with h a(3) show ?thesis by (simp add: history_terms_below_def)
  qed
qed

lemma system_step_history_new:
  assumes step: "system_step st st'" and new: "w \<in> sys_history st'" "w \<notin> sys_history st"
  shows "rt_primary_mode (sys_tracker st) \<and> wr_term w = pts_operation (sys_terms st)"
  using step
proof (cases rule: system_step.cases)
  case (sys_primary_write_locked req pt)
  then show ?thesis
    using new
    by (cases "primary_write_ok (sys_primary st) req")
       (auto simp: system_apply_primary_write_history write_receipt_of_def)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using new by (simp add: system_apply_replica_permit_preserves_receipts)
qed (use new in \<open>auto simp: system_set_cs_observer_def system_hand_over_primary_def
                            system_recover_from_store_def system_restart_from_store_def
                            system_complete_relocation_handoff_def\<close>)

theorem writes_after_primary_mode_ends_use_higher_term:
  assumes r: "system_reachable st" and out: "\<not> rt_primary_mode (sys_tracker st)"
    and run: "system_step\<^sup>*\<^sup>* st st'"
    and w: "w \<in> sys_history st" and w': "w' \<in> sys_history st'" "w' \<notin> sys_history st"
  shows "wr_term w < wr_term w'"
proof -
  have "system_reachable st'
        \<and> (\<forall>v' \<in> sys_history st'. v' \<notin> sys_history st \<longrightarrow>
             (\<forall>v \<in> sys_history st. wr_term v < wr_term v'))
        \<and> (rt_primary_mode (sys_tracker st') \<longrightarrow>
             (\<forall>v \<in> sys_history st. wr_term v < pts_operation (sys_terms st')))"
    using run
  proof (induction rule: rtranclp_induct)
    case base
    show ?case using r out by simp
  next
    case (step y z)
    have ry: "system_reachable y"
      and new_y: "\<forall>v' \<in> sys_history y. v' \<notin> sys_history st \<longrightarrow>
                    (\<forall>v \<in> sys_history st. wr_term v < wr_term v')"
      and pm_y: "rt_primary_mode (sys_tracker y) \<longrightarrow>
                   (\<forall>v \<in> sys_history st. wr_term v < pts_operation (sys_terms y))"
      using step(3) by blast+
    have rz: "system_reachable z"
      using ry step(2) by (rule document_write_system.reachable_step)
    have sub_y: "sys_history st \<subseteq> sys_history y"
      using history_keeps_writes[OF step(1)] by blast
    have mono: "sys_history y \<subseteq> sys_history z"
      by (rule system_step_history_mono(1)[OF step(2)])
    have op_mono: "pts_operation (sys_terms y) \<le> pts_operation (sys_terms z)"
      by (rule system_reachable_operation_term_monotone[OF ry step(2)])
    have new_z: "\<forall>v' \<in> sys_history z. v' \<notin> sys_history st \<longrightarrow>
                   (\<forall>v \<in> sys_history st. wr_term v < wr_term v')"
    proof (intro ballI impI)
      fix v' v
      assume v': "v' \<in> sys_history z" "v' \<notin> sys_history st" and v: "v \<in> sys_history st"
      show "wr_term v < wr_term v'"
      proof (cases "v' \<in> sys_history y")
        case True
        then show ?thesis using new_y v'(2) v by blast
      next
        case False
        then have "rt_primary_mode (sys_tracker y) \<and> wr_term v' = pts_operation (sys_terms y)"
          using system_step_history_new[OF step(2) v'(1)] by blast
        then show ?thesis using pm_y v by auto
      qed
    qed
    have pm_z: "rt_primary_mode (sys_tracker z) \<longrightarrow>
                  (\<forall>v \<in> sys_history st. wr_term v < pts_operation (sys_terms z))"
    proof
      assume pz: "rt_primary_mode (sys_tracker z)"
      show "\<forall>v \<in> sys_history st. wr_term v < pts_operation (sys_terms z)"
      proof (cases "rt_primary_mode (sys_tracker y)")
        case True
        then show ?thesis using pm_y op_mono by (auto intro: less_le_trans)
      next
        case False
        have "\<forall>v \<in> sys_history z. wr_term v < pts_operation (sys_terms z)"
          by (rule primary_mode_entry_above_history[OF ry step(2) False pz])
        then show ?thesis using sub_y mono by blast
      qed
    qed
    show ?case using rz new_z pm_z by blast
  qed
  then show ?thesis using w w' by blast
qed

corollary writes_after_crash_use_higher_term:
  assumes r: "system_reachable st" and step: "system_step st st1"
    and p: "sys_primary_aid st = Some p" "p \<notin> sys_crashed_copies st"
      "p \<in> sys_crashed_copies st1"
    and run: "system_step\<^sup>*\<^sup>* st1 st2"
    and w: "w \<in> sys_history st" and w2: "w2 \<in> sys_history st2" "w2 \<notin> sys_history st1"
  shows "wr_term w < wr_term w2"
proof -
  have out: "\<not> rt_primary_mode (sys_tracker st1)"
    using crash_resets_primary_node[OF step p]
    by (auto simp: replication_tracker_initial_def system_hand_over_primary_def)
  have w1: "w \<in> sys_history st1"
    using w system_step_history_mono(1)[OF step] by blast
  show ?thesis
    by (rule writes_after_primary_mode_ends_use_higher_term[OF
               document_write_system.reachable_step[OF r step] out run w1 w2])
qed

text \<open>
  T3 over the write history. The current version of a document is the version
  of a write in the history (\<open>system_current_version_in_history\<close>), so a
  compare-and-set write is accepted only when its seqno and term name a write
  in the history: an index of the same document whose version is the
  document's current one. Under the internal version type with no expected
  version, that is also enough. The history covers the whole run, so the
  criterion holds across every crash and restart, and by
  \<open>history_seqno_term_unique\<close> the write a seqno and term name is unique.
\<close>

theorem seqno_occ_accept_names_history_write:
  assumes r: "system_reachable st"
    and cas: "pwr_if_seq_no req = Some if_seq_no"
      "pwr_if_primary_term req = Some if_primary_term"
    and acc: "fst (primary_write_step req pt (sys_primary st)) = Primary_accept"
  shows "\<exists>w \<in> sys_history st. wr_id w = pwr_id req \<and> wr_kind w = Primary_index
           \<and> wr_seq_no w = if_seq_no \<and> wr_term w = if_primary_term
           \<and> system_current_version st (pwr_id req) = Some (receipt_version w)"
proof -
  have "system_primary_occ_ok st req"
    using acc by (simp add: system_primary_occ_ok_def primary_write_step_outcome)
  then obtain v where cur: "system_current_version st (pwr_id req) = Some v"
    and nd: "\<not> is_delete_version v" and sv: "lvv_seq_no v = if_seq_no"
    and tv: "lvv_primary_term v = if_primary_term"
    using seqno_occ_matches_current_version[OF cas]
    by (auto simp: current_not_found_or_deleted_def current_seq_no_def
                   current_primary_term_def
             split: option.splits)
  obtain w where w: "w \<in> sys_history st" "wr_id w = pwr_id req" "receipt_version w = v"
    using system_current_version_in_history[OF r cur] by blast
  have "wr_kind w = Primary_index \<and> wr_seq_no w = if_seq_no \<and> wr_term w = if_primary_term"
    using w(3) nd sv tv
    by (cases "wr_kind w") (auto simp: receipt_version_def is_delete_version_def)
  with w cur show ?thesis by blast
qed

theorem seqno_occ_on_history:
  assumes r: "system_reachable st"
    and cas: "pwr_if_seq_no req = Some if_seq_no"
      "pwr_if_primary_term req = Some if_primary_term"
      "pwr_version_type req = Version_internal" "pwr_version req = versions_match_any"
  shows "fst (primary_write_step req pt (sys_primary st)) = Primary_accept
         \<longleftrightarrow> (\<exists>w \<in> sys_history st. wr_id w = pwr_id req \<and> wr_kind w = Primary_index
                \<and> wr_seq_no w = if_seq_no \<and> wr_term w = if_primary_term
                \<and> system_current_version st (pwr_id req) = Some (receipt_version w))"
proof (rule iffI)
  assume "fst (primary_write_step req pt (sys_primary st)) = Primary_accept"
  then show "\<exists>w \<in> sys_history st. wr_id w = pwr_id req \<and> wr_kind w = Primary_index
               \<and> wr_seq_no w = if_seq_no \<and> wr_term w = if_primary_term
               \<and> system_current_version st (pwr_id req) = Some (receipt_version w)"
    by (rule seqno_occ_accept_names_history_write[OF r cas(1,2)])
next
  assume "\<exists>w \<in> sys_history st. wr_id w = pwr_id req \<and> wr_kind w = Primary_index
            \<and> wr_seq_no w = if_seq_no \<and> wr_term w = if_primary_term
            \<and> system_current_version st (pwr_id req) = Some (receipt_version w)"
  then obtain w where k: "wr_kind w = Primary_index" and s: "wr_seq_no w = if_seq_no"
    and t: "wr_term w = if_primary_term"
    and cur: "system_current_version st (pwr_id req) = Some (receipt_version w)"
    by blast
  have "primary_occ_ok (primary_current_version (sys_primary st) (pwr_id req)) req"
    unfolding primary_cas_ok_iff[OF cas]
    using cur k s t by (simp add: system_current_version_def receipt_version_def
                                  is_delete_version_def)
  then show "fst (primary_write_step req pt (sys_primary st)) = Primary_accept"
    by (simp add: primary_write_step_outcome primary_write_ok_def)
qed

corollary seqno_occ_names_history_write:
  assumes r: "system_reachable st" and w: "w \<in> sys_history st"
    and cas: "pwr_if_seq_no req = Some (wr_seq_no w)"
      "pwr_if_primary_term req = Some (wr_term w)"
      "pwr_version_type req = Version_internal" "pwr_version req = versions_match_any"
  shows "fst (primary_write_step req pt (sys_primary st)) = Primary_accept
         \<longleftrightarrow> wr_id w = pwr_id req \<and> wr_kind w = Primary_index
             \<and> system_current_version st (pwr_id req) = Some (receipt_version w)"
proof -
  have u: "w' = w"
    if "w' \<in> sys_history st" "wr_seq_no w' = wr_seq_no w" "wr_term w' = wr_term w" for w'
    using history_seqno_term_unique[OF r that(1) w that(2,3)] .
  show ?thesis
    using seqno_occ_on_history[OF r cas, of pt] w u by blast
qed

corollary seqno_occ_unknown_rejected:
  assumes r: "system_reachable st"
    and cas: "pwr_if_seq_no req = Some if_seq_no"
      "pwr_if_primary_term req = Some if_primary_term"
    and none: "\<forall>w \<in> sys_history st. wr_seq_no w = if_seq_no \<longrightarrow> wr_term w \<noteq> if_primary_term"
  shows "fst (primary_write_step req pt (sys_primary st)) \<noteq> Primary_accept"
  using seqno_occ_accept_names_history_write[OF r cas, of pt] none by blast

text \<open>
  Non-vacuity of the write history (FIDELITY_GAPS A6). Under ASYNC, \<open>p\<close> acks
  a write \<open>w\<close> of \<open>d\<close> with seqno 0 before any translog sync, and its node
  crashes, so \<open>p\<close>'s store has lost \<open>w\<close>. The master fails \<open>p\<close> and
  allocates it again from its store at a higher term; \<open>p\<close> restarts with
  nothing to replay and accepts a new write \<open>w2\<close> of \<open>d\<close>, which gets seqno 0
  again, at the higher term. The ack record still has \<open>w\<close>, the history has
  both writes, and a compare-and-set naming \<open>w\<close>'s seqno and term is
  rejected: the document's current version is \<open>w2\<close>'s.
\<close>

lemma a6_history_witness:
  fixes p :: allocation_id and t :: primary_term and d :: document_id
    and c c2 :: document_content
  shows "\<exists>st0 st1 st2 w w2.
           system_reachable st0 \<and> sys_durability st0 = Durability_async
           \<and> w \<in> sys_acked_writes st0 \<and> sys_primary_aid st0 = Some p
           \<and> system_step st0 st1 \<and> p \<in> sys_crashed_copies st1
           \<and> \<not> store_has_op (system_durable_store st1 p)
                 (translog_op_of_replica_op (replica_op_of_receipt w))
           \<and> system_step\<^sup>*\<^sup>* st1 st2 \<and> sys_primary_aid st2 = Some p
           \<and> w \<in> sys_ack_history st2 \<and> w \<in> sys_history st2
           \<and> w2 \<in> sys_accepted_writes st2 \<and> w2 \<in> sys_history st2
           \<and> wr_id w2 = wr_id w \<and> wr_seq_no w2 = wr_seq_no w \<and> wr_term w < wr_term w2
           \<and> system_current_version st2 (wr_id w) = Some (receipt_version w2)
           \<and> (\<forall>req pt. pwr_id req = wr_id w \<longrightarrow> pwr_if_seq_no req = Some (wr_seq_no w)
                \<longrightarrow> pwr_if_primary_term req = Some (wr_term w)
                \<longrightarrow> fst (primary_write_step req pt (sys_primary st2)) \<noteq> Primary_accept)"
proof -
  obtain s0 w where r0: "system_reachable s0" and acked: "w \<in> sys_acked_writes s0"
    and ackh: "w \<in> sys_ack_history s0"
    and w: "wr_id w = d" "wr_kind w = Primary_index" "wr_seq_no w = 0" "wr_term w = Suc t"
      "wr_content w = c"
    and s0: "sys_primary_aid s0 = Some p" "sys_crashed_copies s0 = {}"
      "sys_stores s0 p = empty_store" "sys_durability s0 = Durability_async"
    and tl0: "tl_ops (pes_translog (sys_primary s0)) =
       [Translog_location 1 0 1 \<mapsto> translog_op_of_replica_op (replica_op_of_receipt w)]"
      "tl_synced (pes_translog (sys_primary s0)) = None"
    and routing0: "srv_assigned (sys_routing s0) = {p}" "srv_serving (sys_routing s0) = {p}"
      "srv_primary (sys_routing s0) = Some p" "srv_failed (sys_routing s0) = {}"
      "rt_in_sync (srv_tracker (sys_routing s0)) = {p}"
      "srv_primary_term (sys_routing s0) = Suc t"
      "srv_relocation_target (sys_routing s0) = None"
    and alloc0: "sys_used_allocations s0 = {p}" "sys_retired_allocations s0 = {}"
    and own0: "sys_own_stores s0 = {p}"
    by (rule a6_ack_state)
  text \<open>\<open>p\<close>'s node crashes before any sync.\<close>
  define s1 where "s1 =
    s0\<lparr>
      sys_stores := (sys_stores s0)(p :=
        store_after_crash (sys_stores s0 p) (pes_translog (sys_primary s0))),
      sys_crashed_copies := insert p (sys_crashed_copies s0),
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
      sys_line_copies := line_start_copies primary_engine_initial {} s0
    \<rparr>"
  have st1: "system_step s0 s1"
    unfolding s1_def by (rule sys_crash_primary[OF s0(1)])
  have dead1: "p \<in> sys_crashed_copies s1"
    by (simp add: s1_def)
  have lost: "\<not> store_has_op (system_durable_store s1 p)
                 (translog_op_of_replica_op (replica_op_of_receipt w))"
    using translog_durable_unsynced[OF tl0(2)]
    by (simp add: s1_def system_durable_store_def store_has_op_def)
  text \<open>The master fails \<open>p\<close>; as the last active copy it stays in-sync.\<close>
  define cv where "cv = cluster_state_value (srv_cluster (sys_routing s1))"
  define s2 where "s2 =
    s1\<lparr>sys_routing :=
          fail_and_promote p None (\<lambda>x. Some x) (Cluster_state_success cv) (sys_routing s1)\<rparr>"
  have st2: "system_step s1 s2"
    unfolding s2_def by (rule sys_fail_shard_copy)
  have routing2: "srv_primary (sys_routing s2) = None" "srv_serving (sys_routing s2) = {}"
    "srv_failed (sys_routing s2) = {p}" "srv_assigned (sys_routing s2) = {p}"
    "rt_in_sync (srv_tracker (sys_routing s2)) = {p}"
    "srv_primary_term (sys_routing s2) = Suc (Suc t)"
    by (simp_all add: s2_def s1_def cv_def fail_and_promote_def active_primary_fails_def
                      copy_failure_applies_def promoted_copy_def promotion_candidates_def
                      fail_shard_copy_def routing0 cluster_state_rmw_allowed_def
                      in_sync_after_removal_def copies_failed_with_def)
  text \<open>The master allocates \<open>p\<close> from its store at the next term.\<close>
  define s3 where "s3 = s2\<lparr>sys_routing := initialize_existing_primary p (sys_routing s2)\<rparr>"
  have st3: "system_step s2 s3"
    unfolding s3_def by (rule sys_master_initialize_existing_primary) (simp_all add: routing2)
  have routing3: "srv_primary (sys_routing s3) = Some p" "srv_serving (sys_routing s3) = {}"
    "srv_failed (sys_routing s3) = {}" "srv_assigned (sys_routing s3) = {p}"
    "rt_in_sync (srv_tracker (sys_routing s3)) = {p}"
    "srv_primary_term (sys_routing s3) = Suc (Suc (Suc t))"
    "p \<in> system_initializing_copies s3"
    by (simp_all add: s3_def routing2 system_initializing_copies_def)
  define db where "db = sys_stores s3 p"
  have s3_simps: "sys_primary_aid s3 = None" "p \<in> sys_crashed_copies s3"
    "sys_stores s3 p = db" "sys_crashed_copies s3 = {p}" "sys_retired_allocations s3 = {}"
    by (simp_all add: s3_def s2_def s1_def s0 alloc0 db_def)
  have db: "db = store_after_crash empty_store (pes_translog (sys_primary s0))"
    by (simp add: db_def s3_def s2_def s1_def s0)
  have db_fields: "tl_ops (db_translog db) = Map.empty"
    "db_local_checkpoint db = no_ops_performed" "db_max_seq_no db = no_ops_performed"
    by (simp_all add: db translog_durable_unsynced[OF tl0(2)] empty_store_def)
  have replay_locs: "store_replay_locations db = {}"
    by (simp add: store_replay_locations_def db_fields)
  text \<open>\<open>p\<close> restarts from its store, which has nothing to replay.\<close>
  define s4 where "s4 = system_restart_from_store p [] s3"
  have st4: "system_step s3 s4"
    unfolding s4_def
    by (rule sys_restart_from_store) (simp_all add: routing3 s3_simps replay_locs)
  have fill_mono: "lcp_processed_checkpoint X \<le> lcp_processed_checkpoint (fill_seq_no_gaps_lcp X)"
    for X
    by (simp add: fill_seq_no_gaps_lcp_def lcp_apply_gap_noops_def
                  lcp_set_processed_checkpoint_def Let_def)
  have lcp4: "lcp_max_seq_no (pes_lcp (sys_primary s4)) = no_ops_performed"
    "no_ops_performed \<le> lcp_processed_checkpoint (pes_lcp (sys_primary s4))"
    using fill_mono[of "store_lcp db"]
    by (simp_all add: s4_def system_restart_from_store_def s3_simps restarted_primary_def
                      engine_of_replica_def restart_engine_def store_engine_def store_lcp_def
                      db_fields)
  have vm4: "pes_version_map (sys_primary s4) = lvm_initial"
    by (simp add: s4_def system_restart_from_store_def s3_simps restarted_primary_def
                  engine_of_replica_def restart_engine_def store_engine_def)
  have s4_simps: "sys_routing s4 = sys_routing s3" "sys_primary_aid s4 = Some p"
    "sys_terms s4 = primary_terms_initial (Suc (Suc (Suc t)))"
    "sys_tracker s4 = replication_tracker_initial no_ops_performed"
    "sys_promotion s4 = None" "sys_retired_allocations s4 = {}"
    "\<not> rls_allowed (sys_listeners s4)" "sys_held_doc_ids s4 = {}"
    "sys_permits s4 = operation_permits_initial" "sys_crashed_copies s4 = {}"
    by (simp_all add: s4_def system_restart_from_store_def routing3 s3_simps
                      refresh_listeners_initial_def)
  text \<open>\<open>p\<close> finishes its recovery, the master starts it and it activates.\<close>
  define s5 where "s5 =
    s4\<lparr>sys_listeners := public_shard_refresh (enable_refresh_listeners (sys_listeners s4)),
        sys_refreshed_writes := sys_accepted_writes s4\<rparr>"
  have st5: "system_step s4 s5"
    unfolding s5_def
    by (rule sys_primary_post_recovery) (simp add: s4_simps)
  define s6 where "s6 = s5\<lparr>sys_routing := start_replica p (sys_routing s5)\<rparr>"
  have st6: "system_step s5 s6"
    unfolding s6_def
    by (rule sys_master_start_primary)
       (simp_all add: s5_def s4_simps routing3 system_initializing_copies_def
                      primary_terms_initial_def public_shard_refresh_preserves_allowed
                      enable_refresh_listeners_def)
  define lc where "lc = lcp_processed_checkpoint (pes_lcp (sys_primary s6))"
  have lc: "no_ops_performed \<le> lc"
    using lcp4(2) by (simp add: lc_def s6_def s5_def)
  have "\<exists>T. activate_primary_mode p lc (sys_tracker s6) = Some T"
    using lc
    by (simp add: activate_primary_mode_def s6_def s5_def s4_simps
                  replication_tracker_initial_def no_ops_performed_def)
  then obtain T where T: "activate_primary_mode p lc (sys_tracker s6) = Some T"
    by blast
  have modeT: "rt_primary_mode T"
    using T
    by (auto simp: activate_primary_mode_def advance_global_checkpoint_def
                   update_local_checkpoint_def add_in_sync_def clear_pending_in_sync_def
             split: if_splits)
  define s7 where "s7 = s6\<lparr>sys_tracker := T\<rparr>"
  have st7: "system_step s6 s7"
    unfolding s7_def
    by (rule sys_tracker_activate_primary[OF T])
       (simp_all add: lc_def s6_def s5_def s4_simps routing3 primary_terms_initial_def)
  text \<open>\<open>p\<close> takes the uid lock and a permit, and accepts a new write of \<open>d\<close>.\<close>
  define req2 where "req2 =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = Origin_primary,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c2, pwr_refresh_policy = Refresh_none\<rparr>"
  have req2_fields: "pwr_id req2 = d" "pwr_kind req2 = Primary_index"
    by (simp_all add: req2_def)
  define s8 where "s8 = s7\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s7)\<rparr>"
  have st8: "system_step s7 s8"
    unfolding s8_def
    by (rule sys_acquire_doc_lock)
       (simp add: s7_def s6_def s5_def s4_simps holds_doc_id_lock_def)
  define s9 where "s9 =
    s8\<lparr>sys_permits := (sys_permits s8)\<lparr>op_active := op_active (sys_permits s8) + 1\<rparr>\<rparr>"
  have st9: "system_step s8 s9"
    unfolding s9_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s8_def s7_def s6_def s5_def s4_simps modeT operation_permits_initial_def
                      try_acquire_permit_def)
  have s9_simps: "sys_held_doc_ids s9 = {d}" "op_active (sys_permits s9) = 1"
    "rt_primary_mode (sys_tracker s9)"
    "sys_terms s9 = primary_terms_initial (Suc (Suc (Suc t)))"
    "sys_primary s9 = sys_primary s4" "sys_primary_aid s9 = Some p"
    by (simp_all add: s9_def s8_def s7_def s6_def s5_def s4_simps modeT
                      operation_permits_initial_def)
  define s10 where "s10 = system_apply_primary_write req2 (Suc (Suc (Suc t))) s9"
  have st10: "system_step s9 s10"
    unfolding s10_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s9) (pwr_id req2)"
      by (simp add: s9_simps req2_def holds_doc_id_lock_def)
    show "op_active (sys_permits s9) > 0"
      by (simp add: s9_simps)
    show "rt_primary_mode (sys_tracker s9)"
      by (simp add: s9_simps)
    show "Suc (Suc (Suc t)) = pts_operation (sys_terms s9)"
      by (simp add: s9_simps primary_terms_initial_def)
    show "primary_append_only_fresh req2 (sys_primary s9)"
      by (simp add: primary_append_only_fresh_def req2_def primary_auto_id_step_def
                    plan_auto_id_index_mode_def can_optimize_add_document_def
                    has_auto_generated_id_def)
  qed
  have occ2: "primary_write_ok (sys_primary s9) req2"
    by (simp add: req2_def primary_write_ok_def primary_occ_ok_def primary_if_seq_ok_def
                  primary_version_ok_def is_version_conflict_for_writes_def)
  define w2 where "w2 =
    write_receipt_of req2 (Suc (Suc (Suc t))) (lcp_max_seq_no (pes_lcp (sys_primary s9)) + 1)
      (primary_assigned_version req2 (sys_primary s9))"
  have acc10: "w2 \<in> sys_accepted_writes s10"
    using system_apply_primary_write_accept(2)[OF occ2, of "Suc (Suc (Suc t))"]
    by (simp add: s10_def w2_def)
  have wh2: "w2 \<in> sys_history s10"
    using system_apply_primary_write_history(2)[OF occ2, of "Suc (Suc (Suc t))"]
    by (simp add: s10_def w2_def)
  have w2_fields: "wr_id w2 = wr_id w" "wr_seq_no w2 = wr_seq_no w" "wr_term w < wr_term w2"
    using lcp4(1)
    by (simp_all add: w2_def write_receipt_of_def req2_fields w s9_simps no_ops_performed_def)
  have fresh2: "fst (primary_auto_id_step req2 (pes_auto_id (sys_primary s9))) =
                  Some Lucene_add_document
                \<longrightarrow> lvm_get (pes_version_map (sys_primary s9)) (pwr_id req2) = None"
    using vm4
    by (simp add: s9_simps lvm_get_def lvm_get_for_write_def lvm_initial_def
                  version_lookup_empty_def)
  have cur10: "system_current_version s10 (wr_id w) = Some (receipt_version w2)"
    using primary_accept_current_version[OF fresh2, of "Suc (Suc (Suc t))"]
      system_apply_primary_write_accept(1)[OF occ2, of "Suc (Suc (Suc t))"]
    by (simp add: system_current_version_def s10_def receipt_version_def w2_def
                  write_receipt_of_def req2_fields w)
  have rej: "fst (primary_write_step req pt (sys_primary s10)) \<noteq> Primary_accept"
    if "pwr_id req = wr_id w" "pwr_if_seq_no req = Some (wr_seq_no w)"
      "pwr_if_primary_term req = Some (wr_term w)" for req pt
  proof -
    have cur: "current_primary_term (system_current_version s10 (pwr_id req)) =
                 Some (Suc (Suc (Suc t)))"
      using cur10 that(1)
      by (simp add: current_primary_term_def receipt_version_def w2_def
                    write_receipt_of_def req2_fields)
    have ne: "Suc (Suc (Suc t)) \<noteq> wr_term w"
      using w(4) by simp
    show ?thesis
      using seqno_occ_rejects_other_primary_term(2)[OF that(2,3) cur ne] by simp
  qed
  have aid10: "sys_primary_aid s10 = Some p"
    by (simp add: s10_def s9_simps system_apply_primary_write_preserves_allocation_fields)
  have run1: "system_step\<^sup>*\<^sup>* s1 s4"
    using st2 st3 st4 by (meson converse_rtranclp_into_rtranclp r_into_rtranclp)
  have run2: "system_step\<^sup>*\<^sup>* s4 s10"
    using st5 st6 st7 st8 st9 st10
    by (meson converse_rtranclp_into_rtranclp r_into_rtranclp)
  have run: "system_step\<^sup>*\<^sup>* s1 s10"
    using run1 run2 by (rule rtranclp_trans)
  have keep: "sys_history s0 \<subseteq> sys_history s10 \<and> sys_ack_history s0 \<subseteq> sys_ack_history s10"
    by (rule history_keeps_writes[OF converse_rtranclp_into_rtranclp[OF st1 run]])
  have wh0: "w \<in> sys_history s0"
    using ack_record_in_history(3)[OF r0] ackh by blast
  have facts10: "w \<in> sys_ack_history s10" "w \<in> sys_history s10"
    using keep ackh wh0 by blast+
  have "system_reachable s0 \<and> sys_durability s0 = Durability_async
           \<and> w \<in> sys_acked_writes s0 \<and> sys_primary_aid s0 = Some p
           \<and> system_step s0 s1 \<and> p \<in> sys_crashed_copies s1
           \<and> \<not> store_has_op (system_durable_store s1 p)
                 (translog_op_of_replica_op (replica_op_of_receipt w))
           \<and> system_step\<^sup>*\<^sup>* s1 s10 \<and> sys_primary_aid s10 = Some p
           \<and> w \<in> sys_ack_history s10 \<and> w \<in> sys_history s10
           \<and> w2 \<in> sys_accepted_writes s10 \<and> w2 \<in> sys_history s10
           \<and> wr_id w2 = wr_id w \<and> wr_seq_no w2 = wr_seq_no w \<and> wr_term w < wr_term w2
           \<and> system_current_version s10 (wr_id w) = Some (receipt_version w2)
           \<and> (\<forall>req pt. pwr_id req = wr_id w \<longrightarrow> pwr_if_seq_no req = Some (wr_seq_no w)
                \<longrightarrow> pwr_if_primary_term req = Some (wr_term w)
                \<longrightarrow> fst (primary_write_step req pt (sys_primary s10)) \<noteq> Primary_accept)"
    using r0 s0(4) acked s0(1) st1 dead1 lost run aid10 facts10 acc10 wh2 w2_fields cur10 rej
    by blast
  then show ?thesis by blast
qed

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
  assumes "sys_replications st w = Some rop"
    and "\<not> rop_finished rop"
  shows "\<not> system_ack_ok st w"
  using assms by (simp add: system_ack_ok_def replication_may_ack_def)

lemma system_request_without_after_write_blocks_ack:
  assumes "sys_durability st = Durability_request"
    and "sys_primary_after_writes st w = None"
  shows "\<not> system_ack_ok st w"
  using assms by (simp add: system_ack_ok_def)

lemma system_ack_requires_primary_applied:
  assumes "system_ack_ok st w"
  shows "\<exists>rop. sys_replications st w = Some rop \<and> rop_primary_applied rop
           \<and> rop_finished rop \<and> \<not> rop_failed rop"
  using system_ack_ok_operation[OF assms]
  by (auto simp: replication_may_ack_def rop_finished_def)

subsection \<open>A3 — acks follow the sampled replication group (M93)\<close>

text \<open>
  An acked write's operation sampled the in-sync copies other than the primary
  (\<open>system_step_new_replication_group\<close>). Every one of them that the master
  still lists in-sync has processed the write: the others were failed or
  marked stale by the master and retired (\<open>acked_write_replicated_or_removed\<close>),
  and the master never lists a retired copy in-sync again
  (\<open>retired_copy_never_started\<close>). As in Java, the primary's own tracker may
  still list such a copy until it applies the master's routing
  (\<open>a3_replication_witnesses\<close>).
\<close>

theorem acked_write_on_in_sync_copies:
  assumes "system_reachable st" and "w \<in> sys_acked_writes st"
  shows "\<exists>rop. sys_replications st w = Some rop \<and> replication_may_ack rop
           \<and> (\<forall>aid \<in> rt_in_sync (srv_tracker (sys_routing st)).
                aid \<in> rop_targets rop \<union> rop_unavailable rop \<longrightarrow>
                copy_has_processed st aid w)"
  using acked_write_replicated_or_removed[OF assms] retired_copy_never_started[OF assms(1)]
  by blast

subsection \<open>A4 — primary allocation (M97)\<close>

text \<open>
  A first primary that fails while it is initializing, after the node recovered
  it from its store, leaves the in-sync set empty. The master then allocates a
  second copy from an empty store at a higher term, and the node takes over
  from that copy at the new term.
\<close>

lemma a4_reallocation_witness:
  fixes t :: primary_term and p p2 :: allocation_id
  assumes pp: "p \<noteq> p2"
  shows "\<exists>st. system_reachable st \<and> p \<in> srv_failed (sys_routing st)
           \<and> srv_primary (sys_routing st) = Some p2 \<and> sys_primary_aid st = Some p2
           \<and> srv_primary_term (sys_routing st) = Suc (Suc t)
           \<and> pts_operation (sys_terms st) = Suc (Suc t)
           \<and> rt_in_sync (srv_tracker (sys_routing st)) = {}"
proof -
  define s0 where "s0 = system_initial 0 no_ops_performed t undefined"
  have r0: "system_reachable s0"
    unfolding s0_def
    by (rule document_write_system.reachable_initial) (auto simp: system_is_initial_def)
  define s1 where "s1 =
    s0\<lparr>sys_routing := initialize_primary p (sys_routing s0),
        sys_used_allocations := insert p (sys_used_allocations s0)\<rparr>"
  have "system_step s0 s1"
    unfolding s1_def
    by (rule sys_master_initialize_primary)
       (simp_all add: s0_def system_initial_def shard_routing_initial_def
                      replication_tracker_initial_def)
  with r0 have r1: "system_reachable s1"
    by (rule document_write_system.reachable_step)
  have routing1: "srv_assigned (sys_routing s1) = {p}" "srv_serving (sys_routing s1) = {}"
    "srv_primary (sys_routing s1) = Some p" "srv_failed (sys_routing s1) = {}"
    "rt_in_sync (srv_tracker (sys_routing s1)) = {}"
    "srv_primary_term (sys_routing s1) = Suc t"
    "srv_relocation_target (sys_routing s1) = None"
    by (simp_all add: s1_def s0_def system_initial_def shard_routing_initial_def
                      replication_tracker_initial_def)
  have s1_simps: "sys_primary_aid s1 = None" "sys_used_allocations s1 = {p}"
    "sys_retired_allocations s1 = {}" "sys_crashed_copies s1 = {}"
    by (simp_all add: s1_def s0_def system_initial_def)
  define s2 where "s2 = system_recover_from_store p s1"
  have "system_step s1 s2"
    unfolding s2_def
    by (rule sys_recover_from_store)
       (simp_all add: routing1 s1_simps system_initializing_copies_def)
  with r1 have r2: "system_reachable s2"
    by (rule document_write_system.reachable_step)
  have s2_simps: "sys_routing s2 = sys_routing s1" "sys_primary_aid s2 = Some p"
    "sys_used_allocations s2 = {p}" "sys_retired_allocations s2 = {}"
    "sys_crashed_copies s2 = {}"
    by (simp_all add: s2_def system_recover_from_store_def s1_simps)
  text \<open>
    The master fails \<open>p\<close> before it is started: the in-sync set stays empty, and
    the term stays, since \<open>p\<close> was not active.
  \<close>
  define cv where "cv = cluster_state_value (srv_cluster (sys_routing s2))"
  define s3 where "s3 =
    s2\<lparr>sys_routing :=
          fail_and_promote p None (\<lambda>x. Some x) (Cluster_state_success cv) (sys_routing s2)\<rparr>"
  have "system_step s2 s3"
    unfolding s3_def by (rule sys_fail_shard_copy)
  with r2 have r3: "system_reachable s3"
    by (rule document_write_system.reachable_step)
  have routing3: "srv_assigned (sys_routing s3) = {p}" "srv_serving (sys_routing s3) = {}"
    "srv_primary (sys_routing s3) = None" "srv_failed (sys_routing s3) = {p}"
    "rt_in_sync (srv_tracker (sys_routing s3)) = {}"
    "srv_primary_term (sys_routing s3) = Suc t"
    by (simp_all add: s3_def cv_def fail_and_promote_def active_primary_fails_def
                      fail_shard_copy_def s2_simps routing1
                      cluster_state_rmw_allowed_def in_sync_after_removal_def
                      copies_failed_with_def)
  have s3_simps: "sys_primary_aid s3 = Some p" "sys_used_allocations s3 = {p}"
    "sys_retired_allocations s3 = {}"
    by (simp_all add: s3_def s2_simps)
  text \<open>The master allocates \<open>p2\<close> from an empty store at the next term.\<close>
  define s4 where "s4 =
    s3\<lparr>sys_routing := initialize_primary p2 (sys_routing s3),
        sys_used_allocations := insert p2 (sys_used_allocations s3)\<rparr>"
  have "system_step s3 s4"
    unfolding s4_def
    by (rule sys_master_initialize_primary) (simp_all add: routing3 s3_simps pp[symmetric])
  with r3 have r4: "system_reachable s4"
    by (rule document_write_system.reachable_step)
  have routing4: "srv_primary (sys_routing s4) = Some p2"
    "srv_failed (sys_routing s4) = {p}"
    "rt_in_sync (srv_tracker (sys_routing s4)) = {}"
    "srv_primary_term (sys_routing s4) = Suc (Suc t)"
    "p2 \<in> system_initializing_copies s4"
    using pp by (auto simp: s4_def routing3 system_initializing_copies_def)
  have s4_simps: "sys_primary_aid s4 = Some p" "sys_crashed_copies s4 = {}"
    by (simp_all add: s4_def s3_def s2_simps)
  text \<open>The node recovers \<open>p2\<close> from its empty store, at the new term.\<close>
  define s5 where "s5 = system_recover_from_store p2 s4"
  have "system_step s4 s5"
    unfolding s5_def
    by (rule sys_recover_from_store) (simp_all add: routing4 s4_simps pp)
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  have "p \<in> srv_failed (sys_routing s5)" "srv_primary (sys_routing s5) = Some p2"
    "sys_primary_aid s5 = Some p2" "srv_primary_term (sys_routing s5) = Suc (Suc t)"
    "pts_operation (sys_terms s5) = Suc (Suc t)"
    "rt_in_sync (srv_tracker (sys_routing s5)) = {}"
    by (simp_all add: s5_def system_recover_from_store_def routing4 primary_terms_initial_def)
  with r5 show ?thesis by blast
qed

text \<open>
  A started primary that fails as the only copy keeps its id in the master's
  in-sync set, and the term rises at the failure (M99). No later state has an
  empty in-sync set, so no empty-store allocation can happen again.
\<close>

lemma a4_last_copy_failure_witness:
  fixes t :: primary_term and p :: allocation_id
  shows "\<exists>st. system_reachable st \<and> srv_primary (sys_routing st) = None
           \<and> srv_serving (sys_routing st) = {} \<and> p \<in> srv_failed (sys_routing st)
           \<and> rt_in_sync (srv_tracker (sys_routing st)) = {p}
           \<and> srv_primary_term (sys_routing st) = Suc (Suc t)
           \<and> (\<forall>st'. system_step\<^sup>*\<^sup>* st st' \<longrightarrow> rt_in_sync (srv_tracker (sys_routing st')) \<noteq> {})"
proof -
  obtain s where r: "system_reachable s" and oc: "one_copy_state p (Suc t) s"
    using index_created_witness by blast
  note s_facts = oc[unfolded one_copy_state_def]
  define cv where "cv = cluster_state_value (srv_cluster (sys_routing s))"
  define s' where "s' =
    s\<lparr>sys_routing :=
         fail_and_promote p None (\<lambda>x. Some x) (Cluster_state_success cv) (sys_routing s)\<rparr>"
  have "system_step s s'"
    unfolding s'_def by (rule sys_fail_shard_copy)
  with r have r': "system_reachable s'"
    by (rule document_write_system.reachable_step)
  have routing': "srv_primary (sys_routing s') = None" "srv_serving (sys_routing s') = {}"
    "p \<in> srv_failed (sys_routing s')" "rt_in_sync (srv_tracker (sys_routing s')) = {p}"
    "srv_primary_term (sys_routing s') = Suc (Suc t)"
    by (simp_all add: s'_def cv_def fail_and_promote_def active_primary_fails_def
                      copy_failure_applies_def promoted_copy_def promotion_candidates_def
                      fail_shard_copy_def s_facts cluster_state_rmw_allowed_def
                      in_sync_after_removal_def copies_failed_with_def)
  have "\<forall>st'. system_step\<^sup>*\<^sup>* s' st' \<longrightarrow> rt_in_sync (srv_tracker (sys_routing st')) \<noteq> {}"
    using system_steps_master_in_sync_nonempty routing'(4) by auto
  with r' routing' show ?thesis by blast
qed

subsection \<open>A4 — peer recovery run (M96)\<close>

text \<open>
  Non-vacuity of the M96 peer recovery (FIDELITY_GAPS A4), and the shared
  start of the two-copy witnesses below. For distinct allocation ids \<open>p\<close> and
  \<open>r\<close> and a positive term \<open>t\<close>, the index is created with \<open>p\<close> as its started
  and activated primary at term \<open>t\<close> (as above), the
  master initializes the replica \<open>r\<close>, \<open>p\<close> applies that routing, and \<open>r\<close>
  recovers from \<open>p\<close>. Once tracked, \<open>r\<close> is a replication target before it is
  in-sync; the mark puts it in the in-sync set of \<open>p\<close>'s tracker while the
  master still lists it as initializing; the recovery finalizes and completes,
  and the master starts \<open>r\<close>.
\<close>

definition two_copy_state ::
  "allocation_id \<Rightarrow> allocation_id \<Rightarrow> primary_term \<Rightarrow> system_state \<Rightarrow> bool"
  where
  "two_copy_state p r t st \<longleftrightarrow>
     rt_in_sync (sys_tracker st) = {p, r} \<and> rt_tracked (sys_tracker st) = {p, r}
     \<and> rt_primary_mode (sys_tracker st) \<and> \<not> rt_handoff_in_progress (sys_tracker st)
     \<and> \<not> rt_relocated (sys_tracker st) \<and> rt_pending_in_sync (sys_tracker st) = {}
     \<and> rt_local_checkpoints (sys_tracker st) p = Some no_ops_performed
     \<and> rt_local_checkpoints (sys_tracker st) r = Some no_ops_performed
     \<and> rt_global_checkpoint (sys_tracker st) = no_ops_performed
     \<and> srv_assigned (sys_routing st) = {p, r} \<and> srv_serving (sys_routing st) = {p, r}
     \<and> srv_primary (sys_routing st) = Some p \<and> srv_failed (sys_routing st) = {}
     \<and> rt_in_sync (srv_tracker (sys_routing st)) = {p, r}
     \<and> srv_primary_term (sys_routing st) = t
     \<and> srv_relocation_target (sys_routing st) = None
     \<and> sys_held_doc_ids st = {} \<and> sys_permits st = operation_permits_initial
     \<and> sys_terms st = primary_terms_initial t \<and> sys_primary st = primary_engine_initial
     \<and> sys_replications st = Map.empty \<and> sys_replicas st = (\<lambda>aid. replica_engine_initial)
     \<and> sys_primary_after_writes st = Map.empty \<and> sys_durability st = Durability_async
     \<and> sys_accepted_writes st = {} \<and> sys_acked_writes st = {}
     \<and> sys_crashed_copies st = {}
     \<and> sys_retired_allocations st = {} \<and> sys_primary_aid st = Some p
     \<and> sys_promotion st = None \<and> sys_relocation st = None
     \<and> (\<exists>rr. sys_recoveries st r = Some rr \<and> prc_phase rr = Recovery_done
            \<and> prc_source rr = p)
     \<and> (\<forall>a. a \<noteq> r \<longrightarrow> sys_recoveries st a = None)
     \<and> r \<in> sys_peer_allocations st \<and> sys_used_allocations st = {p, r}
     \<and> r \<in> sys_line_copies st"

lemma a4_recovery_witness:
  fixes t :: primary_term and p r :: allocation_id
  assumes pr: "p \<noteq> r" and t: "0 < t"
  shows "\<exists>st rr. system_reachable st \<and> r \<in> sys_peer_allocations st
           \<and> sys_recoveries st r = Some rr \<and> prc_phase rr = Recovery_tracked
           \<and> r \<in> system_replication_targets st \<and> r \<notin> rt_in_sync (sys_tracker st)"
    and "\<exists>st rr. system_reachable st \<and> r \<in> sys_peer_allocations st
           \<and> sys_recoveries st r = Some rr \<and> prc_phase rr = Recovery_marking
           \<and> r \<in> rt_in_sync (sys_tracker st) \<and> r \<in> system_initializing_copies st
           \<and> r \<notin> rt_in_sync (srv_tracker (sys_routing st))"
    and "\<exists>st. system_reachable st \<and> two_copy_state p r t st"
proof -
  have rp: "r \<noteq> p" using pr by simp
  obtain t0 where t0: "t = Suc t0" using t by (cases t) simp_all
  obtain s2 where r2: "system_reachable s2" and oc2: "one_copy_state p t s2"
    using index_created_witness[of p t0] unfolding t0 by blast
  note s2_facts = oc2[unfolded one_copy_state_def]
  define T1 where "T1 = sys_tracker s2"
  have T1_fields: "rt_in_sync T1 = {p}" "rt_tracked T1 = {p}"
    "rt_local_checkpoints T1 = [p \<mapsto> no_ops_performed]" "rt_pending_in_sync T1 = {}"
    "rt_primary_mode T1" "\<not> rt_handoff_in_progress T1" "\<not> rt_relocated T1"
    "rt_applied_cluster_state_version T1 = 0"
    and T1_gcp: "rt_global_checkpoint T1 = no_ops_performed"
    by (simp_all add: T1_def s2_facts)
  have s1_simps:
    "srv_assigned (sys_routing s2) = {p}" "srv_serving (sys_routing s2) = {p}"
    "srv_primary (sys_routing s2) = Some p" "srv_failed (sys_routing s2) = {}"
    "rt_in_sync (srv_tracker (sys_routing s2)) = {p}"
    "srv_primary_term (sys_routing s2) = t" "srv_relocation_target (sys_routing s2) = None"
    by (simp_all add: s2_facts)
  have s2_simps: "sys_tracker s2 = T1"
    "sys_used_allocations s2 = {p}" "sys_peer_allocations s2 = {}"
    "sys_recoveries s2 = Map.empty" "sys_retired_allocations s2 = {}"
    "sys_primary_aid s2 = Some p" "sys_permits s2 = operation_permits_initial"
    "sys_primary s2 = primary_engine_initial"
    "sys_replicas s2 = (\<lambda>aid. replica_engine_initial)"
    "sys_held_doc_ids s2 = {}" "sys_terms s2 = primary_terms_initial t"
    "sys_replications s2 = Map.empty" "sys_primary_after_writes s2 = Map.empty"
    "sys_durability s2 = Durability_async" "sys_accepted_writes s2 = {}"
    "sys_acked_writes s2 = {}" "sys_promotion s2 = None" "sys_relocation s2 = None"
    "sys_crashed_copies s2 = {}"
    by (simp_all add: T1_def s2_facts)
  text \<open>The master initializes the replica \<open>r\<close>.\<close>
  define s3 where "s3 =
    s2\<lparr>sys_routing := initialize_replica r (sys_routing s2),
        sys_used_allocations := insert r (sys_used_allocations s2),
        sys_peer_allocations := insert r (sys_peer_allocations s2)\<rparr>"
  have "system_step s2 s3"
    unfolding s3_def
    by (rule sys_master_initialize_replica[where p = p])
       (simp_all add: s2_simps s1_simps rp)
  with r2 have r3: "system_reachable s3"
    by (rule document_write_system.reachable_step)
  have routing3: "srv_assigned (sys_routing s3) = {p, r}" "srv_serving (sys_routing s3) = {p}"
    "srv_primary (sys_routing s3) = Some p" "srv_failed (sys_routing s3) = {}"
    "rt_in_sync (srv_tracker (sys_routing s3)) = {p}"
    "srv_primary_term (sys_routing s3) = t" "srv_relocation_target (sys_routing s3) = None"
    by (simp_all add: s3_def s2_simps s1_simps insert_commute)
  have s3_simps: "sys_tracker s3 = T1" "sys_peer_allocations s3 = {r}"
    "sys_recoveries s3 = Map.empty" "sys_retired_allocations s3 = {}"
    "sys_primary_aid s3 = Some p" "sys_permits s3 = operation_permits_initial"
    "sys_primary s3 = primary_engine_initial"
    "sys_replicas s3 = (\<lambda>aid. replica_engine_initial)"
    "sys_held_doc_ids s3 = {}" "sys_terms s3 = primary_terms_initial t"
    "sys_replications s3 = Map.empty" "sys_primary_after_writes s3 = Map.empty"
    "sys_durability s3 = Durability_async" "sys_accepted_writes s3 = {}"
    "sys_acked_writes s3 = {}" "sys_promotion s3 = None" "sys_relocation s3 = None"
    "sys_crashed_copies s3 = {}"
    by (simp_all add: s3_def s2_simps)
  have init3: "system_initializing_copies s3 = {r}"
    using pr by (auto simp: system_initializing_copies_def routing3)
  text \<open>\<open>p\<close> applies that routing and learns about \<open>r\<close>.\<close>
  have "\<exists>T. update_from_master 1 {p} {r} T1 = Some T"
    by (simp add: update_from_master_def T1_fields master_in_sync_ids_locally_known_def
                  remove_unknown_allocations_def known_allocation_ids_def Let_def)
  then obtain T2 where T2: "update_from_master 1 {p} {r} T1 = Some T2" by blast
  have T2_fields: "rt_in_sync T2 = {p}" "rt_tracked T2 = {p}"
    "rt_local_checkpoints T2 p = Some no_ops_performed"
    "rt_local_checkpoints T2 r = Some unassigned_seq_no"
    "rt_global_checkpoint T2 = no_ops_performed" "rt_pending_in_sync T2 = {}"
    "rt_primary_mode T2" "\<not> rt_handoff_in_progress T2" "\<not> rt_relocated T2"
    using T2 pr rp T1_gcp
    by (auto simp: update_from_master_def T1_fields master_in_sync_ids_locally_known_def
                   remove_unknown_allocations_def known_allocation_ids_def
                   add_initializing_ids_primary_def Let_def)
  define s4 where "s4 = s3\<lparr>sys_tracker := T2\<rparr>"
  have "system_step s3 s4"
    unfolding s4_def
  proof (rule sys_tracker_update_from_master[where version = 1])
    show "update_from_master 1 (rt_in_sync (srv_tracker (sys_routing s3)))
            (system_initializing_copies s3) (sys_tracker s3) = Some T2"
      using T2 by (simp add: routing3 init3 s3_simps)
  qed
  with r3 have r4: "system_reachable s4"
    by (rule document_write_system.reachable_step)
  have s4_simps: "sys_tracker s4 = T2" "sys_routing s4 = sys_routing s3"
    "sys_peer_allocations s4 = {r}"
    "sys_recoveries s4 = Map.empty" "sys_retired_allocations s4 = {}"
    "sys_primary_aid s4 = Some p" "sys_permits s4 = operation_permits_initial"
    "sys_primary s4 = primary_engine_initial"
    "sys_replicas s4 = (\<lambda>aid. replica_engine_initial)"
    "sys_held_doc_ids s4 = {}" "sys_terms s4 = primary_terms_initial t"
    "sys_replications s4 = Map.empty" "sys_primary_after_writes s4 = Map.empty"
    "sys_durability s4 = Durability_async" "sys_accepted_writes s4 = {}"
    "sys_acked_writes s4 = {}" "sys_promotion s4 = None" "sys_relocation s4 = None"
    "sys_crashed_copies s4 = {}"
    by (simp_all add: s4_def s3_simps)
  text \<open>\<open>r\<close> starts recovering from \<open>p\<close>.\<close>
  define rr0 where
    "rr0 = peer_recovery_initial p (srv_relocation_target (sys_routing s4) = Some r)"
  have rr0_fields: "prc_phase rr0 = Recovery_started" "\<not> prc_failed rr0"
    "prc_source rr0 = p" "\<not> prc_primary_relocation rr0"
    by (simp_all add: rr0_def s4_simps routing3)
  define s5 where "s5 = s4\<lparr>sys_recoveries := (sys_recoveries s4)(r \<mapsto> rr0)\<rparr>"
  have "system_step s4 s5"
    unfolding s5_def rr0_def
    by (rule sys_recovery_start)
       (simp_all add: s4_simps routing3 T2_fields rp permit_available_def
                      operation_permits_initial_def primary_terms_initial_def)
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  have s5_simps: "sys_tracker s5 = T2" "sys_routing s5 = sys_routing s3"
    "sys_peer_allocations s5 = {r}"
    "sys_recoveries s5 r = Some rr0" "sys_retired_allocations s5 = {}"
    "sys_primary_aid s5 = Some p" "sys_permits s5 = operation_permits_initial"
    "sys_primary s5 = primary_engine_initial"
    "sys_replicas s5 = (\<lambda>aid. replica_engine_initial)"
    "sys_held_doc_ids s5 = {}" "sys_terms s5 = primary_terms_initial t"
    "sys_replications s5 = Map.empty" "sys_primary_after_writes s5 = Map.empty"
    "sys_durability s5 = Durability_async" "sys_accepted_writes s5 = {}"
    "sys_acked_writes s5 = {}" "sys_promotion s5 = None" "sys_relocation s5 = None"
    "sys_crashed_copies s5 = {}"
    by (simp_all add: s5_def s4_simps)
  text \<open>\<open>p\<close> starts tracking \<open>r\<close>, whose engine starts from \<open>p\<close>'s.\<close>
  define T3 where "T3 = T2\<lparr>rt_tracked := insert r (rt_tracked T2)\<rparr>"
  have it: "initiate_tracking r (sys_tracker s5) = Some T3"
    by (simp add: initiate_tracking_def T3_def s5_simps T2_fields)
  have seed: "replica_engine_of_primary primary_engine_initial no_ops_performed
                (res_translog replica_engine_initial) =
                replica_engine_initial"
    by (simp add: replica_engine_of_primary_def replica_engine_initial_def
                  primary_engine_initial_def no_ops_performed_def)
  define rr1 where "rr1 = rr0\<lparr>prc_phase := Recovery_tracked\<rparr>"
  define s6 where "s6 =
    s5\<lparr>sys_tracker := T3,
        sys_replicas := (sys_replicas s5)(r :=
          replica_engine_of_primary (sys_primary s5) (rt_global_checkpoint (sys_tracker s5))
            (res_translog (sys_replicas s5 r))),
        sys_stores := (sys_stores s5)(r :=
          (primary_commit (sys_primary s5))\<lparr>
            db_translog := translog_durable (res_translog (sys_replicas s5 r))\<rparr>),
        sys_recoveries := (sys_recoveries s5)(r \<mapsto> rr0\<lparr>prc_phase := Recovery_tracked\<rparr>),
        sys_own_stores := sys_own_stores s5 - {r},
        sys_line_copies := insert r (sys_line_copies s5)\<rparr>"
  have "system_step s5 s6"
    unfolding s6_def
    by (rule sys_recovery_initiate_tracking[OF _ _ _ _ _ _ _ it])
       (simp_all add: s5_simps rr0_fields permit_available_def operation_permits_initial_def)
  with r5 have r6: "system_reachable s6"
    by (rule document_write_system.reachable_step)
  have s6_simps: "sys_tracker s6 = T3" "sys_routing s6 = sys_routing s3"
    "sys_peer_allocations s6 = {r}"
    "sys_recoveries s6 r = Some rr1" "sys_retired_allocations s6 = {}"
    "sys_primary_aid s6 = Some p" "sys_permits s6 = operation_permits_initial"
    "sys_primary s6 = primary_engine_initial"
    "sys_replicas s6 = (\<lambda>aid. replica_engine_initial)"
    "sys_held_doc_ids s6 = {}" "sys_terms s6 = primary_terms_initial t"
    "sys_replications s6 = Map.empty" "sys_primary_after_writes s6 = Map.empty"
    "sys_durability s6 = Durability_async" "sys_accepted_writes s6 = {}"
    "sys_acked_writes s6 = {}" "sys_promotion s6 = None" "sys_relocation s6 = None"
    "sys_crashed_copies s6 = {}"
    by (simp_all add: s6_def s5_simps T2_fields seed rr1_def fun_upd_idem)
  have T3_fields: "rt_in_sync T3 = {p}" "rt_tracked T3 = {p, r}"
    "rt_local_checkpoints T3 p = Some no_ops_performed"
    "rt_local_checkpoints T3 r = Some unassigned_seq_no"
    "rt_global_checkpoint T3 = no_ops_performed" "rt_pending_in_sync T3 = {}"
    "rt_primary_mode T3" "\<not> rt_handoff_in_progress T3" "\<not> rt_relocated T3"
    by (simp_all add: T3_def T2_fields insert_commute)
  show "\<exists>st rr. system_reachable st \<and> r \<in> sys_peer_allocations st
          \<and> sys_recoveries st r = Some rr \<and> prc_phase rr = Recovery_tracked
          \<and> r \<in> system_replication_targets st \<and> r \<notin> rt_in_sync (sys_tracker st)"
  proof (intro exI conjI)
    show "system_reachable s6" by (rule r6)
    show "r \<in> sys_peer_allocations s6" by (simp add: s6_simps)
    show "sys_recoveries s6 r = Some rr1" by (simp add: s6_simps)
    show "prc_phase rr1 = Recovery_tracked" by (simp add: rr1_def)
    show "r \<in> system_replication_targets s6"
      using rp by (simp add: system_replication_targets_def s6_simps T3_fields routing3)
    show "r \<notin> rt_in_sync (sys_tracker s6)" using rp by (simp add: s6_simps T3_fields)
  qed
  text \<open>\<open>r\<close> asks to be marked in-sync; its checkpoint is not behind, so no wait.\<close>
  have "\<exists>T. begin_mark_allocation_in_sync r no_ops_performed T3 = Some (T, False)"
    using rp
    by (simp add: begin_mark_allocation_in_sync_def may_mutate_primary_checkpoints_def
                  T3_fields update_local_checkpoint_def Let_def unassigned_seq_no_def
                  no_ops_performed_def)
  then obtain T4 where T4: "begin_mark_allocation_in_sync r no_ops_performed T3 = Some (T4, False)"
    by blast
  define X4 where "X4 = add_in_sync r (update_local_checkpoint r no_ops_performed T3)"
  have T4_eq: "T4 = advance_global_checkpoint X4"
    using T4 unfolding begin_mark_allocation_in_sync_def Let_def X4_def[symmetric]
    by (auto split: if_splits)
  have X4_fields: "rt_in_sync X4 = {p, r}" "rt_tracked X4 = {p, r}"
    "rt_local_checkpoints X4 p = Some no_ops_performed"
    "rt_local_checkpoints X4 r = Some no_ops_performed"
    "rt_global_checkpoint X4 = no_ops_performed" "rt_pending_in_sync X4 = {}"
    "rt_primary_mode X4" "\<not> rt_handoff_in_progress X4" "\<not> rt_relocated X4"
    using pr
    by (simp_all add: X4_def T3_fields update_local_checkpoint_def add_in_sync_def
                      clear_pending_in_sync_def insert_commute)
  have "rt_global_checkpoint (advance_global_checkpoint X4) = rt_global_checkpoint X4"
    by (rule advance_gcp_stays) (auto simp: X4_fields)
  then have T4_gcp: "rt_global_checkpoint T4 = no_ops_performed"
    by (simp add: T4_eq X4_fields)
  have T4_fields: "rt_in_sync T4 = {p, r}" "rt_tracked T4 = {p, r}"
    "rt_local_checkpoints T4 p = Some no_ops_performed"
    "rt_local_checkpoints T4 r = Some no_ops_performed"
    "rt_pending_in_sync T4 = {}"
    "rt_primary_mode T4" "\<not> rt_handoff_in_progress T4" "\<not> rt_relocated T4"
    by (simp_all add: T4_eq advance_global_checkpoint_def X4_fields)
  define rr2 where "rr2 = rr1\<lparr>prc_phase := Recovery_marking\<rparr>"
  define s7 where "s7 =
    s6\<lparr>sys_tracker := T4,
        sys_recoveries := (sys_recoveries s6)(r \<mapsto> rr1\<lparr>prc_phase := Recovery_marking\<rparr>)\<rparr>"
  have "system_step s6 s7"
    unfolding s7_def
    by (rule sys_recovery_mark_in_sync[where waiting = False])
       (simp_all add: s6_simps rr1_def rr0_fields permit_available_def
                      operation_permits_initial_def replica_engine_initial_def lcp_initial_def
                      T4)
  with r6 have r7: "system_reachable s7"
    by (rule document_write_system.reachable_step)
  have s7_simps: "sys_tracker s7 = T4" "sys_routing s7 = sys_routing s3"
    "sys_peer_allocations s7 = {r}"
    "sys_recoveries s7 r = Some rr2" "sys_retired_allocations s7 = {}"
    "sys_primary_aid s7 = Some p" "sys_permits s7 = operation_permits_initial"
    "sys_primary s7 = primary_engine_initial"
    "sys_replicas s7 = (\<lambda>aid. replica_engine_initial)"
    "sys_held_doc_ids s7 = {}" "sys_terms s7 = primary_terms_initial t"
    "sys_replications s7 = Map.empty" "sys_primary_after_writes s7 = Map.empty"
    "sys_durability s7 = Durability_async" "sys_accepted_writes s7 = {}"
    "sys_acked_writes s7 = {}" "sys_promotion s7 = None" "sys_relocation s7 = None"
    "sys_crashed_copies s7 = {}"
    by (simp_all add: s7_def s6_simps rr2_def)
  show "\<exists>st rr. system_reachable st \<and> r \<in> sys_peer_allocations st
          \<and> sys_recoveries st r = Some rr \<and> prc_phase rr = Recovery_marking
          \<and> r \<in> rt_in_sync (sys_tracker st) \<and> r \<in> system_initializing_copies st
          \<and> r \<notin> rt_in_sync (srv_tracker (sys_routing st))"
  proof (intro exI conjI)
    show "system_reachable s7" by (rule r7)
    show "r \<in> sys_peer_allocations s7" by (simp add: s7_simps)
    show "sys_recoveries s7 r = Some rr2" by (simp add: s7_simps)
    show "prc_phase rr2 = Recovery_marking" by (simp add: rr2_def)
    show "r \<in> rt_in_sync (sys_tracker s7)" by (simp add: s7_simps T4_fields)
    show "r \<in> system_initializing_copies s7"
      using init3 by (simp add: system_initializing_copies_def s7_simps)
    show "r \<notin> rt_in_sync (srv_tracker (sys_routing s7))"
      using rp by (simp add: s7_simps routing3)
  qed
  text \<open>The recovery finalizes and completes, and the master starts \<open>r\<close>.\<close>
  define rr3 where "rr3 = rr2\<lparr>prc_phase := Recovery_finalized\<rparr>"
  define s8 where "s8 =
    s7\<lparr>sys_recoveries := (sys_recoveries s7)(r \<mapsto> rr2\<lparr>prc_phase := Recovery_finalized\<rparr>)\<rparr>"
  have "system_step s7 s8"
    unfolding s8_def
    by (rule sys_recovery_finalize)
       (simp_all add: s7_simps rr2_def rr1_def rr0_fields T4_fields)
  with r7 have r8: "system_reachable s8"
    by (rule document_write_system.reachable_step)
  have s8_simps: "sys_tracker s8 = T4" "sys_routing s8 = sys_routing s3"
    "sys_peer_allocations s8 = {r}"
    "sys_recoveries s8 r = Some rr3" "sys_retired_allocations s8 = {}"
    "sys_primary_aid s8 = Some p" "sys_permits s8 = operation_permits_initial"
    "sys_primary s8 = primary_engine_initial"
    "sys_replicas s8 = (\<lambda>aid. replica_engine_initial)"
    "sys_held_doc_ids s8 = {}" "sys_terms s8 = primary_terms_initial t"
    "sys_replications s8 = Map.empty" "sys_primary_after_writes s8 = Map.empty"
    "sys_durability s8 = Durability_async" "sys_accepted_writes s8 = {}"
    "sys_acked_writes s8 = {}" "sys_promotion s8 = None" "sys_relocation s8 = None"
    "sys_crashed_copies s8 = {}"
    by (simp_all add: s8_def s7_simps rr3_def)
  define rr4 where "rr4 = rr3\<lparr>prc_phase := Recovery_done\<rparr>"
  define s9 where "s9 =
    s8\<lparr>sys_recoveries := (sys_recoveries s8)(r \<mapsto> rr3\<lparr>prc_phase := Recovery_done\<rparr>)\<rparr>"
  have "system_step s8 s9"
    unfolding s9_def
    by (rule sys_recovery_done)
       (simp_all add: s8_simps rr3_def rr2_def rr1_def rr0_fields)
  with r8 have r9: "system_reachable s9"
    by (rule document_write_system.reachable_step)
  have s9_simps: "sys_tracker s9 = T4" "sys_routing s9 = sys_routing s3"
    "sys_peer_allocations s9 = {r}"
    "sys_recoveries s9 r = Some rr4" "sys_retired_allocations s9 = {}"
    "sys_primary_aid s9 = Some p" "sys_permits s9 = operation_permits_initial"
    "sys_primary s9 = primary_engine_initial"
    "sys_replicas s9 = (\<lambda>aid. replica_engine_initial)"
    "sys_held_doc_ids s9 = {}" "sys_terms s9 = primary_terms_initial t"
    "sys_replications s9 = Map.empty" "sys_primary_after_writes s9 = Map.empty"
    "sys_durability s9 = Durability_async" "sys_accepted_writes s9 = {}"
    "sys_acked_writes s9 = {}" "sys_promotion s9 = None" "sys_relocation s9 = None"
    "sys_crashed_copies s9 = {}"
    by (simp_all add: s9_def s8_simps rr4_def)
  have rr4_fields: "prc_phase rr4 = Recovery_done" "prc_source rr4 = p"
    by (simp_all add: rr4_def rr3_def rr2_def rr1_def rr0_fields)
  define s10 where "s10 = s9\<lparr>sys_routing := start_replica r (sys_routing s9)\<rparr>"
  have "system_step s9 s10"
    unfolding s10_def
    by (rule sys_master_start_replica[where rr = rr4])
       (simp_all add: system_initializing_copies_def s9_simps routing3 rp pr rr4_fields)
  with r9 have r10: "system_reachable s10"
    by (rule document_write_system.reachable_step)
  have s10_extra: "\<forall>a. a \<noteq> r \<longrightarrow> sys_recoveries s10 a = None"
    "sys_used_allocations s10 = {p, r}" "r \<in> sys_line_copies s10"
    by (simp_all add: s10_def s9_def s8_def s7_def s6_def s5_def s4_def s3_def s4_simps
                      s2_simps insert_commute)
  show "\<exists>st. system_reachable st \<and> two_copy_state p r t st"
  proof (intro exI conjI)
    show "system_reachable s10" by (rule r10)
    show "two_copy_state p r t s10"
      using s10_extra
      by (simp add: two_copy_state_def s10_def s9_simps routing3 rr4_fields T4_fields T4_gcp
                    insert_commute)
  qed
qed

text \<open>
  Non-vacuity of \<open>acked_write_replicated_or_removed\<close> and
  \<open>no_ack_right_after_mark_primary\<close>. For any two distinct allocation ids
  \<open>p\<close> and \<open>r\<close>, the run above makes \<open>p\<close> the primary with \<open>r\<close> recovered and
  in-sync. After one index write the primary-completion step creates an
  operation whose only target is \<open>r\<close>, and the write cannot be acked yet. It is
  acked after \<open>r\<close> applies it, or after \<open>r\<close> answers with a failure and the
  master fails it, which removes \<open>r\<close> from the master's in-sync set and
  retires it. As in Java, the primary's tracker still lists \<open>r\<close> in-sync after
  that ack (part 3). The primary drops \<open>r\<close> when it applies the master's
  routing (part 5; \<^verbatim>\<open>ReplicationTracker.updateFromMaster\<close>,
  \<^verbatim>\<open>ReplicationTracker.java:1172-1180\<close>).
\<close>

lemma a3_replication_witnesses:
  fixes d :: document_id and c :: document_content
    and orig :: operation_origin and p r :: allocation_id
  assumes pr: "p \<noteq> r"
  shows "\<exists>st w rop. system_reachable st \<and> sys_replications st w = Some rop
           \<and> rop_targets rop = {r} \<and> r \<in> rt_in_sync (sys_tracker st)
           \<and> \<not> copy_has_processed st r w \<and> \<not> system_ack_ok st w"
    and "\<exists>st w rop. system_reachable st \<and> w \<in> sys_acked_writes st
           \<and> sys_replications st w = Some rop \<and> rop_targets rop = {r}
           \<and> rop_copies rop r = Some Copy_replicated
           \<and> copy_has_processed st r w \<and> r \<in> rt_in_sync (sys_tracker st)"
    and "\<exists>st w rop. system_reachable st \<and> w \<in> sys_acked_writes st
           \<and> sys_replications st w = Some rop \<and> rop_targets rop = {r}
           \<and> rop_copies rop r = Some Copy_removed
           \<and> \<not> copy_has_processed st r w
           \<and> r \<notin> rt_in_sync (srv_tracker (sys_routing st))
           \<and> r \<in> rt_in_sync (sys_tracker st)
           \<and> r \<in> sys_retired_allocations st"
    and "\<exists>st st' w rop. system_reachable st \<and> system_step st st'
           \<and> sys_replications st w = None \<and> sys_replications st' w = Some rop
           \<and> srv_serving (sys_routing st) = {p, r} \<and> sys_primary_aid st = Some p
           \<and> rt_primary_mode (sys_tracker st) \<and> rop_targets rop = {r}"
    and "\<exists>st st'. system_reachable st \<and> system_step st st'
           \<and> r \<in> sys_retired_allocations st \<and> r \<in> rt_in_sync (sys_tracker st)
           \<and> st' = st\<lparr>sys_tracker := sys_tracker st'\<rparr>
           \<and> (\<exists>v. update_from_master v (rt_in_sync (srv_tracker (sys_routing st)))
                    (system_initializing_copies st) (sys_tracker st) = Some (sys_tracker st'))
           \<and> r \<notin> rt_in_sync (sys_tracker st') \<and> r \<notin> rt_tracked (sys_tracker st')"
proof -
  define t :: primary_term where "t = 1"
  have t: "0 < t" by (simp add: t_def)
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c, pwr_refresh_policy = Refresh_none\<rparr>"
  define w where
    "w = write_receipt_of req t 0 (primary_assigned_version req primary_engine_initial)"
  have pol: "wr_refresh_policy w = Refresh_none"
    by (simp add: w_def write_receipt_of_def req_def)
  obtain s4 where r4: "system_reachable s4" and tc4: "two_copy_state p r t s4"
    using a4_recovery_witness(3)[OF pr t] by blast
  note s4_facts = tc4[unfolded two_copy_state_def]
  define s5 where "s5 = s4\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s4)\<rparr>"
  have "system_step s4 s5"
    unfolding s5_def
    by (rule sys_acquire_doc_lock) (simp add: s4_facts holds_doc_id_lock_def)
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  define s6 where "s6 =
    s5\<lparr>sys_permits := (sys_permits s5)\<lparr>op_active := op_active (sys_permits s5) + 1\<rparr>\<rparr>"
  have "system_step s5 s6"
    unfolding s6_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s5_def s4_facts operation_permits_initial_def try_acquire_permit_def)
  with r5 have r6: "system_reachable s6"
    by (rule document_write_system.reachable_step)
  have s6_simps:
    "sys_held_doc_ids s6 = {d}" "op_active (sys_permits s6) = 1"
    "sys_terms s6 = primary_terms_initial t" "sys_primary s6 = primary_engine_initial"
    "sys_replications s6 = Map.empty" "sys_tracker s6 = sys_tracker s4"
    "sys_replicas s6 = (\<lambda>aid. replica_engine_initial)"
    "sys_routing s6 = sys_routing s4"
    "sys_primary_after_writes s6 = Map.empty" "sys_durability s6 = Durability_async"
    "sys_accepted_writes s6 = {}" "sys_acked_writes s6 = {}"
    "sys_retired_allocations s6 = {}" "sys_primary_aid s6 = Some p"
    "sys_crashed_copies s6 = {}"
    by (simp_all add: s6_def s5_def s4_facts operation_permits_initial_def)
  define s7 where "s7 = system_apply_primary_write req t s6"
  have "system_step s6 s7"
    unfolding s7_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s6) (pwr_id req)"
      by (simp add: s6_simps req_def holds_doc_id_lock_def)
    show "op_active (sys_permits s6) > 0"
      by (simp add: s6_simps)
    show "rt_primary_mode (sys_tracker s6)"
      by (simp add: s6_simps s4_facts)
    show "t = pts_operation (sys_terms s6)"
      by (simp add: s6_simps primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s6)"
      by (simp add: s6_simps primary_append_only_fresh_def req_def primary_auto_id_step_def
                    plan_auto_id_index_mode_def can_optimize_add_document_def
                    has_auto_generated_id_def)
  qed
  with r6 have r7: "system_reachable s7"
    by (rule document_write_system.reachable_step)
  have occ: "primary_write_ok (sys_primary s6) req"
    by (simp add: s6_simps req_def primary_write_ok_def primary_occ_ok_def
                  primary_if_seq_ok_def primary_version_ok_def
                  is_version_conflict_for_writes_def)
  have acc7: "sys_accepted_writes s7 = {w}"
    using system_apply_primary_write_accept(2)[OF occ, of t]
    by (simp add: s7_def w_def s6_simps primary_engine_initial_def lcp_initial_def
                  no_ops_performed_def)
  have s7_simps:
    "sys_replications s7 = Map.empty" "sys_tracker s7 = sys_tracker s4"
    "sys_replicas s7 = (\<lambda>aid. replica_engine_initial)"
    "sys_routing s7 = sys_routing s4"
    "op_active (sys_permits s7) = 1"
    "sys_primary_after_writes s7 = Map.empty" "sys_durability s7 = Durability_async"
    "sys_acked_writes s7 = {}" "sys_retired_allocations s7 = {}"
    "sys_primary_aid s7 = Some p" "sys_crashed_copies s7 = {}"
    by (simp_all add: s7_def s6_simps system_apply_primary_write_def Let_def
               split: prod.splits)
  have targets7: "system_replication_targets s7 = {r}"
    using pr by (auto simp: system_replication_targets_def s7_simps s4_facts)
  have unavailable7: "system_unavailable_in_sync s7 = {}"
    by (auto simp: system_unavailable_in_sync_def s7_simps s4_facts)
  define op8 where
    "op8 = mark_primary_applied {r} {} (sampled_replication_operation (pes_msu (sys_primary s7)))"
  define s8 where "s8 =
    s7\<lparr>sys_replications :=
          (sys_replications s7)(w \<mapsto>
            mark_primary_applied (system_replication_targets s7)
              (system_unavailable_in_sync s7)
              (sampled_replication_operation (pes_msu (sys_primary s7))))\<rparr>"
  have "system_step s7 s8"
    unfolding s8_def
    by (rule sys_mark_primary_applied) (simp_all add: acc7 s7_simps)
  with r7 have r8: "system_reachable s8"
    by (rule document_write_system.reachable_step)
  have op8_s8: "sys_replications s8 w = Some op8"
    by (simp add: s8_def op8_def targets7 unavailable7)
  have op8_fields: "rop_targets op8 = {r}" "rop_unavailable op8 = {}"
    "rop_copies op8 r = Some Copy_replica_pending"
    "\<And>a. a \<noteq> r \<Longrightarrow> rop_copies op8 a = None"
    "rop_primary_applied op8" "\<not> rop_failed op8"
    by (simp_all add: op8_def mark_primary_applied_fields replication_operation_initial_def)
  have s8_simps:
    "sys_tracker s8 = sys_tracker s4" "sys_replicas s8 = (\<lambda>aid. replica_engine_initial)"
    "op_active (sys_permits s8) = 1"
    "sys_primary_after_writes s8 = Map.empty" "sys_durability s8 = Durability_async"
    "sys_acked_writes s8 = {}" "sys_retired_allocations s8 = {}"
    "sys_crashed_copies s8 = {}"
    by (simp_all add: s8_def s7_simps)
  have seq_w: "wr_seq_no w = 0"
    by (simp add: w_def write_receipt_of_def)
  have r_initial_unprocessed: "\<not> lcp_has_processed (res_lcp replica_engine_initial) 0"
    by (simp add: replica_engine_initial_def lcp_initial_def lcp_has_processed_def
                  no_ops_performed_def)
  have no_ack8: "\<not> system_ack_ok s8 w"
  proof
    assume "system_ack_ok s8 w"
    then have "replication_may_ack op8"
      using op8_s8 by (simp add: system_ack_ok_def)
    then show False
      using op8_fields(3) by (auto simp: replication_may_ack_iff copy_action_pending_def)
  qed
  show "\<exists>st w rop. system_reachable st \<and> sys_replications st w = Some rop
          \<and> rop_targets rop = {r} \<and> r \<in> rt_in_sync (sys_tracker st)
          \<and> \<not> copy_has_processed st r w \<and> \<not> system_ack_ok st w"
  proof (intro exI conjI)
    show "system_reachable s8" by (rule r8)
    show "sys_replications s8 w = Some op8" by (rule op8_s8)
    show "rop_targets op8 = {r}" by (rule op8_fields(1))
    show "r \<in> rt_in_sync (sys_tracker s8)" by (simp add: s8_simps s4_facts)
    show "\<not> copy_has_processed s8 r w"
      using r_initial_unprocessed by (simp add: copy_has_processed_def s8_simps seq_w)
    show "\<not> system_ack_ok s8 w" by (rule no_ack8)
  qed
  show "\<exists>st st' w rop. system_reachable st \<and> system_step st st'
          \<and> sys_replications st w = None \<and> sys_replications st' w = Some rop
          \<and> srv_serving (sys_routing st) = {p, r} \<and> sys_primary_aid st = Some p
          \<and> rt_primary_mode (sys_tracker st) \<and> rop_targets rop = {r}"
  proof (intro exI conjI)
    show "system_reachable s7" by (rule r7)
    show "system_step s7 s8"
      unfolding s8_def
      by (rule sys_mark_primary_applied) (simp_all add: acc7 s7_simps)
    show "sys_replications s7 w = None" by (simp add: s7_simps)
    show "sys_replications s8 w = Some op8" by (rule op8_s8)
    show "srv_serving (sys_routing s7) = {p, r}" by (simp add: s7_simps s4_facts)
    show "sys_primary_aid s7 = Some p" by (simp add: s7_simps)
    show "rt_primary_mode (sys_tracker s7)" by (simp add: s7_simps s4_facts)
    show "rop_targets op8 = {r}" by (rule op8_fields(1))
  qed
  have none8: "sys_replica_after_writes s8 r w = None"
  proof -
    have "sys_replica_after_writes s7 r w = None"
      using system_reachable_replica_after_write_live[OF r7, of r w]
      by (cases "sys_replica_after_writes s7 r w") (auto simp: s7_simps)
    then show ?thesis by (simp add: s8_def)
  qed
  text \<open>
    Success: \<open>r\<close> applies the write and runs its own after-write action; under
    ASYNC with no refresh asked the action is finished at once, so \<open>r\<close> answers
    and the write is acked.
  \<close>
  define e9 where "e9 = snd (replica_apply_step (replica_op_of_receipt w)
                              (replica_advance_msu (rop_msu op8) replica_engine_initial))"
  define awa9 where
    "awa9 = replica_write_after_write w False Durability_async replica_engine_initial"
  define s8w where "s8w =
    s8\<lparr>
      sys_replicas := (sys_replicas s8)(r :=
        snd (replica_apply_step (replica_op_of_receipt w)
               (replica_advance_msu (rop_msu op8) (sys_replicas s8 r)))),
      sys_replica_after_writes := (sys_replica_after_writes s8)(r :=
        (sys_replica_after_writes s8 r)(w \<mapsto>
          replica_write_after_write w False (sys_durability s8) (sys_replicas s8 r)))
    \<rparr>"
  have "system_step s8 s8w"
    unfolding s8w_def
    by (rule sys_replica_write[where rop = op8])
       (simp_all add: s8_simps op8_s8 op8_fields none8 pol)
  with r8 have r8w: "system_reachable s8w"
    by (rule document_write_system.reachable_step)
  have s8w_simps:
    "op_active (sys_permits s8w) = 1" "sys_replications s8w = sys_replications s8"
    "sys_replica_after_writes s8w r w = Some awa9" "sys_replicas s8w r = e9"
    "sys_tracker s8w = sys_tracker s4"
    "sys_primary_after_writes s8w = Map.empty" "sys_durability s8w = Durability_async"
    "sys_acked_writes s8w = {}" "sys_retired_allocations s8w = {}"
    "sys_crashed_copies s8w = {}"
    by (simp_all add: s8w_def s8_simps awa9_def e9_def)
  have awa9_respond: "after_write_may_respond awa9"
    by (simp add: awa9_def replica_write_after_write_def after_write_initial_def
                  after_write_finish_core_def after_write_may_respond_def
                  after_write_pending_count_def needs_request_sync_def)
  define op9 where "op9 = op8\<lparr>rop_copies := (rop_copies op8)(r \<mapsto> Copy_replicated)\<rparr>"
  have rec9: "record_replica_response r Replica_success op8 = Some op9"
    by (simp add: record_replica_response_Some op9_def op8_fields)
  define s9 where "s9 = s8w\<lparr>sys_replications := (sys_replications s8w)(w \<mapsto> op9)\<rparr>"
  have "system_step s8w s9"
    unfolding s9_def
    by (rule sys_replica_respond_success[where rop = op8 and aid = r and awa = awa9])
       (simp_all add: s8w_simps op8_s8 rec9 awa9_respond)
  with r8w have r9: "system_reachable s9"
    by (rule document_write_system.reachable_step)
  have op9_copies: "rop_copies op9 a = (if a = r then Some Copy_replicated else None)" for a
    using op8_fields(4)[of a] by (simp add: op9_def)
  have ack9: "system_ack_ok s9 w"
    using op8_fields(5,6) op9_copies
    by (simp add: system_ack_ok_def s9_def s8w_simps replication_may_ack_iff op9_def
                  copy_action_pending_def pol)
  define s10 where "s10 = s9\<lparr>sys_acked_writes := insert w (sys_acked_writes s9),
                                sys_ack_history := insert w (sys_ack_history s9)\<rparr>"
  have "system_step s9 s10"
    unfolding s10_def by (rule sys_ack_write[OF ack9])
  with r9 have r10: "system_reachable s10"
    by (rule document_write_system.reachable_step)
  show "\<exists>st w rop. system_reachable st \<and> w \<in> sys_acked_writes st
          \<and> sys_replications st w = Some rop \<and> rop_targets rop = {r}
          \<and> rop_copies rop r = Some Copy_replicated
          \<and> copy_has_processed st r w \<and> r \<in> rt_in_sync (sys_tracker st)"
  proof (intro exI conjI)
    show "system_reachable s10" by (rule r10)
    show "w \<in> sys_acked_writes s10" by (simp add: s10_def)
    show "sys_replications s10 w = Some op9" by (simp add: s10_def s9_def)
    show "rop_targets op9 = {r}" by (simp add: op9_def op8_fields)
    show "rop_copies op9 r = Some Copy_replicated" by (simp add: op9_def)
    show "copy_has_processed s10 r w"
      using replica_apply_step_processes_op[of "replica_op_of_receipt w"
                                               "replica_advance_msu (rop_msu op8) replica_engine_initial"]
      by (simp add: copy_has_processed_def s10_def s9_def s8w_simps e9_def
                    replica_op_of_receipt_def)
    show "r \<in> rt_in_sync (sys_tracker s10)"
      by (simp add: s10_def s9_def s8w_simps s4_facts)
  qed
  text \<open>
    Failure: \<open>r\<close> fails, the master fails it, the primary completes the
    request, and the write is acked.
  \<close>
  define op9' where
    "op9' = op8\<lparr>rop_copies := (rop_copies op8)(r \<mapsto> Copy_fail_shard_pending)\<rparr>"
  have rec9': "record_replica_response r Replica_failure op8 = Some op9'"
    by (simp add: record_replica_response_Some op9'_def op8_fields)
  define s9' where "s9' = s8\<lparr>sys_replications := (sys_replications s8)(w \<mapsto> op9')\<rparr>"
  have "system_step s8 s9'"
    unfolding s9'_def
    by (rule sys_replication_record_failure[where rop = op8 and aid = r])
       (simp_all add: op8_s8 rec9')
  with r8 have r9': "system_reachable s9'"
    by (rule document_write_system.reachable_step)
  have routing9': "sys_routing s9' = sys_routing s4"
    by (simp add: s9'_def s8_def s7_simps)
  define cv' where "cv' = cluster_state_value (srv_cluster (sys_routing s9'))"
  define s9m where "s9m =
    s9'\<lparr>sys_routing :=
          fail_and_promote r None (\<lambda>x. Some x) (Cluster_state_success cv') (sys_routing s9')\<rparr>"
  have "system_step s9' s9m"
    unfolding s9m_def by (rule sys_fail_shard_copy)
  with r9' have r9m: "system_reachable s9m"
    by (rule document_write_system.reachable_step)
  have routing9m: "r \<notin> rt_in_sync (srv_tracker (sys_routing s9m))"
    "r \<notin> system_initializing_copies s9m"
    using pr
    by (auto simp: s9m_def routing9' cv'_def fail_and_promote_def fail_shard_copy_def
                   active_primary_fails_def cluster_state_rmw_allowed_def
                   in_sync_after_removal_def remove_from_in_sync_def copies_failed_with_def
                   system_initializing_copies_def s4_facts)
  have routing9m_sets: "rt_in_sync (srv_tracker (sys_routing s9m)) = {p}"
    "system_initializing_copies s9m = {}"
    using pr
    by (auto simp: s9m_def routing9' cv'_def fail_and_promote_def fail_shard_copy_def
                   active_primary_fails_def cluster_state_rmw_allowed_def
                   in_sync_after_removal_def remove_from_in_sync_def copies_failed_with_def
                   system_initializing_copies_def s4_facts)
  define op10' where
    "op10' = op9'\<lparr>rop_copies := (rop_copies op9')(r \<mapsto> Copy_removed)\<rparr>"
  have fail10': "complete_fail_shard r op9' = Some op10'"
    by (simp add: complete_fail_shard_Some op10'_def op9'_def)
  define s10' where "s10' =
    s9m\<lparr>
      sys_replications := (sys_replications s9m)(w \<mapsto> op10'),
      sys_retired_allocations := insert r (sys_retired_allocations s9m)
    \<rparr>"
  have "system_step s9m s10'"
    unfolding s10'_def
  proof (rule sys_replication_complete_fail_shard[where rop = op9'])
    show "sys_replications s9m w = Some op9'" by (simp add: s9m_def s9'_def)
    show "complete_fail_shard r op9' = Some op10'" by (rule fail10')
    show "r \<notin> rt_in_sync (srv_tracker (sys_routing s9m))" by (rule routing9m(1))
    show "r \<notin> system_initializing_copies s9m" by (rule routing9m(2))
  qed
  with r9m have r10': "system_reachable s10'"
    by (rule document_write_system.reachable_step)
  have op10'_copies: "rop_copies op10' a = (if a = r then Some Copy_removed else None)" for a
    using op8_fields(4)[of a] by (simp add: op10'_def op9'_def)
  have ack10': "system_ack_ok s10' w"
    using op8_fields(5,6) op10'_copies
    by (simp add: system_ack_ok_def s10'_def s9m_def s9'_def s8_simps replication_may_ack_iff
                  op10'_def op9'_def copy_action_pending_def pol)
  define s11' where "s11' = s10'\<lparr>sys_acked_writes := insert w (sys_acked_writes s10'),
                                    sys_ack_history := insert w (sys_ack_history s10')\<rparr>"
  have "system_step s10' s11'"
    unfolding s11'_def by (rule sys_ack_write[OF ack10'])
  with r10' have r11': "system_reachable s11'"
    by (rule document_write_system.reachable_step)
  have tracker11': "sys_tracker s11' = sys_tracker s4"
    by (simp add: s11'_def s10'_def s9m_def s9'_def s8_simps)
  have routing11': "rt_in_sync (srv_tracker (sys_routing s11')) = {p}"
    "system_initializing_copies s11' = {}"
    using routing9m_sets
    by (simp_all add: s11'_def s10'_def system_initializing_copies_def)
  show "\<exists>st w rop. system_reachable st \<and> w \<in> sys_acked_writes st
          \<and> sys_replications st w = Some rop \<and> rop_targets rop = {r}
          \<and> rop_copies rop r = Some Copy_removed
          \<and> \<not> copy_has_processed st r w
          \<and> r \<notin> rt_in_sync (srv_tracker (sys_routing st))
          \<and> r \<in> rt_in_sync (sys_tracker st)
          \<and> r \<in> sys_retired_allocations st"
  proof (intro exI conjI)
    show "system_reachable s11'" by (rule r11')
    show "w \<in> sys_acked_writes s11'" by (simp add: s11'_def)
    show "sys_replications s11' w = Some op10'" by (simp add: s11'_def s10'_def)
    show "rop_targets op10' = {r}" by (simp add: op10'_def op9'_def op8_fields)
    show "rop_copies op10' r = Some Copy_removed" by (simp add: op10'_def)
    show "\<not> copy_has_processed s11' r w"
      using r_initial_unprocessed
      by (simp add: copy_has_processed_def s11'_def s10'_def s9m_def s9'_def s8_simps seq_w)
    show "r \<notin> rt_in_sync (srv_tracker (sys_routing s11'))"
      using pr by (simp add: routing11')
    show "r \<in> rt_in_sync (sys_tracker s11')"
      by (simp add: tracker11' s4_facts)
    show "r \<in> sys_retired_allocations s11'"
      by (simp add: s11'_def s10'_def)
  qed
  text \<open>\<open>p\<close> applies the master's routing, which drops \<open>r\<close> from its tracker.\<close>
  define v12 where "v12 = Suc (rt_applied_cluster_state_version (sys_tracker s4))"
  have "\<exists>T. update_from_master v12 {p} {} (sys_tracker s4) = Some T"
    by (simp add: update_from_master_def v12_def master_in_sync_ids_locally_known_def s4_facts
                  remove_unknown_allocations_def Let_def)
  then obtain T12 where T12: "update_from_master v12 {p} {} (sys_tracker s4) = Some T12"
    by blast
  have T12_fields: "r \<notin> rt_in_sync T12" "r \<notin> rt_tracked T12"
    using T12 s4_facts pr
    by (auto simp: update_from_master_def v12_def master_in_sync_ids_locally_known_def
                   remove_unknown_allocations_def known_allocation_ids_def
                   add_initializing_ids_primary_def advance_global_checkpoint_def Let_def
             split: if_splits)
  define s12' where "s12' = s11'\<lparr>sys_tracker := T12\<rparr>"
  have st12': "system_step s11' s12'"
    unfolding s12'_def
  proof (rule sys_tracker_update_from_master[where version = v12])
    show "update_from_master v12 (rt_in_sync (srv_tracker (sys_routing s11')))
            (system_initializing_copies s11') (sys_tracker s11') = Some T12"
      using T12 by (simp add: routing11' tracker11')
  qed
  show "\<exists>st st'. system_reachable st \<and> system_step st st'
          \<and> r \<in> sys_retired_allocations st \<and> r \<in> rt_in_sync (sys_tracker st)
          \<and> st' = st\<lparr>sys_tracker := sys_tracker st'\<rparr>
          \<and> (\<exists>v. update_from_master v (rt_in_sync (srv_tracker (sys_routing st)))
                   (system_initializing_copies st) (sys_tracker st) = Some (sys_tracker st'))
          \<and> r \<notin> rt_in_sync (sys_tracker st') \<and> r \<notin> rt_tracked (sys_tracker st')"
  proof (intro exI conjI)
    show "system_reachable s11'" by (rule r11')
    show "system_step s11' s12'" by (rule st12')
    show "r \<in> sys_retired_allocations s11'" by (simp add: s11'_def s10'_def)
    show "r \<in> rt_in_sync (sys_tracker s11')" by (simp add: tracker11' s4_facts)
    show "s12' = s11'\<lparr>sys_tracker := sys_tracker s12'\<rparr>" by (simp add: s12'_def)
    show "update_from_master v12 (rt_in_sync (srv_tracker (sys_routing s11')))
            (system_initializing_copies s11') (sys_tracker s11') = Some (sys_tracker s12')"
      using T12 by (simp add: s12'_def routing11' tracker11')
    show "r \<notin> rt_in_sync (sys_tracker s12')" by (simp add: s12'_def T12_fields)
    show "r \<notin> rt_tracked (sys_tracker s12')" by (simp add: s12'_def T12_fields)
  qed
qed

text \<open>
  Non-vacuity of the M94 failover (FIDELITY_GAPS A4, promotion half; one
  routing change since M99). For two distinct copies \<open>p\<close> and \<open>r\<close>, \<open>p\<close> is
  activated as primary and indexes document \<open>d\<close>; \<open>r\<close> applies the write and
  the write is acked. The master then fails \<open>p\<close> and promotes \<open>r\<close> in the same
  routing change, which raises the routing term to \<open>t + 1\<close>. \<open>r\<close> applies
  that   routing: its replica engine becomes the primary
  engine, and the blocked section bumps the operation term to \<open>t + 1\<close> and
  activates primary mode for \<open>r\<close>. The promoted engine serves the acked write
  by realtime get, keeps it as a kept write (M108), and accepts a write
  conditional on that write's seqno and term, at term \<open>t + 1\<close> and the next
  seqno. Part 4 is the state before the takeover, with the premises of
  \<open>takeover_keeps_acked_writes\<close> (M112); part 5 refreshes the new primary,
  after which a search shows the acked write.
\<close>

lemma a4_failover_witness:
  fixes t :: primary_term and d :: document_id and c c2 :: document_content
    and orig :: operation_origin and p r :: allocation_id
  assumes pr: "p \<noteq> r" and t: "0 < t"
  shows "\<exists>s_ack w st. system_reachable s_ack \<and> w \<in> sys_acked_writes s_ack
           \<and> wr_id w = d \<and> wr_content w = c \<and> wr_seq_no w = 0 \<and> wr_term w = t
           \<and> system_step\<^sup>*\<^sup>* s_ack st
           \<and> srv_primary (sys_routing st) = Some r \<and> sys_primary_aid st = Some r
           \<and> p \<in> srv_failed (sys_routing st)
           \<and> srv_primary_term (sys_routing st) = Suc t
           \<and> pts_operation (sys_terms st) = Suc t
           \<and> rt_primary_mode (sys_tracker st) \<and> r \<in> rt_in_sync (sys_tracker st)
           \<and> system_realtime_get st d = Realtime_from_internal c
           \<and> w \<in> sys_kept_writes st"
    and "\<exists>st req w2. system_reachable st
           \<and> srv_primary (sys_routing st) = Some r \<and> sys_primary_aid st = Some r
           \<and> pts_operation (sys_terms st) = Suc t
           \<and> pwr_id req = d \<and> pwr_content req = c2
           \<and> pwr_if_seq_no req = Some 0 \<and> pwr_if_primary_term req = Some t
           \<and> w2 \<in> sys_accepted_writes st
           \<and> w2 = write_receipt_of req (Suc t) 1 (wr_version w2)
           \<and> system_realtime_get st d = Realtime_from_internal c2"
    and "\<exists>s_ack w st. system_reachable s_ack \<and> w \<in> sys_acked_writes s_ack
           \<and> r \<in> sys_line_copies s_ack \<and> copy_has_processed s_ack r w
           \<and> system_step\<^sup>*\<^sup>* s_ack st \<and> system_reachable st
           \<and> w \<in> sys_kept_writes st \<and> r \<in> sys_line_copies st"
    and "\<exists>st w. system_reachable st \<and> w \<in> sys_acked_writes st
           \<and> r \<in> srv_serving (sys_routing st) \<and> sys_primary_aid st \<noteq> Some r
           \<and> r \<in> sys_line_copies st \<and> system_step st (system_hand_over_primary r st)"
    and "\<exists>s_ack w st. system_reachable s_ack \<and> w \<in> sys_acked_writes s_ack
           \<and> wr_id w = d \<and> wr_content w = c
           \<and> system_step\<^sup>*\<^sup>* s_ack st \<and> system_reachable st
           \<and> sys_primary_aid st = Some r \<and> p \<in> srv_failed (sys_routing st)
           \<and> w \<in> sys_kept_writes st \<and> searcher_refreshed (rls_searcher (sys_listeners st))
           \<and> system_search_get st d = Some c"
proof -
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c, pwr_refresh_policy = Refresh_none\<rparr>"
  define w where
    "w = write_receipt_of req t 0 (primary_assigned_version req primary_engine_initial)"
  have pol: "wr_refresh_policy w = Refresh_none"
    by (simp add: w_def write_receipt_of_def req_def)
  obtain s4 where r4: "system_reachable s4" and tc4: "two_copy_state p r t s4"
    using a4_recovery_witness(3)[OF pr t] by blast
  note s4_facts = tc4[unfolded two_copy_state_def]
  define s5 where "s5 = s4\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s4)\<rparr>"
  have "system_step s4 s5"
    unfolding s5_def
    by (rule sys_acquire_doc_lock) (simp add: s4_facts holds_doc_id_lock_def)
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  define s6 where "s6 =
    s5\<lparr>sys_permits := (sys_permits s5)\<lparr>op_active := op_active (sys_permits s5) + 1\<rparr>\<rparr>"
  have "system_step s5 s6"
    unfolding s6_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s5_def s4_facts operation_permits_initial_def try_acquire_permit_def)
  with r5 have r6: "system_reachable s6"
    by (rule document_write_system.reachable_step)
  have s6_simps:
    "sys_held_doc_ids s6 = {d}" "op_active (sys_permits s6) = 1"
    "sys_terms s6 = primary_terms_initial t" "sys_primary s6 = primary_engine_initial"
    "sys_replications s6 = Map.empty" "sys_tracker s6 = sys_tracker s4"
    "sys_replicas s6 = (\<lambda>aid. replica_engine_initial)"
    "sys_routing s6 = sys_routing s4"
    "sys_primary_after_writes s6 = Map.empty" "sys_durability s6 = Durability_async"
    "sys_accepted_writes s6 = {}" "sys_acked_writes s6 = {}"
    "sys_retired_allocations s6 = {}" "sys_primary_aid s6 = Some p"
    "sys_promotion s6 = None" "sys_crashed_copies s6 = {}"
    by (simp_all add: s6_def s5_def s4_facts operation_permits_initial_def)
  define s7 where "s7 = system_apply_primary_write req t s6"
  have "system_step s6 s7"
    unfolding s7_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s6) (pwr_id req)"
      by (simp add: s6_simps req_def holds_doc_id_lock_def)
    show "op_active (sys_permits s6) > 0"
      by (simp add: s6_simps)
    show "rt_primary_mode (sys_tracker s6)"
      by (simp add: s6_simps s4_facts)
    show "t = pts_operation (sys_terms s6)"
      by (simp add: s6_simps primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s6)"
      by (simp add: s6_simps primary_append_only_fresh_def req_def primary_auto_id_step_def
                    plan_auto_id_index_mode_def can_optimize_add_document_def
                    has_auto_generated_id_def)
  qed
  with r6 have r7: "system_reachable s7"
    by (rule document_write_system.reachable_step)
  have occ: "primary_write_ok (sys_primary s6) req"
    by (simp add: s6_simps req_def primary_write_ok_def primary_occ_ok_def
                  primary_if_seq_ok_def primary_version_ok_def
                  is_version_conflict_for_writes_def)
  have acc7: "sys_accepted_writes s7 = {w}"
    using system_apply_primary_write_accept(2)[OF occ, of t]
    by (simp add: s7_def w_def s6_simps primary_engine_initial_def lcp_initial_def
                  no_ops_performed_def)
  have s7_simps:
    "sys_replications s7 = Map.empty" "sys_tracker s7 = sys_tracker s4"
    "sys_replicas s7 = (\<lambda>aid. replica_engine_initial)"
    "sys_routing s7 = sys_routing s4"
    "op_active (sys_permits s7) = 1"
    "sys_primary_after_writes s7 = Map.empty" "sys_durability s7 = Durability_async"
    "sys_acked_writes s7 = {}" "sys_retired_allocations s7 = {}"
    "sys_primary_aid s7 = Some p" "sys_terms s7 = primary_terms_initial t"
    "sys_promotion s7 = None" "sys_crashed_copies s7 = {}"
    by (simp_all add: s7_def s6_simps system_apply_primary_write_def Let_def
               split: prod.splits)
  have targets7: "system_replication_targets s7 = {r}"
    using pr by (auto simp: system_replication_targets_def s7_simps s4_facts)
  have unavailable7: "system_unavailable_in_sync s7 = {}"
    by (auto simp: system_unavailable_in_sync_def s7_simps s4_facts)
  define op8 where
    "op8 = mark_primary_applied {r} {} (sampled_replication_operation (pes_msu (sys_primary s7)))"
  define s8 where "s8 =
    s7\<lparr>sys_replications :=
          (sys_replications s7)(w \<mapsto>
            mark_primary_applied (system_replication_targets s7)
              (system_unavailable_in_sync s7)
              (sampled_replication_operation (pes_msu (sys_primary s7))))\<rparr>"
  have "system_step s7 s8"
    unfolding s8_def
    by (rule sys_mark_primary_applied) (simp_all add: acc7 s7_simps)
  with r7 have r8: "system_reachable s8"
    by (rule document_write_system.reachable_step)
  have op8_s8: "sys_replications s8 w = Some op8"
    by (simp add: s8_def op8_def targets7 unavailable7)
  have op8_fields: "rop_targets op8 = {r}" "rop_unavailable op8 = {}"
    "rop_copies op8 r = Some Copy_replica_pending"
    "\<And>a. a \<noteq> r \<Longrightarrow> rop_copies op8 a = None"
    "rop_primary_applied op8" "\<not> rop_failed op8"
    by (simp_all add: op8_def mark_primary_applied_fields replication_operation_initial_def)
  have s8_simps:
    "sys_tracker s8 = sys_tracker s4" "sys_replicas s8 = (\<lambda>aid. replica_engine_initial)"
    "op_active (sys_permits s8) = 1"
    "sys_primary_after_writes s8 = Map.empty" "sys_durability s8 = Durability_async"
    "sys_acked_writes s8 = {}" "sys_retired_allocations s8 = {}"
    "sys_routing s8 = sys_routing s4" "sys_primary_aid s8 = Some p"
    "sys_terms s8 = primary_terms_initial t" "sys_promotion s8 = None"
    "sys_crashed_copies s8 = {}"
    by (simp_all add: s8_def s7_simps)
  have none8: "sys_replica_after_writes s8 r w = None"
  proof -
    have "sys_replica_after_writes s7 r w = None"
      using system_reachable_replica_after_write_live[OF r7, of r w]
      by (cases "sys_replica_after_writes s7 r w") (auto simp: s7_simps)
    then show ?thesis by (simp add: s8_def)
  qed
  define e9 where "e9 = snd (replica_apply_step (replica_op_of_receipt w)
                              (replica_advance_msu (rop_msu op8) replica_engine_initial))"
  define awa9 where
    "awa9 = replica_write_after_write w False Durability_async replica_engine_initial"
  define s8w where "s8w =
    s8\<lparr>
      sys_replicas := (sys_replicas s8)(r :=
        snd (replica_apply_step (replica_op_of_receipt w)
               (replica_advance_msu (rop_msu op8) (sys_replicas s8 r)))),
      sys_replica_after_writes := (sys_replica_after_writes s8)(r :=
        (sys_replica_after_writes s8 r)(w \<mapsto>
          replica_write_after_write w False (sys_durability s8) (sys_replicas s8 r)))
    \<rparr>"
  have "system_step s8 s8w"
    unfolding s8w_def
    by (rule sys_replica_write[where rop = op8])
       (simp_all add: s8_simps op8_s8 op8_fields none8 pol)
  with r8 have r8w: "system_reachable s8w"
    by (rule document_write_system.reachable_step)
  have s8w_simps:
    "op_active (sys_permits s8w) = 1" "sys_replications s8w = sys_replications s8"
    "sys_replica_after_writes s8w r w = Some awa9" "sys_replicas s8w r = e9"
    "sys_tracker s8w = sys_tracker s4"
    "sys_primary_after_writes s8w = Map.empty" "sys_durability s8w = Durability_async"
    "sys_acked_writes s8w = {}" "sys_retired_allocations s8w = {}"
    "sys_routing s8w = sys_routing s4" "sys_primary_aid s8w = Some p"
    "sys_terms s8w = primary_terms_initial t" "sys_promotion s8w = None"
    "sys_crashed_copies s8w = {}"
    by (simp_all add: s8w_def s8_simps awa9_def e9_def)
  have awa9_respond: "after_write_may_respond awa9"
    by (simp add: awa9_def replica_write_after_write_def after_write_initial_def
                  after_write_finish_core_def after_write_may_respond_def
                  after_write_pending_count_def needs_request_sync_def)
  define op9 where "op9 = op8\<lparr>rop_copies := (rop_copies op8)(r \<mapsto> Copy_replicated)\<rparr>"
  have rec9: "record_replica_response r Replica_success op8 = Some op9"
    by (simp add: record_replica_response_Some op9_def op8_fields)
  define s9 where "s9 = s8w\<lparr>sys_replications := (sys_replications s8w)(w \<mapsto> op9)\<rparr>"
  have "system_step s8w s9"
    unfolding s9_def
    by (rule sys_replica_respond_success[where rop = op8 and aid = r and awa = awa9])
       (simp_all add: s8w_simps op8_s8 rec9 awa9_respond)
  with r8w have r9: "system_reachable s9"
    by (rule document_write_system.reachable_step)
  have op9_copies: "rop_copies op9 a = (if a = r then Some Copy_replicated else None)" for a
    using op8_fields(4)[of a] by (simp add: op9_def)
  have ack9: "system_ack_ok s9 w"
    using op8_fields(5,6) op9_copies
    by (simp add: system_ack_ok_def s9_def s8w_simps replication_may_ack_iff op9_def
                  copy_action_pending_def pol)
  define s10 where "s10 = s9\<lparr>sys_acked_writes := insert w (sys_acked_writes s9),
                                sys_ack_history := insert w (sys_ack_history s9)\<rparr>"
  have "system_step s9 s10"
    unfolding s10_def by (rule sys_ack_write[OF ack9])
  with r9 have r10: "system_reachable s10"
    by (rule document_write_system.reachable_step)
  text \<open>The engine of \<open>r\<close> after it applied \<open>w\<close>.\<close>
  define rw_op where "rw_op = replica_op_of_receipt w"
  define eng where
    "eng = snd (replica_apply_step rw_op (replica_advance_msu (rop_msu op8) replica_engine_initial))"
  have rw_op_fields: "ro_id rw_op = d" "ro_kind rw_op = Replica_index" "ro_seq_no rw_op = 0"
    "ro_primary_term rw_op = t" "ro_content rw_op = c" "ro_doc_version rw_op = wr_version w"
    "\<not> origin_is_from_translog (ro_origin rw_op)"
    by (simp_all add: rw_op_def replica_op_of_receipt_def w_def write_receipt_of_def req_def
                      origin_is_from_translog_def)
  have plan: "plan_as_non_primary m lcp_initial lvm_initial lucene_initial rw_op = Replica_apply"
    for m
    by (simp add: plan_as_non_primary_def plan_indexing_as_non_primary_def rw_op_fields
                  has_been_processed_before_def lcp_has_processed_def lcp_initial_def
                  compare_op_to_lucene_doc_on_seq_no_def lvm_initial_def lvm_get_def
                  lvm_get_for_write_def version_lookup_empty_def lucene_initial_def
                  no_ops_performed_def
             split: replica_indexing_strategy.splits op_vs_lucene_doc_status.splits)
  have eng_eq: "eng = apply_replica_op rw_op
                        (replica_advance_msu (rop_msu op8) replica_engine_initial)"
    using plan by (simp add: eng_def replica_apply_step_def replica_engine_initial_def)
  have eng_vm: "lvm_get (res_version_map eng) d = Some (Index_version 0 t (wr_version w))"
    by (simp add: eng_eq apply_replica_op_def rw_op_fields mark_replica_seq_processed_def
                  Let_def replica_engine_initial_def lvm_get_def lvm_get_for_write_def
                  lvm_put_index_def)
  have eng_lucene: "lucene_docs (res_lucene eng) d = Some c"
    by (simp add: eng_eq apply_replica_op_def rw_op_fields mark_replica_seq_processed_def
                  Let_def replica_engine_initial_def lucene_index_doc_def lucene_index_def)
  have eng_gcp: "res_global_checkpoint eng = -1"
    by (simp add: eng_eq apply_replica_op_def mark_replica_seq_processed_def Let_def
                  replica_engine_initial_def)
  have eng_lcp_eq: "res_lcp eng = lcp_mark_processed 0 (lcp_initial\<lparr>lcp_max_seq_no := 0\<rparr>)"
    by (simp add: eng_eq apply_replica_op_def rw_op_fields mark_replica_seq_processed_def
                  replica_mark_persisted_from_translog_def
                  Let_def replica_engine_initial_def lcp_initial_def no_ops_performed_def)
  have eng_lcp: "lcp_processed_checkpoint (res_lcp eng) = 0" "lcp_max_seq_no (res_lcp eng) = 0"
    using lcp_mark_next_empty_pending[of "lcp_initial\<lparr>lcp_max_seq_no := 0\<rparr>" 0]
    by (simp_all add: eng_lcp_eq lcp_initial_def no_ops_performed_def)
  have fill_cp: "lcp_processed_checkpoint (fill_seq_no_gaps_lcp (res_lcp eng)) = 0"
    using eng_lcp
    by (simp add: fill_seq_no_gaps_lcp_def lcp_apply_gap_noops_def lcp_mark_persisted_def
                  Let_def)
  have s10_simps:
    "sys_routing s10 = sys_routing s4" "sys_primary_aid s10 = Some p"
    "sys_terms s10 = primary_terms_initial t" "sys_retired_allocations s10 = {}"
    "sys_promotion s10 = None" "sys_replicas s10 r = eng" "sys_crashed_copies s10 = {}"
    by (simp_all add: s10_def s9_def s8w_simps e9_def eng_def rw_op_def)
  text \<open>
    The master fails \<open>p\<close> and promotes \<open>r\<close> in one routing change, which raises
    the routing term.
  \<close>
  define cv where "cv = cluster_state_value (srv_cluster (sys_routing s10))"
  define s12 where "s12 =
    s10\<lparr>sys_routing :=
          fail_and_promote p (Some r) (\<lambda>x. Some x) (Cluster_state_success cv)
            (sys_routing s10)\<rparr>"
  have st12: "system_step s10 s12"
    unfolding s12_def by (rule sys_fail_shard_copy)
  from r10 st12 have r12: "system_reachable s12"
    by (rule document_write_system.reachable_step)
  have cand: "r \<in> promotion_candidates p (sys_routing s10)"
    using pr by (simp add: promotion_candidates_def s10_simps s4_facts)
  have active: "active_primary_fails p (\<lambda>x. Some x) (Cluster_state_success cv) (sys_routing s10)"
    by (simp add: active_primary_fails_def copy_failure_applies_def cv_def s10_simps s4_facts
                  cluster_state_rmw_allowed_def)
  have routing12: "srv_primary (sys_routing s12) = Some r"
    "srv_primary_term (sys_routing s12) = Suc t" "p \<in> srv_failed (sys_routing s12)"
    "r \<in> srv_serving (sys_routing s12)"
    using pr promoted_copy_named[OF cand] active
    by (simp_all add: s12_def cv_def fail_and_promote_def fail_shard_copy_def s10_simps
                      s4_facts cluster_state_rmw_allowed_def in_sync_after_removal_def
                      remove_from_in_sync_def copies_failed_with_def
                      relocation_after_removal_def)
  have s12_simps: "sys_primary_aid s12 = Some p" "sys_terms s12 = primary_terms_initial t"
    "sys_retired_allocations s12 = {}" "sys_replicas s12 r = eng"
    "sys_crashed_copies s12 = {}"
    by (simp_all add: s12_def s10_simps)
  text \<open>\<open>r\<close> applies the routing and takes over as primary.\<close>
  define s13 where "s13 = system_hand_over_primary r s12"
  have st13: "system_step s12 s13"
    unfolding s13_def
    by (rule sys_start_promotion) (simp_all add: routing12 s12_simps primary_terms_initial_def pr)
  from r12 st13 have r13: "system_reachable s13"
    by (rule document_write_system.reachable_step)
  have s13_simps:
    "sys_primary s13 = engine_of_replica eng" "sys_primary_aid s13 = Some r"
    "sys_tracker s13 = tracker_as_replica (res_global_checkpoint eng) (sys_tracker s12)"
    "sys_permits s13 = operation_permits_initial"
    "sys_promotion s13 = Some (primary_promotion_initial (Suc t))"
    "sys_terms s13 = primary_terms_initial t" "sys_retired_allocations s13 = {}"
    "sys_routing s13 = sys_routing s12" "sys_held_doc_ids s13 = {}"
    using routing12 by (simp_all add: s13_def system_hand_over_primary_def s12_simps)
  have "\<exists>T. activate_primary_mode r 0 (sys_tracker s13) = Some T"
    by (simp add: activate_primary_mode_def s13_simps eng_gcp no_ops_performed_def)
  then obtain tracker1 where act: "activate_primary_mode r 0 (sys_tracker s13) = Some tracker1"
    by blast
  have mode1: "rt_primary_mode tracker1"
    using act by (rule activate_primary_sets_mode)
  have in_sync1: "r \<in> rt_in_sync tracker1"
    using activate_primary_in_sync[OF act] by simp
  have mut1: "may_mutate_primary_checkpoints tracker1"
    using act
    by (auto simp: may_mutate_primary_checkpoints_def activate_primary_mode_def
                   add_in_sync_def clear_pending_in_sync_def update_local_checkpoint_def
                   advance_global_checkpoint_def s13_simps
             split: if_splits)
  have lc1: "rt_local_checkpoints tracker1 r = Some 0"
    using act
    by (auto simp: activate_primary_mode_def add_in_sync_def clear_pending_in_sync_def
                   update_local_checkpoint_def advance_global_checkpoint_def
             split: if_splits)
  have "tracker_gcp_ok (sys_tracker s13)"
    using system_reachable_guarantee[OF r13]
    by (simp add: system_guarantee_holds_def system_gcp_ok_def)
  then have ok1: "tracker_gcp_ok tracker1"
    using act by (rule activate_primary_preserves_tracker_gcp_ok)
  have "0 \<in> assigned_in_sync_checkpoints tracker1"
    using in_sync1 lc1 by (auto simp: assigned_in_sync_checkpoints_def unassigned_seq_no_def)
  with ok1 have gcp1: "\<not> 0 < rt_global_checkpoint tracker1"
    by (auto simp: tracker_gcp_ok_def)
  have "update_local_checkpoint_may_notify r 0 tracker1 \<noteq> None"
    using mut1 gcp1 lc1
    by (simp add: update_local_checkpoint_may_notify_def Let_def no_ops_performed_def)
  then obtain tracker' where
    nt: "update_local_checkpoint_may_notify r 0 tracker1 = Some tracker'"
    by blast
  have mode': "rt_primary_mode tracker'" and in_sync': "r \<in> rt_in_sync tracker'"
    using nt mode1 in_sync1
    by (auto simp: update_local_checkpoint_may_notify_def update_local_checkpoint_def
                   advance_global_checkpoint_def add_in_sync_def clear_pending_in_sync_def
                   Let_def
             split: if_splits)
  have bump: "bump_terms_under_block (Suc t) (primary_terms_initial t) operation_permits_initial =
                Some (primary_terms_initial (Suc t), operation_permits_initial)"
    by (simp add: bump_terms_under_block_def begin_primary_term_bump_def
                  primary_terms_initial_def begin_block_operations_def
                  acquire_block_when_drained_def apply_operation_primary_term_def
                  release_block_operations_def operation_permits_initial_def Let_def)
  have lcp13: "pes_lcp (sys_primary s13) = res_lcp eng"
    by (simp add: s13_simps engine_of_replica_def)
  define pps0 where "pps0 = primary_promotion_initial (Suc t)"
  define s14 where "s14 =
    s13\<lparr>
      sys_terms := primary_terms_initial (Suc t),
      sys_permits := operation_permits_initial,
      sys_tracker := tracker',
      sys_primary := (sys_primary s13)\<lparr>
        pes_lcp := fill_seq_no_gaps_lcp (pes_lcp (sys_primary s13))\<rparr>,
      sys_promotion :=
        Some (start_primary_replica_sync (rt_global_checkpoint tracker' + 1)
                (lcp_max_seq_no (pes_lcp (sys_primary s13))) pps0)
    \<rparr>"
  have st14: "system_step s13 s14"
    unfolding s14_def
  proof (rule sys_promotion_activate[of s13 pps0 r "primary_terms_initial (Suc t)"
                                        operation_permits_initial tracker1 tracker'])
    show "sys_promotion s13 = Some pps0"
      by (simp add: s13_simps pps0_def)
    show "pps_phase pps0 = Promotion_idle"
      by (simp add: pps0_def primary_promotion_initial_def)
    show "sys_primary_aid s13 = Some r"
      by (simp add: s13_simps)
    show "r \<notin> sys_retired_allocations s13"
      by (simp add: s13_simps)
    show "rt_in_sync (srv_tracker (sys_routing s13)) - {r} \<subseteq> rt_in_sync (sys_tracker s13)"
    proof -
      have "rt_in_sync (srv_tracker (sys_routing s12)) \<subseteq> {r}"
        using pr active
        by (auto simp: s12_def cv_def fail_and_promote_def fail_shard_copy_def s10_simps
                       s4_facts cluster_state_rmw_allowed_def in_sync_after_removal_def
                       remove_from_in_sync_def copies_failed_with_def)
      then show ?thesis by (auto simp: s13_simps)
    qed
    show "bump_terms_under_block (pps_primary_term pps0) (sys_terms s13) (sys_permits s13) =
            Some (primary_terms_initial (Suc t), operation_permits_initial)"
      using bump by (simp add: s13_simps pps0_def primary_promotion_initial_def)
    show "activate_primary_mode r (lcp_processed_checkpoint (pes_lcp (sys_primary s13)))
            (sys_tracker s13) = Some tracker1"
      using act by (simp add: lcp13 eng_lcp)
    show "update_local_checkpoint_may_notify r
            (lcp_processed_checkpoint (fill_seq_no_gaps_lcp (pes_lcp (sys_primary s13))))
            tracker1 = Some tracker'"
      using nt by (simp add: lcp13 fill_cp)
  qed
  from r13 st14 have r14: "system_reachable s14"
    by (rule document_write_system.reachable_step)
  from st12 have "system_step\<^sup>*\<^sup>* s10 s12" by (rule r_into_rtranclp)
  then have "system_step\<^sup>*\<^sup>* s10 s13" using st13 by (rule rtranclp.rtrancl_into_rtrancl)
  then have steps: "system_step\<^sup>*\<^sup>* s10 s14" using st14 by (rule rtranclp.rtrancl_into_rtrancl)
  have kept14: "w \<in> sys_kept_writes s14"
  proof -
    have wf: "wr_id w = d" "wr_seq_no w = 0" "wr_content w = c" "wr_kind w = Primary_index"
      by (simp_all add: w_def write_receipt_of_def req_def)
    have "w \<in> sys_acked_writes s10" by (simp add: s10_def)
    with system_reachable_history_sets_ok[OF r10] have "w \<in> sys_history s10"
      by (auto simp: system_history_sets_ok_def)
    then have h: "w \<in> sys_history s12" by (simp add: s12_def)
    have "engine_covers_write (sys_history s12) eng w"
      unfolding engine_covers_write_def
    proof (rule bexI[of _ w])
      show "w \<in> sys_history s12" by (rule h)
      show "wr_id w = wr_id w \<and> (w = w \<or> wr_seq_no w < wr_seq_no w)
            \<and> wr_seq_no w \<le> lcp_max_seq_no (res_lcp eng)
            \<and> primary_realtime_get (engine_of_replica eng) (wr_id w) = write_get_result w
            \<and> lucene_docs (res_lucene eng) (wr_id w) = write_search_result w"
        using eng_lcp(2)
        by (simp add: wf engine_of_replica_def primary_realtime_get_def eng_vm eng_lucene
                      internal_searcher_get_def is_delete_version_def write_get_result_def
                      write_search_result_def)
    qed
    then show ?thesis
      using h
      by (simp add: s14_def s13_def system_hand_over_primary_def takeover_kept_writes_def
                    s12_simps)
  qed
  show "\<exists>s_ack w st. system_reachable s_ack \<and> w \<in> sys_acked_writes s_ack
          \<and> wr_id w = d \<and> wr_content w = c \<and> wr_seq_no w = 0 \<and> wr_term w = t
          \<and> system_step\<^sup>*\<^sup>* s_ack st
          \<and> srv_primary (sys_routing st) = Some r \<and> sys_primary_aid st = Some r
          \<and> p \<in> srv_failed (sys_routing st)
          \<and> srv_primary_term (sys_routing st) = Suc t
          \<and> pts_operation (sys_terms st) = Suc t
          \<and> rt_primary_mode (sys_tracker st) \<and> r \<in> rt_in_sync (sys_tracker st)
          \<and> system_realtime_get st d = Realtime_from_internal c
          \<and> w \<in> sys_kept_writes st"
  proof (intro exI conjI)
    show "system_reachable s10" by (rule r10)
    show "w \<in> sys_acked_writes s10" by (simp add: s10_def)
    show "wr_id w = d" by (simp add: w_def write_receipt_of_def req_def)
    show "wr_content w = c" by (simp add: w_def write_receipt_of_def req_def)
    show "wr_seq_no w = 0" by (simp add: w_def write_receipt_of_def)
    show "wr_term w = t" by (simp add: w_def write_receipt_of_def)
    show "system_step\<^sup>*\<^sup>* s10 s14" by (rule steps)
    show "srv_primary (sys_routing s14) = Some r"
      by (simp add: s14_def s13_simps routing12)
    show "sys_primary_aid s14 = Some r"
      by (simp add: s14_def s13_simps)
    show "p \<in> srv_failed (sys_routing s14)"
      by (simp add: s14_def s13_simps routing12)
    show "srv_primary_term (sys_routing s14) = Suc t"
      by (simp add: s14_def s13_simps routing12)
    show "pts_operation (sys_terms s14) = Suc t"
      by (simp add: s14_def primary_terms_initial_def)
    show "rt_primary_mode (sys_tracker s14)"
      by (simp add: s14_def mode')
    show "r \<in> rt_in_sync (sys_tracker s14)"
      by (simp add: s14_def in_sync')
    show "system_realtime_get s14 d = Realtime_from_internal c"
      by (simp add: system_realtime_get_def s14_def s13_simps engine_of_replica_def
                    primary_realtime_get_def eng_vm eng_lucene internal_searcher_get_def
                    is_delete_version_def)
    show "w \<in> sys_kept_writes s14" by (rule kept14)
  qed
  text \<open>The promoted primary accepts a write conditional on \<open>w\<close>'s seqno and term.\<close>
  define s15 where "s15 = s14\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s14)\<rparr>"
  have "system_step s14 s15"
    unfolding s15_def
    by (rule sys_acquire_doc_lock) (simp add: s14_def s13_simps holds_doc_id_lock_def)
  with r14 have r15: "system_reachable s15"
    by (rule document_write_system.reachable_step)
  define s16 where "s16 =
    s15\<lparr>sys_permits := (sys_permits s15)\<lparr>op_active := op_active (sys_permits s15) + 1\<rparr>\<rparr>"
  have "system_step s15 s16"
    unfolding s16_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s15_def s14_def mode' operation_permits_initial_def try_acquire_permit_def)
  with r15 have r16: "system_reachable s16"
    by (rule document_write_system.reachable_step)
  have s16_simps:
    "sys_primary s16 = (engine_of_replica eng)\<lparr>pes_lcp := fill_seq_no_gaps_lcp (res_lcp eng)\<rparr>"
    "sys_terms s16 = primary_terms_initial (Suc t)" "sys_held_doc_ids s16 = {d}"
    "op_active (sys_permits s16) = 1" "sys_primary_aid s16 = Some r"
    "sys_routing s16 = sys_routing s12"
    by (simp_all add: s16_def s15_def s14_def s13_simps engine_of_replica_def
                      operation_permits_initial_def)
  define req2 where "req2 =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = Some 0,
     pwr_if_primary_term = Some t,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c2, pwr_refresh_policy = Refresh_none\<rparr>"
  have fresh2: "primary_append_only_fresh req2 (sys_primary s16)"
    by (simp add: primary_append_only_fresh_def req2_def primary_auto_id_step_def
                  plan_auto_id_index_mode_def can_optimize_add_document_def
                  has_auto_generated_id_def)
  define s17 where "s17 = system_apply_primary_write req2 (Suc t) s16"
  have "system_step s16 s17"
    unfolding s17_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s16) (pwr_id req2)"
      by (simp add: s16_simps req2_def holds_doc_id_lock_def)
    show "op_active (sys_permits s16) > 0"
      by (simp add: s16_simps)
    show "rt_primary_mode (sys_tracker s16)"
      by (simp add: s16_def s15_def s14_def mode')
    show "Suc t = pts_operation (sys_terms s16)"
      by (simp add: s16_simps primary_terms_initial_def)
    show "primary_append_only_fresh req2 (sys_primary s16)"
      by (rule fresh2)
  qed
  with r16 have r17: "system_reachable s17"
    by (rule document_write_system.reachable_step)
  have cur2: "primary_current_version (sys_primary s16) d =
                Some (Index_version 0 t (wr_version w))"
    by (simp add: s16_simps primary_current_version_def resolve_doc_version_def
                  engine_of_replica_def eng_vm)
  have ok2: "primary_write_ok (sys_primary s16) req2"
    using cur2
    by (simp add: primary_write_ok_def req2_def primary_occ_ok_def primary_if_seq_ok_def
                  primary_version_ok_def is_version_conflict_for_writes_def
                  current_not_found_or_deleted_def current_seq_no_def
                  current_primary_term_def is_delete_version_def)
  have max16: "lcp_max_seq_no (pes_lcp (sys_primary s16)) = 0"
    by (simp add: s16_simps engine_of_replica_def eng_lcp)
  define w2 where
    "w2 = write_receipt_of req2 (Suc t) 1 (primary_assigned_version req2 (sys_primary s16))"
  have acc17: "w2 \<in> sys_accepted_writes s17"
    using system_apply_primary_write_accept(2)[OF ok2, of "Suc t"] max16
    by (simp add: s17_def w2_def)
  have s17_simps: "sys_primary_aid s17 = Some r"
    "sys_terms s17 = primary_terms_initial (Suc t)" "sys_routing s17 = sys_routing s12"
    by (simp_all add: s17_def s16_simps system_apply_primary_write_def Let_def
               split: prod.splits)
  have get17: "system_realtime_get s17 d = Realtime_from_internal c2"
  proof -
    have "sys_primary s17 = snd (apply_primary_accept req2 (Suc t) (sys_primary s16))"
      unfolding s17_def by (rule system_apply_primary_write_accept(1)[OF ok2])
    then have "system_realtime_get s17 d =
                 primary_realtime_get (snd (apply_primary_accept req2 (Suc t) (sys_primary s16)))
                   (pwr_id req2)"
      by (simp add: system_realtime_get_def req2_def)
    also have "\<dots> = Realtime_from_internal c2"
      using apply_primary_accept_realtime_get_self[OF fresh2, of "Suc t"]
      by (simp add: req2_def)
    finally show ?thesis .
  qed
  show "\<exists>st req w2. system_reachable st
          \<and> srv_primary (sys_routing st) = Some r \<and> sys_primary_aid st = Some r
          \<and> pts_operation (sys_terms st) = Suc t
          \<and> pwr_id req = d \<and> pwr_content req = c2
          \<and> pwr_if_seq_no req = Some 0 \<and> pwr_if_primary_term req = Some t
          \<and> w2 \<in> sys_accepted_writes st
          \<and> w2 = write_receipt_of req (Suc t) 1 (wr_version w2)
          \<and> system_realtime_get st d = Realtime_from_internal c2"
  proof (intro exI conjI)
    show "system_reachable s17" by (rule r17)
    show "srv_primary (sys_routing s17) = Some r" by (simp add: s17_simps routing12)
    show "sys_primary_aid s17 = Some r" by (simp add: s17_simps)
    show "pts_operation (sys_terms s17) = Suc t"
      by (simp add: s17_simps primary_terms_initial_def)
    show "pwr_id req2 = d" by (simp add: req2_def)
    show "pwr_content req2 = c2" by (simp add: req2_def)
    show "pwr_if_seq_no req2 = Some 0" by (simp add: req2_def)
    show "pwr_if_primary_term req2 = Some t" by (simp add: req2_def)
    show "w2 \<in> sys_accepted_writes s17" by (rule acc17)
    show "w2 = write_receipt_of req2 (Suc t) 1 (wr_version w2)"
      by (simp add: w2_def write_receipt_of_def)
    show "system_realtime_get s17 d = Realtime_from_internal c2" by (rule get17)
  qed
  show "\<exists>s_ack w st. system_reachable s_ack \<and> w \<in> sys_acked_writes s_ack
          \<and> r \<in> sys_line_copies s_ack \<and> copy_has_processed s_ack r w
          \<and> system_step\<^sup>*\<^sup>* s_ack st \<and> system_reachable st
          \<and> w \<in> sys_kept_writes st \<and> r \<in> sys_line_copies st"
  proof (intro exI conjI)
    show "system_reachable s10" by (rule r10)
    show "w \<in> sys_acked_writes s10" by (simp add: s10_def)
    show "r \<in> sys_line_copies s10"
      by (simp add: s10_def s9_def s8w_def s8_def s7_def s6_def s5_def s4_facts)
    show "copy_has_processed s10 r w"
      by (simp add: copy_has_processed_def s10_simps lcp_has_processed_def eng_lcp w_def
                    write_receipt_of_def)
    show "system_step\<^sup>*\<^sup>* s10 s14" by (rule steps)
    show "system_reachable s14" by (rule r14)
    show "w \<in> sys_kept_writes s14" by (rule kept14)
    show "r \<in> sys_line_copies s14"
      using promoted_copy_in_new_line[OF r12, of r] by (simp add: s14_def s13_def)
  qed
  show "\<exists>st w. system_reachable st \<and> w \<in> sys_acked_writes st
          \<and> r \<in> srv_serving (sys_routing st) \<and> sys_primary_aid st \<noteq> Some r
          \<and> r \<in> sys_line_copies st \<and> system_step st (system_hand_over_primary r st)"
  proof (intro exI conjI)
    show "system_reachable s12" by (rule r12)
    show "w \<in> sys_acked_writes s12" by (simp add: s12_def s10_def)
    show "r \<in> srv_serving (sys_routing s12)" by (rule routing12(4))
    show "sys_primary_aid s12 \<noteq> Some r" using pr by (simp add: s12_simps)
    show "r \<in> sys_line_copies s12"
      by (simp add: s12_def s10_def s9_def s8w_def s8_def s7_def s6_def s5_def s4_facts)
    show "system_step s12 (system_hand_over_primary r s12)" using st13 by (simp add: s13_def)
  qed
  text \<open>The new primary refreshes; a search then shows the acked write.\<close>
  have wf14: "wr_id w = d" "wr_seq_no w = 0" "wr_content w = c" "wr_kind w = Primary_index"
    by (simp_all add: w_def write_receipt_of_def req_def)
  define s14r where "s14r =
    s14\<lparr>sys_listeners := public_shard_refresh (sys_listeners s14),
        sys_refreshed_writes :=
          (if rls_allowed (sys_listeners s14) then sys_accepted_writes s14
           else sys_refreshed_writes s14)\<rparr>"
  have st14r: "system_step s14 s14r"
    unfolding s14r_def by (rule sys_public_shard_refresh)
  from r14 st14r have r14r: "system_reachable s14r"
    by (rule document_write_system.reachable_step)
  have allowed14: "rls_allowed (sys_listeners s14)"
    by (simp add: s14_def s13_def system_hand_over_primary_def)
  have ref14r: "searcher_refreshed (rls_searcher (sys_listeners s14r))"
    using allowed14 by (simp add: s14r_def rls_searcher_public_shard_refresh)
  have acc14r: "sys_accepted_writes s14r = {}"
    by (simp add: s14r_def s14_def s13_def system_hand_over_primary_def)
  have w14r: "w \<in> sys_kept_writes s14r"
    using kept14 by (simp add: s14r_def)
  have seq14r: "wr_seq_no w' \<le> 0" if "w' \<in> sys_kept_writes s14r" for w'
  proof -
    from that have "engine_covers_write (sys_history s12) eng w'"
      by (simp add: s14r_def s14_def s13_def system_hand_over_primary_def
                    takeover_kept_writes_def s12_simps)
    then show ?thesis using eng_lcp(2) by (auto simp: engine_covers_write_def)
  qed
  have nsup: "\<not> receipt_superseded (sys_kept_writes s14r \<union> sys_accepted_writes s14r) w"
  proof
    assume "receipt_superseded (sys_kept_writes s14r \<union> sys_accepted_writes s14r) w"
    then obtain w' where w': "w' \<in> sys_kept_writes s14r" and lt: "wr_seq_no w < wr_seq_no w'"
      using acc14r by (auto simp: receipt_superseded_def)
    from seq14r[OF w'] lt wf14(2) show False by simp
  qed
  have "w \<in> {w \<in> sys_kept_writes s14r. searcher_refreshed (rls_searcher (sys_listeners s14r))}
            \<union> sys_refreshed_writes s14r"
    using w14r ref14r by simp
  with system_reachable_kept_search_ok[OF r14r]
  have "receipt_superseded (sys_kept_writes s14r \<union> sys_accepted_writes s14r) w
        \<or> engine_visible_in_scope (rls_searcher (sys_listeners s14r)) Searcher_external (wr_id w) =
            write_search_result w"
    unfolding system_kept_search_ok_def search_receipts_ok_def by blast
  with nsup have search14r: "system_search_get s14r d = Some c"
    by (simp add: system_search_get_def wf14 write_search_result_def)
  show "\<exists>s_ack w st. system_reachable s_ack \<and> w \<in> sys_acked_writes s_ack
          \<and> wr_id w = d \<and> wr_content w = c
          \<and> system_step\<^sup>*\<^sup>* s_ack st \<and> system_reachable st
          \<and> sys_primary_aid st = Some r \<and> p \<in> srv_failed (sys_routing st)
          \<and> w \<in> sys_kept_writes st \<and> searcher_refreshed (rls_searcher (sys_listeners st))
          \<and> system_search_get st d = Some c"
  proof (intro exI conjI)
    show "system_reachable s10" by (rule r10)
    show "w \<in> sys_acked_writes s10" by (simp add: s10_def)
    show "wr_id w = d" by (rule wf14(1))
    show "wr_content w = c" by (rule wf14(3))
    show "system_step\<^sup>*\<^sup>* s10 s14r" using steps st14r by (rule rtranclp.rtrancl_into_rtrancl)
    show "system_reachable s14r" by (rule r14r)
    show "sys_primary_aid s14r = Some r" by (simp add: s14r_def s14_def s13_simps)
    show "p \<in> srv_failed (sys_routing s14r)" by (simp add: s14r_def s14_def s13_simps routing12)
    show "w \<in> sys_kept_writes s14r" by (rule w14r)
    show "searcher_refreshed (rls_searcher (sys_listeners s14r))" by (rule ref14r)
    show "system_search_get s14r d = Some c" by (rule search14r)
  qed
qed

text \<open>
  Non-vacuity of the M109 MSU results (FIDELITY_GAPS A9, and the replica half
  of B3). For two distinct copies \<open>p\<close> and \<open>r\<close>, \<open>p\<close> indexes document \<open>d\<close>
  at seqno 0. The document was not live, so Java appends the write and the
  primary's MSU stays unassigned (\<^verbatim>\<open>InternalEngine.java:1388-1391\<close>); the
  request for the write carries that MSU, and \<open>r\<close> would append the write
  without a version lookup. \<open>p\<close> then indexes \<open>d\<close> again at seqno 1, an update
  of a live document, which advances the MSU to 1, and the request for the
  second write carries 1. \<open>r\<close> applies the second write first.
\<close>

lemma a9_msu_witness:
  fixes t :: primary_term and d :: document_id and c c2 :: document_content
    and orig :: operation_origin and p r :: allocation_id
  assumes pr: "p \<noteq> r" and t: "0 < t"
  shows "\<exists>st w rop. system_reachable st \<and> sys_replications st w = Some rop
           \<and> rop_msu rop < wr_seq_no w
           \<and> replica_takes_append_only (replica_advance_msu (rop_msu rop) (sys_replicas st r))
               (replica_op_of_receipt w)"
    and "\<exists>st w rop w'. system_reachable st \<and> sys_replications st w = Some rop
           \<and> w' \<in> sys_accepted_writes st \<and> wr_id w' = wr_id w
           \<and> wr_seq_no w' < wr_seq_no w \<and> rop_msu rop = wr_seq_no w"
    and "\<exists>st w rop w'. system_reachable st \<and> sys_replications st w = Some rop
           \<and> w' \<in> sys_accepted_writes st \<and> wr_id w' = wr_id w
           \<and> wr_seq_no w < wr_seq_no w' \<and> sys_replica_after_writes st r w' \<noteq> None"
    and "\<exists>st w w'. system_reachable st \<and> r \<in> sys_line_copies st
           \<and> w \<in> sys_accepted_writes st \<and> copy_has_processed st r w
           \<and> w' \<in> sys_accepted_writes st \<and> wr_id w' = wr_id w
           \<and> wr_seq_no w' < wr_seq_no w \<and> \<not> copy_has_processed st r w'"
proof -
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c, pwr_refresh_policy = Refresh_none\<rparr>"
  define req2 where "req2 =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c2, pwr_refresh_policy = Refresh_none\<rparr>"
  have req_fields: "pwr_id req = d" "pwr_kind req = Primary_index"
    "pwr_id req2 = d" "pwr_kind req2 = Primary_index"
    by (simp_all add: req_def req2_def)
  have mode: "fst (primary_auto_id_step req a) = None" "fst (primary_auto_id_step req2 a) = None"
    for a
    by (simp_all add: req_def req2_def primary_auto_id_step_def plan_auto_id_index_mode_def
                      can_optimize_add_document_def has_auto_generated_id_def)
  have fresh: "primary_append_only_fresh req pes" "primary_append_only_fresh req2 pes" for pes
    by (simp_all add: primary_append_only_fresh_def mode)
  define w where
    "w = write_receipt_of req t 0 (primary_assigned_version req primary_engine_initial)"
  have max0: "lcp_max_seq_no (pes_lcp primary_engine_initial) = -1"
    by (simp add: primary_engine_initial_def lcp_initial_def no_ops_performed_def)
  have msu0: "pes_msu primary_engine_initial = -1"
    by (simp add: primary_engine_initial_def msu_initial_def no_ops_performed_def)
  obtain s4 where r4: "system_reachable s4" and tc4: "two_copy_state p r t s4"
    using a4_recovery_witness(3)[OF pr t] by blast
  note s4_facts = tc4[unfolded two_copy_state_def]
  define s5 where "s5 = s4\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s4)\<rparr>"
  have "system_step s4 s5"
    unfolding s5_def
    by (rule sys_acquire_doc_lock) (simp add: s4_facts holds_doc_id_lock_def)
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  define s6 where "s6 =
    s5\<lparr>sys_permits := (sys_permits s5)\<lparr>op_active := op_active (sys_permits s5) + 1\<rparr>\<rparr>"
  have "system_step s5 s6"
    unfolding s6_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s5_def s4_facts operation_permits_initial_def try_acquire_permit_def)
  with r5 have r6: "system_reachable s6"
    by (rule document_write_system.reachable_step)
  have s6_simps:
    "sys_held_doc_ids s6 = {d}" "op_active (sys_permits s6) = 1"
    "sys_terms s6 = primary_terms_initial t" "sys_primary s6 = primary_engine_initial"
    "sys_replications s6 = Map.empty" "sys_tracker s6 = sys_tracker s4"
    "sys_replicas s6 = (\<lambda>aid. replica_engine_initial)"
    "sys_routing s6 = sys_routing s4"
    "sys_primary_after_writes s6 = Map.empty" "sys_durability s6 = Durability_async"
    "sys_accepted_writes s6 = {}" "sys_acked_writes s6 = {}"
    "sys_retired_allocations s6 = {}" "sys_primary_aid s6 = Some p"
    "sys_promotion s6 = None" "sys_crashed_copies s6 = {}"
    by (simp_all add: s6_def s5_def s4_facts operation_permits_initial_def)
  define s7 where "s7 = system_apply_primary_write req t s6"
  have "system_step s6 s7"
    unfolding s7_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s6) (pwr_id req)"
      by (simp add: s6_simps req_fields holds_doc_id_lock_def)
    show "op_active (sys_permits s6) > 0"
      by (simp add: s6_simps)
    show "rt_primary_mode (sys_tracker s6)"
      by (simp add: s6_simps s4_facts)
    show "t = pts_operation (sys_terms s6)"
      by (simp add: s6_simps primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s6)"
      by (rule fresh)
  qed
  with r6 have r7: "system_reachable s7"
    by (rule document_write_system.reachable_step)
  have occ: "primary_write_ok (sys_primary s6) req"
    by (simp add: s6_simps req_def primary_write_ok_def primary_occ_ok_def
                  primary_if_seq_ok_def primary_version_ok_def
                  is_version_conflict_for_writes_def)
  have acc7: "sys_accepted_writes s7 = {w}"
    using system_apply_primary_write_accept(2)[OF occ, of t]
    by (simp add: s7_def w_def s6_simps max0)
  have prim7: "sys_primary s7 = snd (apply_primary_accept req t primary_engine_initial)"
    using system_apply_primary_write_accept(1)[OF occ, of t] by (simp add: s7_def s6_simps)
  have s7_simps:
    "sys_replications s7 = Map.empty" "sys_tracker s7 = sys_tracker s4"
    "sys_replicas s7 = (\<lambda>aid. replica_engine_initial)"
    "sys_routing s7 = sys_routing s4" "sys_held_doc_ids s7 = {d}"
    "op_active (sys_permits s7) = 1"
    "sys_primary_after_writes s7 = Map.empty" "sys_durability s7 = Durability_async"
    "sys_acked_writes s7 = {}" "sys_retired_allocations s7 = {}"
    "sys_primary_aid s7 = Some p" "sys_terms s7 = primary_terms_initial t"
    "sys_promotion s7 = None" "sys_crashed_copies s7 = {}"
    by (simp_all add: s7_def s6_simps system_apply_primary_write_def Let_def
               split: prod.splits)
  have msu7: "pes_msu (sys_primary s7) = -1"
  proof -
    have "primary_current_version primary_engine_initial d = None"
      by (simp add: primary_current_version_def resolve_doc_version_def primary_engine_initial_def
                    lvm_initial_def lvm_get_def lvm_get_for_write_def version_lookup_empty_def
                    lucene_version_of_def lucene_initial_def)
    then have "\<not> primary_advances_msu req m primary_engine_initial" for m
      by (simp add: primary_advances_msu_def req_fields version_is_live_def)
    then show ?thesis by (simp add: prim7 apply_primary_accept_msu msu0)
  qed
  have targets7: "system_replication_targets s7 = {r}"
    using pr by (auto simp: system_replication_targets_def s7_simps s4_facts)
  have unavailable7: "system_unavailable_in_sync s7 = {}"
    by (auto simp: system_unavailable_in_sync_def s7_simps s4_facts)
  define op8 where
    "op8 = mark_primary_applied {r} {} (sampled_replication_operation (pes_msu (sys_primary s7)))"
  define s8 where "s8 =
    s7\<lparr>sys_replications :=
          (sys_replications s7)(w \<mapsto>
            mark_primary_applied (system_replication_targets s7)
              (system_unavailable_in_sync s7)
              (sampled_replication_operation (pes_msu (sys_primary s7))))\<rparr>"
  have "system_step s7 s8"
    unfolding s8_def
    by (rule sys_mark_primary_applied) (simp_all add: acc7 s7_simps)
  with r7 have r8: "system_reachable s8"
    by (rule document_write_system.reachable_step)
  have repl8: "sys_replications s8 = [w \<mapsto> op8]"
    by (simp add: s8_def op8_def targets7 unavailable7 s7_simps)
  have op8_fields: "rop_targets op8 = {r}" "rop_msu op8 = -1"
    by (simp_all add: op8_def mark_primary_applied_fields msu7)
  have seq_w: "wr_seq_no w = 0" and id_w: "wr_id w = d"
    by (simp_all add: w_def write_receipt_of_def req_fields)
  have s8_simps:
    "sys_held_doc_ids s8 = {d}" "op_active (sys_permits s8) = 1"
    "sys_tracker s8 = sys_tracker s4" "sys_terms s8 = primary_terms_initial t"
    "sys_accepted_writes s8 = {w}"
    "sys_replicas s8 = (\<lambda>aid. replica_engine_initial)" "sys_routing s8 = sys_routing s4"
    "sys_primary_after_writes s8 = Map.empty" "sys_durability s8 = Durability_async"
    "sys_acked_writes s8 = {}" "sys_retired_allocations s8 = {}"
    "sys_primary_aid s8 = Some p" "sys_promotion s8 = None" "sys_crashed_copies s8 = {}"
    by (simp_all add: s8_def s7_simps acc7)
  have prim8: "sys_primary s8 = sys_primary s7" by (simp add: s8_def)
  have append8: "replica_takes_append_only
                   (replica_advance_msu (rop_msu op8) (sys_replicas s8 r)) (replica_op_of_receipt w)"
    by (simp add: replica_takes_append_only_iff op8_fields s8_simps replica_op_of_receipt_def
                  w_def write_receipt_of_def req_fields replica_engine_initial_def lcp_initial_def
                  lcp_has_processed_def advance_max_seq_no_of_updates_def is_assigned_seq_no_def
                  msu_initial_def no_ops_performed_def)
  text \<open>\<open>p\<close> indexes \<open>d\<close> again, an update of a live document.\<close>
  define s9 where "s9 = system_apply_primary_write req2 t s8"
  have "system_step s8 s9"
    unfolding s9_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s8) (pwr_id req2)"
      by (simp add: s8_simps req_fields holds_doc_id_lock_def)
    show "op_active (sys_permits s8) > 0"
      by (simp add: s8_simps)
    show "rt_primary_mode (sys_tracker s8)"
      by (simp add: s8_simps s4_facts)
    show "t = pts_operation (sys_terms s8)"
      by (simp add: s8_simps primary_terms_initial_def)
    show "primary_append_only_fresh req2 (sys_primary s8)"
      by (rule fresh)
  qed
  with r8 have r9: "system_reachable s9"
    by (rule document_write_system.reachable_step)
  have cur8: "primary_current_version (sys_primary s8) d =
                Some (Index_version 0 t (wr_version w))"
  proof -
    have "fst (primary_auto_id_step req (pes_auto_id primary_engine_initial)) =
            Some Lucene_add_document
          \<longrightarrow> lvm_get (pes_version_map primary_engine_initial) (pwr_id req) = None"
      by (simp add: mode)
    from primary_accept_current_version[OF this, of t]
    show ?thesis
      by (simp add: prim8 prim7 w_def write_receipt_of_def req_fields max0)
  qed
  have ok2: "primary_write_ok (sys_primary s8) req2"
    using cur8
    by (simp add: primary_write_ok_def req2_def primary_occ_ok_def primary_if_seq_ok_def
                  primary_version_ok_def is_version_conflict_for_writes_def)
  have max8: "lcp_max_seq_no (pes_lcp (sys_primary s8)) = 0"
    using apply_primary_accept_max_seq_no[of req t primary_engine_initial]
    by (simp add: prim8 prim7 max0)
  have msu8: "pes_msu (sys_primary s8) = -1" by (simp add: prim8 msu7)
  define w2 where
    "w2 = write_receipt_of req2 t 1 (primary_assigned_version req2 (sys_primary s8))"
  have seq_w2: "wr_seq_no w2 = 1" and id_w2: "wr_id w2 = d"
    and pol2: "wr_refresh_policy w2 = Refresh_none"
    by (simp_all add: w2_def write_receipt_of_def req_fields req2_def)
  have w2_ne: "w2 \<noteq> w" "w \<noteq> w2" using seq_w seq_w2 by auto
  have acc9: "sys_accepted_writes s9 = {w2, w}"
    using system_apply_primary_write_accept(2)[OF ok2, of t] max8
    by (simp add: s9_def w2_def s8_simps)
  have prim9: "sys_primary s9 = snd (apply_primary_accept req2 t (sys_primary s8))"
    unfolding s9_def by (rule system_apply_primary_write_accept(1)[OF ok2])
  have adv9: "primary_advances_msu req2 None (sys_primary s8)"
    using cur8
    by (simp add: primary_advances_msu_def req_fields version_is_live_def is_delete_version_def)
  have msu9: "pes_msu (sys_primary s9) = 1"
    by (simp add: prim9 apply_primary_accept_msu mode adv9 max8 msu8
                  advance_msu_on_update_or_delete_def advance_max_seq_no_of_updates_def
                  is_assigned_seq_no_def)
  have s9_simps:
    "sys_replications s9 = [w \<mapsto> op8]" "sys_tracker s9 = sys_tracker s4"
    "sys_replicas s9 = (\<lambda>aid. replica_engine_initial)"
    "sys_routing s9 = sys_routing s4" "op_active (sys_permits s9) = 1"
    "sys_primary_after_writes s9 = Map.empty" "sys_durability s9 = Durability_async"
    "sys_acked_writes s9 = {}" "sys_retired_allocations s9 = {}"
    "sys_primary_aid s9 = Some p" "sys_terms s9 = primary_terms_initial t"
    "sys_promotion s9 = None" "sys_crashed_copies s9 = {}"
    by (simp_all add: s9_def s8_simps repl8 system_apply_primary_write_def Let_def
               split: prod.splits)
  have targets9: "system_replication_targets s9 = {r}"
    using pr by (auto simp: system_replication_targets_def s9_simps s4_facts)
  have unavailable9: "system_unavailable_in_sync s9 = {}"
    by (auto simp: system_unavailable_in_sync_def s9_simps s4_facts)
  define op10 where
    "op10 = mark_primary_applied {r} {} (sampled_replication_operation (pes_msu (sys_primary s9)))"
  define s10 where "s10 =
    s9\<lparr>sys_replications :=
          (sys_replications s9)(w2 \<mapsto>
            mark_primary_applied (system_replication_targets s9)
              (system_unavailable_in_sync s9)
              (sampled_replication_operation (pes_msu (sys_primary s9))))\<rparr>"
  have "system_step s9 s10"
    unfolding s10_def
    by (rule sys_mark_primary_applied) (simp_all add: acc9 s9_simps w2_ne)
  with r9 have r10: "system_reachable s10"
    by (rule document_write_system.reachable_step)
  have repl10: "sys_replications s10 = [w \<mapsto> op8, w2 \<mapsto> op10]"
    by (simp add: s10_def op10_def targets9 unavailable9 s9_simps)
  have op10_fields: "rop_targets op10 = {r}" "rop_msu op10 = 1"
    by (simp_all add: op10_def mark_primary_applied_fields msu9)
  have none10: "sys_replica_after_writes s10 r w2 = None"
  proof (rule ccontr)
    assume "sys_replica_after_writes s10 r w2 \<noteq> None"
    then obtain awa where "sys_replica_after_writes s9 r w2 = Some awa"
      by (auto simp: s10_def)
    then have "w2 \<in> dom (sys_replications s9)"
      by (rule system_reachable_replica_after_write_live[OF r9])
    then show False using w2_ne by (simp add: s9_simps)
  qed
  have s10_simps: "op_active (sys_permits s10) = 1" "sys_crashed_copies s10 = {}"
    "sys_accepted_writes s10 = {w2, w}"
    by (simp_all add: s10_def s9_simps acc9)
  text \<open>\<open>r\<close> applies the second write before the first.\<close>
  define s11 where "s11 =
    s10\<lparr>
      sys_replicas := (sys_replicas s10)(r :=
        snd (replica_apply_step (replica_op_of_receipt w2)
               (replica_advance_msu (rop_msu op10) (sys_replicas s10 r)))),
      sys_replica_after_writes := (sys_replica_after_writes s10)(r :=
        (sys_replica_after_writes s10 r)(w2 \<mapsto>
          replica_write_after_write w2 False (sys_durability s10) (sys_replicas s10 r)))
    \<rparr>"
  have "system_step s10 s11"
    unfolding s11_def
    by (rule sys_replica_write[where rop = op10])
       (simp_all add: s10_simps repl10 op10_fields none10 pol2)
  with r10 have r11: "system_reachable s11"
    by (rule document_write_system.reachable_step)
  show "\<exists>st w rop. system_reachable st \<and> sys_replications st w = Some rop
          \<and> rop_msu rop < wr_seq_no w
          \<and> replica_takes_append_only (replica_advance_msu (rop_msu rop) (sys_replicas st r))
              (replica_op_of_receipt w)"
  proof (intro exI conjI)
    show "system_reachable s8" by (rule r8)
    show "sys_replications s8 w = Some op8" by (simp add: repl8)
    show "rop_msu op8 < wr_seq_no w" by (simp add: op8_fields seq_w)
    show "replica_takes_append_only (replica_advance_msu (rop_msu op8) (sys_replicas s8 r))
            (replica_op_of_receipt w)"
      by (rule append8)
  qed
  show "\<exists>st w rop w'. system_reachable st \<and> sys_replications st w = Some rop
          \<and> w' \<in> sys_accepted_writes st \<and> wr_id w' = wr_id w
          \<and> wr_seq_no w' < wr_seq_no w \<and> rop_msu rop = wr_seq_no w"
  proof (intro exI conjI)
    show "system_reachable s11" by (rule r11)
    show "sys_replications s11 w2 = Some op10" by (simp add: s11_def repl10)
    show "w \<in> sys_accepted_writes s11" by (simp add: s11_def s10_simps)
    show "wr_id w = wr_id w2" by (simp add: id_w id_w2)
    show "wr_seq_no w < wr_seq_no w2" by (simp add: seq_w seq_w2)
    show "rop_msu op10 = wr_seq_no w2" by (simp add: op10_fields seq_w2)
  qed
  show "\<exists>st w rop w'. system_reachable st \<and> sys_replications st w = Some rop
          \<and> w' \<in> sys_accepted_writes st \<and> wr_id w' = wr_id w
          \<and> wr_seq_no w < wr_seq_no w' \<and> sys_replica_after_writes st r w' \<noteq> None"
  proof (intro exI conjI)
    show "system_reachable s11" by (rule r11)
    show "sys_replications s11 w = Some op8" using w2_ne by (simp add: s11_def repl10)
    show "w2 \<in> sys_accepted_writes s11" by (simp add: s11_def s10_simps)
    show "wr_id w2 = wr_id w" by (simp add: id_w id_w2)
    show "wr_seq_no w < wr_seq_no w2" by (simp add: seq_w seq_w2)
    show "sys_replica_after_writes s11 r w2 \<noteq> None" by (simp add: s11_def)
  qed
  have processed11: "lcp_has_processed (res_lcp (sys_replicas s11 r)) s \<longleftrightarrow>
                       lcp_has_processed lcp_initial s \<or> s = 1" for s
  proof -
    have "lcp_bounded (res_lcp (replica_advance_msu (rop_msu op10) replica_engine_initial))"
      by (simp add: replica_engine_initial_def lcp_bounded_initial)
    from replica_apply_step_processed_iff[OF this, of "replica_op_of_receipt w2" s]
    show ?thesis
      by (simp add: s11_def s10_def s9_simps replica_engine_initial_def
                    replica_op_of_receipt_def seq_w2)
  qed
  show "\<exists>st w w'. system_reachable st \<and> r \<in> sys_line_copies st
          \<and> w \<in> sys_accepted_writes st \<and> copy_has_processed st r w
          \<and> w' \<in> sys_accepted_writes st \<and> wr_id w' = wr_id w
          \<and> wr_seq_no w' < wr_seq_no w \<and> \<not> copy_has_processed st r w'"
  proof (intro exI conjI)
    show "system_reachable s11" by (rule r11)
    show "r \<in> sys_line_copies s11"
      by (simp add: s11_def s10_def s9_def s8_def s7_def s6_def s5_def s4_facts)
    show "w2 \<in> sys_accepted_writes s11" by (simp add: s11_def s10_simps)
    show "copy_has_processed s11 r w2"
      by (simp add: copy_has_processed_def processed11 seq_w2)
    show "w \<in> sys_accepted_writes s11" by (simp add: s11_def s10_simps)
    show "wr_id w = wr_id w2" by (simp add: id_w id_w2)
    show "wr_seq_no w < wr_seq_no w2" by (simp add: seq_w seq_w2)
    have "\<not> lcp_has_processed lcp_initial 0"
      by (simp add: lcp_has_processed_def lcp_initial_def no_ops_performed_def)
    then show "\<not> copy_has_processed s11 r w"
      by (simp add: copy_has_processed_def processed11 seq_w)
  qed
qed

text \<open>
  Non-vacuity of the M110 line copies (FIDELITY_GAPS A9). For three distinct
  copies \<open>p\<close>, \<open>r\<close> and \<open>q\<close>, \<open>p\<close> indexes document \<open>d\<close> at seqno 0 while \<open>r\<close> is
  in sync, and \<open>r\<close> has not applied the write yet. The master then adds \<open>q\<close>,
  which recovers from \<open>p\<close>: its engine starts from \<open>p\<close>'s, which processed the
  write, and \<open>q\<close> joins the copies of the line. The master fails \<open>p\<close>, and with
  it the still initializing \<open>q\<close> (\<^verbatim>\<open>RoutingNodes.failShard:637-663\<close>), and
  promotes \<open>r\<close>. \<open>q\<close>'s engine is still there. \<open>r\<close>'s engine did not process the
  write, so \<open>r\<close>'s takeover leaves \<open>q\<close> out of the new line and keeps \<open>r\<close> in
  it. A Java copy in \<open>q\<close>'s place would roll back to the global checkpoint on
  seeing \<open>r\<close>'s term (\<^verbatim>\<open>IndexShard.java:4598-4612\<close>; FIDELITY_GAPS B9, B10).
\<close>

lemma a9_line_copies_witness:
  fixes t :: primary_term and d :: document_id and c :: document_content
    and orig :: operation_origin and p r q :: allocation_id
  assumes pr: "p \<noteq> r" and pq: "p \<noteq> q" and rq: "r \<noteq> q" and t: "0 < t"
  shows "\<exists>st w. system_reachable st \<and> q \<in> sys_line_copies st
           \<and> w \<in> sys_accepted_writes st \<and> copy_has_processed st q w"
    and "\<exists>st w. system_reachable st \<and> system_step st (system_hand_over_primary r st)
           \<and> w \<in> sys_accepted_writes st \<and> q \<in> sys_line_copies st
           \<and> copy_has_processed st q w \<and> \<not> copy_has_processed st r w
           \<and> q \<notin> sys_line_copies (system_hand_over_primary r st)
           \<and> r \<in> sys_line_copies (system_hand_over_primary r st)"
proof -
  have qp: "q \<noteq> p" and qr: "q \<noteq> r" using pq rq by auto
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c, pwr_refresh_policy = Refresh_none\<rparr>"
  have req_fields: "pwr_id req = d" "pwr_kind req = Primary_index"
    by (simp_all add: req_def)
  have mode: "fst (primary_auto_id_step req a) = None" for a
    by (simp add: req_def primary_auto_id_step_def plan_auto_id_index_mode_def
                  can_optimize_add_document_def has_auto_generated_id_def)
  have fresh: "primary_append_only_fresh req pes" for pes
    by (simp add: primary_append_only_fresh_def mode)
  define w where
    "w = write_receipt_of req t 0 (primary_assigned_version req primary_engine_initial)"
  have max0: "lcp_max_seq_no (pes_lcp primary_engine_initial) = -1"
    by (simp add: primary_engine_initial_def lcp_initial_def no_ops_performed_def)
  have seq_w: "wr_seq_no w = 0" by (simp add: w_def write_receipt_of_def)
  obtain s4 where r4: "system_reachable s4" and tc4: "two_copy_state p r t s4"
    using a4_recovery_witness(3)[OF pr t] by blast
  note s4_facts = tc4[unfolded two_copy_state_def]
  define s5 where "s5 = s4\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s4)\<rparr>"
  have "system_step s4 s5"
    unfolding s5_def
    by (rule sys_acquire_doc_lock) (simp add: s4_facts holds_doc_id_lock_def)
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  define s6 where "s6 =
    s5\<lparr>sys_permits := (sys_permits s5)\<lparr>op_active := op_active (sys_permits s5) + 1\<rparr>\<rparr>"
  have "system_step s5 s6"
    unfolding s6_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s5_def s4_facts operation_permits_initial_def try_acquire_permit_def)
  with r5 have r6: "system_reachable s6"
    by (rule document_write_system.reachable_step)
  have s6_simps:
    "sys_held_doc_ids s6 = {d}" "op_active (sys_permits s6) = 1"
    "sys_terms s6 = primary_terms_initial t" "sys_primary s6 = primary_engine_initial"
    "sys_tracker s6 = sys_tracker s4" "sys_routing s6 = sys_routing s4"
    "sys_replicas s6 = (\<lambda>aid. replica_engine_initial)"
    "sys_used_allocations s6 = {p, r}" "sys_recoveries s6 = sys_recoveries s4"
    "sys_line_copies s6 = sys_line_copies s4" "sys_peer_allocations s6 = sys_peer_allocations s4"
    "sys_accepted_writes s6 = {}" "sys_retired_allocations s6 = {}"
    "sys_primary_aid s6 = Some p" "sys_crashed_copies s6 = {}"
    "permit_available (sys_permits s6)"
    by (simp_all add: s6_def s5_def s4_facts operation_permits_initial_def permit_available_def)
  define s7 where "s7 = system_apply_primary_write req t s6"
  have "system_step s6 s7"
    unfolding s7_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s6) (pwr_id req)"
      by (simp add: s6_simps req_fields holds_doc_id_lock_def)
    show "op_active (sys_permits s6) > 0"
      by (simp add: s6_simps)
    show "rt_primary_mode (sys_tracker s6)"
      by (simp add: s6_simps s4_facts)
    show "t = pts_operation (sys_terms s6)"
      by (simp add: s6_simps primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s6)"
      by (rule fresh)
  qed
  with r6 have r7: "system_reachable s7"
    by (rule document_write_system.reachable_step)
  have occ: "primary_write_ok (sys_primary s6) req"
    by (simp add: s6_simps req_def primary_write_ok_def primary_occ_ok_def
                  primary_if_seq_ok_def primary_version_ok_def
                  is_version_conflict_for_writes_def)
  have acc7: "sys_accepted_writes s7 = {w}"
    using system_apply_primary_write_accept(2)[OF occ, of t]
    by (simp add: s7_def w_def s6_simps max0)
  have processed7: "lcp_has_processed (pes_lcp (sys_primary s7)) 0"
    using system_reachable_primary_processed_ok[OF r7] acc7 seq_w
    by (simp add: system_primary_processed_ok_def)
  have s7_simps:
    "sys_tracker s7 = sys_tracker s4" "sys_routing s7 = sys_routing s4"
    "sys_replicas s7 = (\<lambda>aid. replica_engine_initial)"
    "sys_used_allocations s7 = {p, r}" "sys_recoveries s7 = sys_recoveries s4"
    "sys_line_copies s7 = sys_line_copies s4" "sys_peer_allocations s7 = sys_peer_allocations s4"
    "sys_retired_allocations s7 = {}" "sys_primary_aid s7 = Some p"
    "sys_crashed_copies s7 = {}" "sys_terms s7 = primary_terms_initial t"
    "permit_available (sys_permits s7)"
    by (simp_all add: s7_def s6_simps system_apply_primary_write_def Let_def
               split: prod.splits)
  text \<open>The master adds \<open>q\<close>, and \<open>p\<close> applies that routing.\<close>
  define s8 where "s8 =
    s7\<lparr>sys_routing := initialize_replica q (sys_routing s7),
        sys_used_allocations := insert q (sys_used_allocations s7),
        sys_peer_allocations := insert q (sys_peer_allocations s7)\<rparr>"
  have "system_step s7 s8"
    unfolding s8_def
    by (rule sys_master_initialize_replica[where p = p])
       (simp_all add: s7_simps s4_facts qp qr)
  with r7 have r8: "system_reachable s8"
    by (rule document_write_system.reachable_step)
  have routing8: "sys_routing s8 = initialize_replica q (sys_routing s4)"
    by (simp add: s8_def s7_simps)
  have init8: "system_initializing_copies s8 = {q}"
    using qp qr by (auto simp: system_initializing_copies_def routing8 s4_facts)
  have in_sync8: "rt_in_sync (srv_tracker (sys_routing s8)) = {p, r}"
    by (simp add: routing8 s4_facts)
  have s8_simps: "sys_tracker s8 = sys_tracker s4" "sys_retired_allocations s8 = {}"
    by (simp_all add: s8_def s7_simps)
  define v where "v = Suc (rt_applied_cluster_state_version (sys_tracker s4))"
  have "\<exists>T. update_from_master v {p, r} {q} (sys_tracker s4) = Some T"
    by (simp add: update_from_master_def v_def master_in_sync_ids_locally_known_def s4_facts
                  remove_unknown_allocations_def Let_def)
  then obtain T9 where T9: "update_from_master v {p, r} {q} (sys_tracker s4) = Some T9"
    by blast
  have T9_fields: "rt_primary_mode T9" "\<not> rt_handoff_in_progress T9"
    "rt_local_checkpoints T9 q \<noteq> None"
    using T9 s4_facts
    by (auto simp: update_from_master_def v_def master_in_sync_ids_locally_known_def
                   remove_unknown_allocations_def add_initializing_ids_primary_def
                   advance_global_checkpoint_def Let_def
             split: if_splits)
  define s9 where "s9 = s8\<lparr>sys_tracker := T9\<rparr>"
  have "system_step s8 s9"
    unfolding s9_def
  proof (rule sys_tracker_update_from_master[where version = v])
    show "update_from_master v (rt_in_sync (srv_tracker (sys_routing s8)))
            (system_initializing_copies s8) (sys_tracker s8) = Some T9"
      using T9 by (simp add: in_sync8 init8 s8_simps)
  qed
  with r8 have r9: "system_reachable s9"
    by (rule document_write_system.reachable_step)
  have s9_simps: "sys_tracker s9 = T9" "sys_routing s9 = initialize_replica q (sys_routing s4)"
    "sys_recoveries s9 = sys_recoveries s4" "sys_retired_allocations s9 = {}"
    "sys_crashed_copies s9 = {}" "sys_primary_aid s9 = Some p"
    "permit_available (sys_permits s9)"
    "sys_replicas s9 = (\<lambda>aid. replica_engine_initial)" "sys_primary s9 = sys_primary s7"
    "sys_line_copies s9 = sys_line_copies s4" "sys_accepted_writes s9 = {w}"
    "sys_terms s9 = primary_terms_initial t"
    by (simp_all add: s9_def s8_def s7_simps acc7)
  text \<open>\<open>q\<close> recovers from \<open>p\<close>; its engine starts from \<open>p\<close>'s.\<close>
  define rr0 where
    "rr0 = peer_recovery_initial p (srv_relocation_target (sys_routing s9) = Some q)"
  define s10 where "s10 = s9\<lparr>sys_recoveries := (sys_recoveries s9)(q \<mapsto> rr0)\<rparr>"
  have "system_step s9 s10"
    unfolding s10_def rr0_def
    by (rule sys_recovery_start)
       (simp_all add: s9_simps s4_facts T9_fields qp qr primary_terms_initial_def)
  with r9 have r10: "system_reachable s10"
    by (rule document_write_system.reachable_step)
  define T11 where "T11 = T9\<lparr>rt_tracked := insert q (rt_tracked T9)\<rparr>"
  have it: "initiate_tracking q (sys_tracker s10) = Some T11"
    by (simp add: initiate_tracking_def T11_def s10_def s9_simps T9_fields)
  define s11 where "s11 =
    s10\<lparr>sys_tracker := T11,
        sys_replicas := (sys_replicas s10)(q :=
          replica_engine_of_primary (sys_primary s10) (rt_global_checkpoint (sys_tracker s10))
            (res_translog (sys_replicas s10 q))),
        sys_stores := (sys_stores s10)(q :=
          (primary_commit (sys_primary s10))\<lparr>
            db_translog := translog_durable (res_translog (sys_replicas s10 q))\<rparr>),
        sys_recoveries := (sys_recoveries s10)(q \<mapsto> rr0\<lparr>prc_phase := Recovery_tracked\<rparr>),
        sys_own_stores := sys_own_stores s10 - {q},
        sys_line_copies := insert q (sys_line_copies s10)\<rparr>"
  have "system_step s10 s11"
    unfolding s11_def
    by (rule sys_recovery_initiate_tracking[OF _ _ _ _ _ _ _ it])
       (simp_all add: s10_def s9_simps s4_facts rr0_def)
  with r10 have r11: "system_reachable s11"
    by (rule document_write_system.reachable_step)
  have s11_simps: "sys_routing s11 = initialize_replica q (sys_routing s4)"
    "q \<in> sys_line_copies s11" "sys_accepted_writes s11 = {w}"
    "sys_primary_aid s11 = Some p" "sys_terms s11 = primary_terms_initial t"
    "sys_crashed_copies s11 = {}" "sys_replicas s11 r = replica_engine_initial"
    "res_lcp (sys_replicas s11 q) = pes_lcp (sys_primary s7)"
    using rq by (simp_all add: s11_def s10_def s9_simps replica_engine_of_primary_def)
  have processed_q: "copy_has_processed s11 q w"
    using processed7 by (simp add: copy_has_processed_def s11_simps seq_w)
  show "\<exists>st w. system_reachable st \<and> q \<in> sys_line_copies st
          \<and> w \<in> sys_accepted_writes st \<and> copy_has_processed st q w"
  proof (intro exI conjI)
    show "system_reachable s11" by (rule r11)
    show "q \<in> sys_line_copies s11" by (simp add: s11_simps)
    show "w \<in> sys_accepted_writes s11" by (simp add: s11_simps)
    show "copy_has_processed s11 q w" by (rule processed_q)
  qed
  text \<open>The master fails \<open>p\<close> and promotes \<open>r\<close>, which takes over.\<close>
  define cv where "cv = cluster_state_value (srv_cluster (sys_routing s11))"
  define s12 where "s12 =
    s11\<lparr>sys_routing :=
          fail_and_promote p (Some r) (\<lambda>x. Some x) (Cluster_state_success cv)
            (sys_routing s11)\<rparr>"
  have st12: "system_step s11 s12"
    unfolding s12_def by (rule sys_fail_shard_copy)
  from r11 st12 have r12: "system_reachable s12"
    by (rule document_write_system.reachable_step)
  have cand: "r \<in> promotion_candidates p (sys_routing s11)"
    using pr by (simp add: promotion_candidates_def s11_simps s4_facts)
  have active: "active_primary_fails p (\<lambda>x. Some x) (Cluster_state_success cv) (sys_routing s11)"
    by (simp add: active_primary_fails_def copy_failure_applies_def cv_def s11_simps s4_facts
                  cluster_state_rmw_allowed_def)
  have routing12: "srv_primary (sys_routing s12) = Some r"
    "srv_primary_term (sys_routing s12) = Suc t" "r \<in> srv_serving (sys_routing s12)"
    using pr promoted_copy_named[OF cand] active
    by (simp_all add: s12_def cv_def fail_and_promote_def fail_shard_copy_def s11_simps
                      s4_facts cluster_state_rmw_allowed_def in_sync_after_removal_def
                      remove_from_in_sync_def copies_failed_with_def
                      relocation_after_removal_def initialize_replica_def)
  have s12_simps: "sys_primary_aid s12 = Some p" "sys_terms s12 = primary_terms_initial t"
    "sys_crashed_copies s12 = {}" "sys_replicas s12 = sys_replicas s11"
    "sys_line_copies s12 = sys_line_copies s11" "sys_history s12 = sys_history s11"
    "sys_accepted_writes s12 = {w}"
    by (simp_all add: s12_def s11_simps)
  have st13: "system_step s12 (system_hand_over_primary r s12)"
    by (rule sys_start_promotion) (simp_all add: routing12 s12_simps primary_terms_initial_def pr)
  have e_r: "sys_replicas s12 r = replica_engine_initial"
    by (simp add: s12_simps s11_simps)
  have not_r: "\<not> copy_has_processed s12 r w"
    by (simp add: copy_has_processed_def e_r seq_w replica_engine_initial_def
                  lcp_has_processed_def lcp_initial_def no_ops_performed_def)
  have max_r: "lcp_max_seq_no (pes_lcp (engine_of_replica (sys_replicas s12 r))) = -1"
    by (simp add: e_r engine_of_replica_def replica_engine_initial_def
                  lcp_initial_def no_ops_performed_def)
  have q_out: "q \<notin> sys_line_copies (system_hand_over_primary r s12)"
  proof
    assume "q \<in> sys_line_copies (system_hand_over_primary r s12)"
    then have bound: "lcp_has_processed (res_lcp (sys_replicas s12 q)) s \<Longrightarrow>
                        s \<le> lcp_max_seq_no (pes_lcp (engine_of_replica (sys_replicas s12 r)))"
      for s
      by (simp add: system_hand_over_primary_def line_start_copies_def line_start_ok_def)
    have "lcp_has_processed (res_lcp (sys_replicas s12 q)) 0"
      using processed7 by (simp add: s12_simps s11_simps)
    from bound[OF this] show False by (simp add: max_r)
  qed
  have r_in: "r \<in> sys_line_copies (system_hand_over_primary r s12)"
    by (rule promoted_copy_in_new_line[OF r12])
  show "\<exists>st w. system_reachable st \<and> system_step st (system_hand_over_primary r st)
          \<and> w \<in> sys_accepted_writes st \<and> q \<in> sys_line_copies st
          \<and> copy_has_processed st q w \<and> \<not> copy_has_processed st r w
          \<and> q \<notin> sys_line_copies (system_hand_over_primary r st)
          \<and> r \<in> sys_line_copies (system_hand_over_primary r st)"
  proof (intro exI conjI)
    show "system_reachable s12" by (rule r12)
    show "system_step s12 (system_hand_over_primary r s12)" by (rule st13)
    show "w \<in> sys_accepted_writes s12" by (simp add: s12_simps)
    show "q \<in> sys_line_copies s12" by (simp add: s12_simps s11_simps)
    show "copy_has_processed s12 q w"
      using processed_q by (simp add: copy_has_processed_def s12_simps)
    show "\<not> copy_has_processed s12 r w" by (rule not_r)
    show "q \<notin> sys_line_copies (system_hand_over_primary r s12)" by (rule q_out)
    show "r \<in> sys_line_copies (system_hand_over_primary r s12)" by (rule r_in)
  qed
qed

text \<open>
  Non-vacuity of the M111 started copies (FIDELITY_GAPS A9). In the run of
  \<open>a3_replication_witnesses\<close> the primary \<open>p\<close> and the replica \<open>r\<close> are both
  started and the tracker is in primary mode; the step that creates the
  operation for \<open>p\<close>'s write targets \<open>r\<close>, the one started copy other than
  \<open>p\<close>, so \<open>new_replication_targets_started_copies\<close> and
  \<open>primary_tracks_started_copies\<close> have a non-empty instance. In the failure
  branch of that run the master fails \<open>r\<close> and it is retired, which
  \<open>retired_copy_never_started\<close> keeps out of the master's in-sync set and the
  started and initializing copies. The initial state is reachable in replica
  mode.
\<close>

lemma a9_started_copies_witness:
  fixes p r :: allocation_id
  assumes pr: "p \<noteq> r"
  shows "\<exists>st st' w rop. system_reachable st \<and> system_step st st'
           \<and> sys_replications st w = None \<and> sys_replications st' w = Some rop
           \<and> rt_primary_mode (sys_tracker st)
           \<and> srv_serving (sys_routing st) - set_option (sys_primary_aid st) = {r}
           \<and> r \<in> rop_targets rop"
    and "\<exists>st. system_reachable st \<and> r \<in> sys_retired_allocations st"
    and "\<exists>st. system_reachable st \<and> \<not> rt_primary_mode (sys_tracker st)"
proof -
  obtain st st' w rop where reach: "system_reachable st" and step: "system_step st st'"
    and none: "sys_replications st w = None" and some: "sys_replications st' w = Some rop"
    and srv: "srv_serving (sys_routing st) = {p, r}" and pa: "sys_primary_aid st = Some p"
    and mode: "rt_primary_mode (sys_tracker st)" and tg: "rop_targets rop = {r}"
    using a3_replication_witnesses(4)[OF pr] by blast
  have started: "srv_serving (sys_routing st) - set_option (sys_primary_aid st) = {r}"
    using srv pa pr by auto
  have tr: "r \<in> rop_targets rop" by (simp add: tg)
  show "\<exists>st st' w rop. system_reachable st \<and> system_step st st'
          \<and> sys_replications st w = None \<and> sys_replications st' w = Some rop
          \<and> rt_primary_mode (sys_tracker st)
          \<and> srv_serving (sys_routing st) - set_option (sys_primary_aid st) = {r}
          \<and> r \<in> rop_targets rop"
    using reach step none some mode started tr by blast
  show "\<exists>st. system_reachable st \<and> r \<in> sys_retired_allocations st"
    using a3_replication_witnesses(3)[OF pr] by blast
  show "\<exists>st. system_reachable st \<and> \<not> rt_primary_mode (sys_tracker st)"
  proof (intro exI conjI)
    show "system_reachable (system_initial 0 no_ops_performed 1 undefined)"
      by (rule document_write_system.reachable_initial) (auto simp: system_is_initial_def)
    show "\<not> rt_primary_mode (sys_tracker (system_initial 0 no_ops_performed 1 undefined))"
      by (simp add: system_initial_def replication_tracker_initial_def)
  qed
qed

text \<open>
  Non-vacuity of the M95 relocation (FIDELITY_GAPS A4, relocation half). Copy
  \<open>p\<close> is activated as primary and indexes document \<open>d\<close> at seqno 0; with no
  other copy in sync the write is acked at once. The master then starts
  relocating \<open>p\<close> to a new copy \<open>q\<close>, and \<open>q\<close> recovers from \<open>p\<close>: \<open>p\<close> applies
  the routing, tracks \<open>q\<close> and marks it in sync, and the recovery finalizes.
  \<open>p\<close> blocks and drains its operation permits, starts the handoff and hands
  over to \<open>q\<close>, the recovery completes, and the master completes the
  relocation. The term is unchanged; \<open>q\<close> serves the acked write by realtime
  get, the engine of \<open>p\<close> (now a replica of \<open>q\<close>) has processed it, and \<open>q\<close>
  accepts a write conditional on its seqno and term at the next seqno. The
  drained and handoff states are reachable, so \<open>relocation_blocks_writes\<close> is
  not vacuous. Once \<open>p\<close> tracks \<open>q\<close>, and before \<open>q\<close> is in-sync, \<open>q\<close> is a
  replication target and its own engine has processed the acked write.
\<close>

lemma a4_relocation_witness:
  fixes t :: primary_term and d :: document_id and c c2 :: document_content
    and orig :: operation_origin and p q :: allocation_id
  assumes pq: "p \<noteq> q" and t: "0 < t"
  shows "\<exists>s_ack w st. system_reachable s_ack \<and> w \<in> sys_acked_writes s_ack
           \<and> wr_id w = d \<and> wr_content w = c \<and> wr_seq_no w = 0 \<and> wr_term w = t
           \<and> system_step\<^sup>*\<^sup>* s_ack st
           \<and> srv_primary (sys_routing st) = Some q \<and> sys_primary_aid st = Some q
           \<and> p \<notin> srv_assigned (sys_routing st)
           \<and> srv_relocation_target (sys_routing st) = None \<and> sys_relocation st = None
           \<and> srv_primary_term (sys_routing st) = t \<and> pts_operation (sys_terms st) = t
           \<and> w \<in> sys_acked_writes st \<and> copy_has_processed st p w
           \<and> rt_primary_mode (sys_tracker st) \<and> q \<in> rt_in_sync (sys_tracker st)
           \<and> system_realtime_get st d = Realtime_from_internal c"
    and "\<exists>st rel. system_reachable st \<and> sys_relocation st = Some rel
           \<and> rel_phase rel = Relocation_drained"
    and "\<exists>st rel. system_reachable st \<and> sys_relocation st = Some rel
           \<and> rel_phase rel = Relocation_handoff_started"
    and "\<exists>st req w2. system_reachable st
           \<and> srv_primary (sys_routing st) = Some q \<and> sys_primary_aid st = Some q
           \<and> pts_operation (sys_terms st) = t
           \<and> pwr_id req = d \<and> pwr_content req = c2
           \<and> pwr_if_seq_no req = Some 0 \<and> pwr_if_primary_term req = Some t
           \<and> w2 \<in> sys_accepted_writes st
           \<and> w2 = write_receipt_of req t 1 (wr_version w2)
           \<and> system_realtime_get st d = Realtime_from_internal c2"
    and "\<exists>st w rr. system_reachable st \<and> w \<in> sys_acked_writes st
           \<and> wr_id w = d \<and> wr_seq_no w = 0
           \<and> q \<in> sys_peer_allocations st
           \<and> sys_recoveries st q = Some rr \<and> prc_phase rr = Recovery_tracked
           \<and> q \<in> system_replication_targets st \<and> q \<notin> rt_in_sync (sys_tracker st)
           \<and> copy_has_processed st q w"
proof -
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c, pwr_refresh_policy = Refresh_none\<rparr>"
  have req_fields: "pwr_id req = d" "pwr_kind req = Primary_index" "pwr_content req = c"
    by (simp_all add: req_def)
  define w where
    "w = write_receipt_of req t 0 (primary_assigned_version req primary_engine_initial)"
  have pol: "wr_refresh_policy w = Refresh_none"
    by (simp add: w_def write_receipt_of_def req_def)
  define eng where "eng = snd (apply_primary_accept req t primary_engine_initial)"
  have fresh: "primary_append_only_fresh req primary_engine_initial"
    by (simp add: primary_append_only_fresh_def req_def primary_auto_id_step_def
                  plan_auto_id_index_mode_def can_optimize_add_document_def
                  has_auto_generated_id_def)
  have max0: "lcp_max_seq_no (pes_lcp primary_engine_initial) = -1"
    by (simp add: primary_engine_initial_def lcp_initial_def no_ops_performed_def)
  text \<open>The index is created with \<open>p\<close> as its started and activated primary.\<close>
  obtain t0 where t0: "t = Suc t0" using t by (cases t) simp_all
  obtain s2 where r2: "system_reachable s2" and oc2: "one_copy_state p t s2"
    using index_created_witness[of p t0] unfolding t0 by blast
  note s2_facts = oc2[unfolded one_copy_state_def]
  define T2 where "T2 = sys_tracker s2"
  have routing1: "srv_assigned (sys_routing s2) = {p}"
    "srv_primary (sys_routing s2) = Some p"
    "srv_serving (sys_routing s2) = {p}" "srv_failed (sys_routing s2) = {}"
    "srv_primary_term (sys_routing s2) = t"
    "srv_relocation_target (sys_routing s2) = None"
    "rt_in_sync (srv_tracker (sys_routing s2)) = {p}"
    by (simp_all add: s2_facts)
  have T2_fields: "rt_in_sync T2 = {p}" "rt_primary_mode T2" "\<not> rt_handoff_in_progress T2"
    "\<not> rt_relocated T2" "rt_pending_in_sync T2 = {}"
    "rt_local_checkpoints T2 p = Some no_ops_performed"
    "rt_tracked T2 = {p}" "rt_local_checkpoints T2 = [p \<mapsto> no_ops_performed]"
    "rt_applied_cluster_state_version T2 = 0"
    by (simp_all add: T2_def s2_facts)
  text \<open>\<open>p\<close> indexes \<open>d\<close>; the write is acked at once.\<close>
  define s3 where "s3 = s2\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s2)\<rparr>"
  have "system_step s2 s3"
    unfolding s3_def
    by (rule sys_acquire_doc_lock) (simp add: s2_facts holds_doc_id_lock_def)
  with r2 have r3: "system_reachable s3"
    by (rule document_write_system.reachable_step)
  define s4 where "s4 =
    s3\<lparr>sys_permits := (sys_permits s3)\<lparr>op_active := op_active (sys_permits s3) + 1\<rparr>\<rparr>"
  have "system_step s3 s4"
    unfolding s4_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s3_def s2_facts operation_permits_initial_def try_acquire_permit_def)
  with r3 have r4: "system_reachable s4"
    by (rule document_write_system.reachable_step)
  have s4_simps:
    "sys_held_doc_ids s4 = {d}" "op_active (sys_permits s4) = 1"
    "sys_permits s4 = operation_permits_initial\<lparr>op_active := 1\<rparr>"
    "sys_terms s4 = primary_terms_initial t" "sys_primary s4 = primary_engine_initial"
    "sys_replications s4 = Map.empty" "sys_tracker s4 = T2"
    "sys_routing s4 = sys_routing s2"
    "sys_primary_after_writes s4 = Map.empty" "sys_durability s4 = Durability_async"
    "sys_accepted_writes s4 = {}" "sys_acked_writes s4 = {}"
    "sys_retired_allocations s4 = {}" "sys_primary_aid s4 = Some p"
    "sys_promotion s4 = None" "sys_relocation s4 = None"
    "sys_used_allocations s4 = {p}" "sys_peer_allocations s4 = {}"
    "sys_recoveries s4 = Map.empty" "sys_crashed_copies s4 = {}"
    by (simp_all add: s4_def s3_def s2_facts T2_def operation_permits_initial_def)
  define s5 where "s5 = system_apply_primary_write req t s4"
  have "system_step s4 s5"
    unfolding s5_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s4) (pwr_id req)"
      by (simp add: s4_simps req_fields holds_doc_id_lock_def)
    show "op_active (sys_permits s4) > 0"
      by (simp add: s4_simps)
    show "rt_primary_mode (sys_tracker s4)"
      by (simp add: s4_simps T2_fields)
    show "t = pts_operation (sys_terms s4)"
      by (simp add: s4_simps primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s4)"
      using fresh by (simp add: s4_simps)
  qed
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  have occ: "primary_write_ok (sys_primary s4) req"
    by (simp add: s4_simps req_def primary_write_ok_def primary_occ_ok_def
                  primary_if_seq_ok_def primary_version_ok_def
                  is_version_conflict_for_writes_def)
  have acc5: "sys_accepted_writes s5 = {w}"
    using system_apply_primary_write_accept(2)[OF occ, of t]
    by (simp add: s5_def w_def s4_simps max0)
  have prim5: "sys_primary s5 = eng"
    using system_apply_primary_write_accept(1)[OF occ, of t]
    by (simp add: s5_def eng_def s4_simps)
  have s5_simps:
    "sys_replications s5 = Map.empty" "sys_tracker s5 = T2"
    "sys_routing s5 = sys_routing s2"
    "sys_permits s5 = operation_permits_initial\<lparr>op_active := 1\<rparr>"
    "sys_primary_after_writes s5 = Map.empty" "sys_durability s5 = Durability_async"
    "sys_acked_writes s5 = {}" "sys_retired_allocations s5 = {}"
    "sys_primary_aid s5 = Some p" "sys_terms s5 = primary_terms_initial t"
    "sys_promotion s5 = None" "sys_relocation s5 = None"
    "sys_used_allocations s5 = {p}" "sys_peer_allocations s5 = {}"
    "sys_recoveries s5 = Map.empty" "sys_crashed_copies s5 = {}"
    by (simp_all add: s5_def s4_simps system_apply_primary_write_def Let_def
               split: prod.splits)
  have targets5: "system_replication_targets s5 = {}"
    by (auto simp: system_replication_targets_def s5_simps T2_fields routing1)
  have unavailable5: "system_unavailable_in_sync s5 = {}"
    by (auto simp: system_unavailable_in_sync_def s5_simps T2_fields routing1)
  define op6 where
    "op6 = mark_primary_applied {} {} (sampled_replication_operation (pes_msu (sys_primary s5)))"
  define s6 where "s6 =
    s5\<lparr>sys_replications :=
          (sys_replications s5)(w \<mapsto>
            mark_primary_applied (system_replication_targets s5)
              (system_unavailable_in_sync s5)
              (sampled_replication_operation (pes_msu (sys_primary s5))))\<rparr>"
  have "system_step s5 s6"
    unfolding s6_def
    by (rule sys_mark_primary_applied) (simp_all add: acc5 s5_simps)
  with r5 have r6: "system_reachable s6"
    by (rule document_write_system.reachable_step)
  have op6_s6: "sys_replications s6 w = Some op6"
    by (simp add: s6_def op6_def targets5 unavailable5)
  have ack_op6: "replication_may_ack op6"
    by (simp add: op6_def mark_primary_applied_may_ack_iff replication_operation_initial_def)
  have s6_simps:
    "sys_tracker s6 = T2" "sys_routing s6 = sys_routing s2"
    "sys_permits s6 = operation_permits_initial\<lparr>op_active := 1\<rparr>"
    "sys_primary_after_writes s6 = Map.empty" "sys_durability s6 = Durability_async"
    "sys_accepted_writes s6 = {w}" "sys_acked_writes s6 = {}"
    "sys_retired_allocations s6 = {}" "sys_primary_aid s6 = Some p"
    "sys_terms s6 = primary_terms_initial t" "sys_promotion s6 = None"
    "sys_relocation s6 = None" "sys_primary s6 = eng"
    "sys_used_allocations s6 = {p}" "sys_peer_allocations s6 = {}"
    "sys_recoveries s6 = Map.empty" "sys_crashed_copies s6 = {}"
    by (simp_all add: s6_def s5_simps acc5 prim5)
  have ack6: "system_ack_ok s6 w"
    using ack_op6 by (simp add: system_ack_ok_def op6_s6 s6_simps pol)
  define s7 where "s7 = s6\<lparr>sys_acked_writes := insert w (sys_acked_writes s6),
                              sys_ack_history := insert w (sys_ack_history s6)\<rparr>"
  have "system_step s6 s7"
    unfolding s7_def by (rule sys_ack_write[OF ack6])
  with r6 have r7: "system_reachable s7"
    by (rule document_write_system.reachable_step)
  define s8 where "s8 = s7\<lparr>sys_permits := operation_permits_initial\<rparr>"
  have st8: "system_step s7 s8"
    unfolding s8_def
    by (rule sys_permits_release)
       (simp add: s7_def s6_simps release_permit_def operation_permits_initial_def)
  from r7 st8 have r8: "system_reachable s8"
    by (rule document_write_system.reachable_step)
  have s8_simps:
    "sys_tracker s8 = T2" "sys_routing s8 = sys_routing s2"
    "sys_permits s8 = operation_permits_initial"
    "sys_primary_after_writes s8 = Map.empty"
    "sys_accepted_writes s8 = {w}" "w \<in> sys_acked_writes s8"
    "sys_retired_allocations s8 = {}" "sys_primary_aid s8 = Some p"
    "sys_terms s8 = primary_terms_initial t" "sys_promotion s8 = None"
    "sys_relocation s8 = None" "sys_primary s8 = eng"
    "sys_replications s8 w = Some op6"
    "sys_used_allocations s8 = {p}" "sys_peer_allocations s8 = {}"
    "sys_recoveries s8 = Map.empty" "sys_crashed_copies s8 = {}"
    by (simp_all add: s8_def s7_def s6_simps op6_s6)
  text \<open>The master starts relocating \<open>p\<close> to \<open>q\<close>, and \<open>q\<close> recovers from \<open>p\<close>.\<close>
  define s9 where "s9 =
    s8\<lparr>sys_routing := start_primary_relocation q (sys_routing s8),
        sys_used_allocations := insert q (sys_used_allocations s8),
        sys_peer_allocations := insert q (sys_peer_allocations s8)\<rparr>"
  have st9: "system_step s8 s9"
    unfolding s9_def
    by (rule sys_master_start_relocation[where source = p])
       (simp_all add: s8_simps routing1 pq[symmetric])
  from r8 st9 have r9: "system_reachable s9"
    by (rule document_write_system.reachable_step)
  have routing9: "srv_primary (sys_routing s9) = Some p"
    "srv_assigned (sys_routing s9) = {p, q}" "srv_serving (sys_routing s9) = {p}"
    "srv_relocation_target (sys_routing s9) = Some q"
    "srv_primary_term (sys_routing s9) = t" "srv_failed (sys_routing s9) = {}"
    "rt_in_sync (srv_tracker (sys_routing s9)) = {p}"
    by (simp_all add: s9_def s8_simps routing1 start_primary_relocation_def insert_commute)
  have s9_simps: "sys_tracker s9 = T2" "sys_permits s9 = operation_permits_initial"
    "sys_primary_after_writes s9 = Map.empty" "sys_accepted_writes s9 = {w}" "w \<in> sys_acked_writes s9"
    "sys_retired_allocations s9 = {}" "sys_primary_aid s9 = Some p"
    "sys_terms s9 = primary_terms_initial t" "sys_promotion s9 = None"
    "sys_relocation s9 = None" "sys_primary s9 = eng" "sys_replications s9 w = Some op6"
    "sys_recoveries s9 = Map.empty" "sys_crashed_copies s9 = {}"
    by (simp_all add: s9_def s8_simps)
  have init9: "system_initializing_copies s9 = {q}"
    using pq by (auto simp: system_initializing_copies_def routing9)
  have ok9: "tracker_gcp_ok T2"
    using system_reachable_guarantee[OF r9]
    by (simp add: system_guarantee_holds_def system_gcp_ok_def s9_simps)
  have "no_ops_performed \<in> assigned_in_sync_checkpoints T2"
    using T2_fields
    by (auto simp: assigned_in_sync_checkpoints_def unassigned_seq_no_def no_ops_performed_def)
  with ok9 have gcp9: "rt_global_checkpoint T2 \<le> no_ops_performed"
    by (simp add: tracker_gcp_ok_def)
  text \<open>\<open>p\<close> applies that routing and learns about \<open>q\<close>.\<close>
  have "\<exists>T. update_from_master 1 {p} {q} T2 = Some T"
    using pq pq[symmetric]
    by (simp add: update_from_master_def T2_fields master_in_sync_ids_locally_known_def
                  remove_unknown_allocations_def known_allocation_ids_def Let_def)
  then obtain T9 where T9: "update_from_master 1 {p} {q} T2 = Some T9" by blast
  have T9_fields: "rt_in_sync T9 = {p}" "rt_tracked T9 = {p}"
    "rt_local_checkpoints T9 p = Some no_ops_performed"
    "rt_local_checkpoints T9 q = Some unassigned_seq_no"
    "rt_global_checkpoint T9 = rt_global_checkpoint T2" "rt_pending_in_sync T9 = {}"
    "rt_primary_mode T9" "\<not> rt_handoff_in_progress T9" "\<not> rt_relocated T9"
    using T9 pq pq[symmetric]
    by (auto simp: update_from_master_def T2_fields master_in_sync_ids_locally_known_def
                   remove_unknown_allocations_def known_allocation_ids_def
                   add_initializing_ids_primary_def Let_def)
  define s9u where "s9u = s9\<lparr>sys_tracker := T9\<rparr>"
  have st9u: "system_step s9 s9u"
    unfolding s9u_def
  proof (rule sys_tracker_update_from_master[where version = 1])
    show "update_from_master 1 (rt_in_sync (srv_tracker (sys_routing s9)))
            (system_initializing_copies s9) (sys_tracker s9) = Some T9"
      using T9 by (simp add: routing9 init9 s9_simps)
  qed
  from r9 st9u have r9u: "system_reachable s9u"
    by (rule document_write_system.reachable_step)
  text \<open>\<open>q\<close> starts recovering from \<open>p\<close>, as the target of a primary relocation.\<close>
  define rq0 where
    "rq0 = peer_recovery_initial p (srv_relocation_target (sys_routing s9u) = Some q)"
  have rq0_fields: "prc_phase rq0 = Recovery_started" "\<not> prc_failed rq0"
    "prc_source rq0 = p" "prc_primary_relocation rq0"
    by (simp_all add: rq0_def s9u_def routing9)
  define s9s where "s9s = s9u\<lparr>sys_recoveries := (sys_recoveries s9u)(q \<mapsto> rq0)\<rparr>"
  have st9s: "system_step s9u s9s"
    unfolding s9s_def rq0_def
    by (rule sys_recovery_start)
       (simp_all add: s9u_def s9_simps routing9 T9_fields pq[symmetric] permit_available_def
                      operation_permits_initial_def primary_terms_initial_def)
  from r9u st9s have r9s: "system_reachable s9s"
    by (rule document_write_system.reachable_step)
  have s9s_simps: "sys_tracker s9s = T9" "sys_routing s9s = sys_routing s9"
    "sys_recoveries s9s q = Some rq0" "sys_retired_allocations s9s = {}"
    "sys_primary_aid s9s = Some p" "sys_permits s9s = operation_permits_initial"
    "sys_primary s9s = eng" "sys_crashed_copies s9s = {}"
    by (simp_all add: s9s_def s9u_def s9_simps)
  define T9c where "T9c = T9\<lparr>rt_tracked := insert q (rt_tracked T9)\<rparr>"
  have it9: "initiate_tracking q (sys_tracker s9s) = Some T9c"
    by (simp add: initiate_tracking_def T9c_def s9s_simps T9_fields)
  define rq1 where "rq1 = rq0\<lparr>prc_phase := Recovery_tracked\<rparr>"
  define s9t where "s9t =
    s9s\<lparr>sys_tracker := T9c,
         sys_replicas := (sys_replicas s9s)(q :=
           replica_engine_of_primary (sys_primary s9s) (rt_global_checkpoint (sys_tracker s9s))
             (res_translog (sys_replicas s9s q))),
         sys_stores := (sys_stores s9s)(q :=
           (primary_commit (sys_primary s9s))\<lparr>
             db_translog := translog_durable (res_translog (sys_replicas s9s q))\<rparr>),
         sys_recoveries := (sys_recoveries s9s)(q \<mapsto> rq0\<lparr>prc_phase := Recovery_tracked\<rparr>),
         sys_own_stores := sys_own_stores s9s - {q},
         sys_line_copies := insert q (sys_line_copies s9s)\<rparr>"
  have st9t: "system_step s9s s9t"
    unfolding s9t_def
    by (rule sys_recovery_initiate_tracking[OF _ _ _ _ _ _ _ it9])
       (simp_all add: s9s_simps rq0_fields permit_available_def operation_permits_initial_def)
  from r9s st9t have r9t: "system_reachable s9t"
    by (rule document_write_system.reachable_step)
  text \<open>\<open>q\<close>'s engine starts from \<open>p\<close>'s and has processed seqno 0, so no wait.\<close>
  have eng_cp: "lcp_processed_checkpoint (pes_lcp eng) = 0"
    using lcp_mark_next_empty_pending(1)[of "lcp_initial\<lparr>lcp_max_seq_no := 0\<rparr>" 0]
    by (simp add: eng_def apply_primary_accept_lcp primary_engine_initial_def lcp_initial_def
                  no_ops_performed_def)
  have "\<exists>T. begin_mark_allocation_in_sync q 0 T9c = Some (T, False)"
    using gcp9 pq pq[symmetric]
    by (simp add: begin_mark_allocation_in_sync_def may_mutate_primary_checkpoints_def
                  T9c_def T9_fields update_local_checkpoint_def no_ops_performed_def Let_def)
  then obtain T10 where T10: "begin_mark_allocation_in_sync q 0 T9c = Some (T10, False)"
    by blast
  have T10_fields: "rt_in_sync T10 = {p, q}" "rt_primary_mode T10"
    "\<not> rt_handoff_in_progress T10" "rt_pending_in_sync T10 = {}"
    "rt_local_checkpoints T10 q = Some 0"
    using T10 gcp9 pq pq[symmetric]
    by (auto simp: begin_mark_allocation_in_sync_def may_mutate_primary_checkpoints_def
                   T9c_def T9_fields update_local_checkpoint_def add_in_sync_def
                   clear_pending_in_sync_def advance_global_checkpoint_def
                   no_ops_performed_def Let_def
             split: if_splits)
  define rq2 where "rq2 = rq1\<lparr>prc_phase := Recovery_marking\<rparr>"
  define s10m where "s10m =
    s9t\<lparr>sys_tracker := T10,
         sys_recoveries := (sys_recoveries s9t)(q \<mapsto> rq1\<lparr>prc_phase := Recovery_marking\<rparr>)\<rparr>"
  have st10m: "system_step s9t s10m"
    unfolding s10m_def
    by (rule sys_recovery_mark_in_sync[where waiting = False])
       (simp_all add: s9t_def s9s_simps rq1_def rq0_fields permit_available_def
                      operation_permits_initial_def replica_engine_of_primary_def eng_cp T10)
  from r9t st10m have r10m: "system_reachable s10m"
    by (rule document_write_system.reachable_step)
  define rq3 where "rq3 = rq2\<lparr>prc_phase := Recovery_finalized\<rparr>"
  define s10 where "s10 =
    s10m\<lparr>sys_recoveries := (sys_recoveries s10m)(q \<mapsto> rq2\<lparr>prc_phase := Recovery_finalized\<rparr>)\<rparr>"
  have st10: "system_step s10m s10"
    unfolding s10_def
    by (rule sys_recovery_finalize)
       (simp_all add: s10m_def s9t_def s9s_simps rq2_def rq1_def rq0_fields T10_fields)
  from r10m st10 have r10: "system_reachable s10"
    by (rule document_write_system.reachable_step)
  have s10_simps: "sys_tracker s10 = T10" "sys_routing s10 = sys_routing s9"
    "sys_permits s10 = operation_permits_initial" "sys_primary_after_writes s10 = Map.empty"
    "sys_accepted_writes s10 = {w}" "w \<in> sys_acked_writes s10"
    "sys_primary_aid s10 = Some p" "sys_terms s10 = primary_terms_initial t"
    "sys_promotion s10 = None" "sys_relocation s10 = None" "sys_primary s10 = eng"
    "sys_replications s10 w = Some op6" "sys_recoveries s10 q = Some rq3"
    "sys_crashed_copies s10 = {}"
    by (simp_all add: s10_def s10m_def s9t_def s9s_def s9u_def s9_simps rq3_def)
  have rq3_fields: "prc_phase rq3 = Recovery_finalized" "\<not> prc_failed rq3"
    "prc_source rq3 = p" "prc_primary_relocation rq3"
    by (simp_all add: rq3_def rq2_def rq1_def rq0_fields)
  text \<open>\<open>p\<close> blocks and drains its permits, then starts the handoff.\<close>
  define rel0 where "rel0 = relocation_initial q"
  define s11 where "s11 =
    s10\<lparr>sys_permits := operation_permits_initial\<lparr>op_queued_blocks := 1\<rparr>,
         sys_relocation := Some rel0\<rparr>"
  have st11: "system_step s10 s11"
    unfolding s11_def rel0_def
    by (rule sys_relocation_block_operations[where source = p and rr = rq3])
       (simp_all add: s10_simps routing9 T10_fields rq3_fields begin_block_operations_def
                      operation_permits_initial_def)
  from r10 st11 have r11: "system_reachable s11"
    by (rule document_write_system.reachable_step)
  have fin11: "system_writes_finished s11"
    using ack_op6
    by (simp add: system_writes_finished_def s11_def s10_simps replication_may_ack_def)
  define rel1 where "rel1 = rel0\<lparr>rel_phase := Relocation_drained\<rparr>"
  define s12 where "s12 =
    s11\<lparr>sys_permits :=
           operation_permits_initial\<lparr>op_queued_blocks := 1, op_block_held := True\<rparr>,
         sys_relocation := Some rel1\<rparr>"
  have st12: "system_step s11 s12"
    unfolding s12_def rel1_def
    by (rule sys_relocation_drain[OF _ _ _ fin11])
       (simp_all add: s11_def acquire_block_when_drained_def operation_permits_initial_def
                      rel0_def)
  from r11 st12 have r12: "system_reachable s12"
    by (rule document_write_system.reachable_step)
  have "\<exists>T. start_relocation_handoff T10 = Some T"
    using T10_fields by (simp add: start_relocation_handoff_def)
  then obtain T13 where T13: "start_relocation_handoff T10 = Some T13" by blast
  have T13_fields: "rt_in_sync T13 = {p, q}"
    using T13 T10_fields by (auto simp: start_relocation_handoff_def split: if_splits)
  define rel2 where "rel2 = rel1\<lparr>rel_phase := Relocation_handoff_started\<rparr>"
  define s13 where "s13 = s12\<lparr>sys_tracker := T13, sys_relocation := Some rel2\<rparr>"
  have st13: "system_step s12 s13"
    unfolding s13_def rel2_def
    by (rule sys_relocation_start_handoff[where source = p])
       (simp_all add: s12_def s11_def s10_simps routing9 rel1_def rel0_def T10_fields T13
                      system_resync_in_progress_def)
  from r12 st13 have r13: "system_reachable s13"
    by (rule document_write_system.reachable_step)
  text \<open>
    \<open>p\<close> hands over to \<open>q\<close>, \<open>q\<close>'s recovery completes, and the master completes
    the relocation.
  \<close>
  have rel2_target: "rel_target rel2 = q" by (simp add: rel2_def rel1_def rel0_def)
  have "system_step s13 (system_complete_relocation_handoff p (rel_target rel2) s13)"
    by (rule sys_relocation_complete_handoff)
       (simp_all add: s13_def rel2_def s12_def s11_def s10_simps)
  then have st14h: "system_step s13 (system_complete_relocation_handoff p q s13)"
    by (simp add: rel2_target)
  define s14h where "s14h = system_complete_relocation_handoff p q s13"
  from r13 st14h have r14h: "system_reachable s14h"
    unfolding s14h_def by (rule document_write_system.reachable_step)
  define rq4 where "rq4 = rq3\<lparr>prc_phase := Recovery_done\<rparr>"
  define s14 where "s14 =
    s14h\<lparr>sys_recoveries := (sys_recoveries s14h)(q \<mapsto> rq3\<lparr>prc_phase := Recovery_done\<rparr>)\<rparr>"
  have st14: "system_step s14h s14"
    unfolding s14_def
    by (rule sys_recovery_done)
       (simp_all add: s14h_def system_complete_relocation_handoff_def s13_def s12_def s11_def
                      s10_simps rq3_fields)
  from r14h st14 have r14: "system_reachable s14"
    by (rule document_write_system.reachable_step)
  have s14_simps: "sys_primary_aid s14 = Some q"
    "sys_tracker s14 = activate_with_primary_context T13"
    "sys_routing s14 = sys_routing s9" "sys_permits s14 = operation_permits_initial"
    "sys_relocation s14 = None" "sys_held_doc_ids s14 = {}" "sys_primary s14 = eng"
    "sys_terms s14 = primary_terms_initial t" "w \<in> sys_acked_writes s14"
    "res_lcp (sys_replicas s14 p) = pes_lcp eng"
    "sys_accepted_writes s14 = {w}" "sys_recoveries s14 q = Some rq4"
    by (simp_all add: s14_def s14h_def system_complete_relocation_handoff_def s13_def s12_def
                      s11_def s10_simps rq4_def replica_engine_of_primary_def)
  define s15 where "s15 = s14\<lparr>sys_routing := complete_primary_relocation (sys_routing s14)\<rparr>"
  have st15: "system_step s14 s15"
    unfolding s15_def
    by (rule sys_master_complete_relocation[where target = q and rr = rq4])
       (simp_all add: s14_simps routing9 rq4_def)
  from r14 st15 have r15: "system_reachable s15"
    by (rule document_write_system.reachable_step)
  have routing15: "srv_primary (sys_routing s15) = Some q"
    "srv_assigned (sys_routing s15) = {q}"
    "srv_relocation_target (sys_routing s15) = None"
    "srv_primary_term (sys_routing s15) = t"
    using complete_primary_relocation_fields[OF routing9(1) routing9(4)] routing9 pq
    by (auto simp: s15_def s14_simps)
  from st8 have "system_step\<^sup>*\<^sup>* s7 s8" by (rule r_into_rtranclp)
  then have "system_step\<^sup>*\<^sup>* s7 s9" using st9 by (rule rtranclp.rtrancl_into_rtrancl)
  then have "system_step\<^sup>*\<^sup>* s7 s9u" using st9u by (rule rtranclp.rtrancl_into_rtrancl)
  then have "system_step\<^sup>*\<^sup>* s7 s9s" using st9s by (rule rtranclp.rtrancl_into_rtrancl)
  then have "system_step\<^sup>*\<^sup>* s7 s9t" using st9t by (rule rtranclp.rtrancl_into_rtrancl)
  then have "system_step\<^sup>*\<^sup>* s7 s10m" using st10m by (rule rtranclp.rtrancl_into_rtrancl)
  then have "system_step\<^sup>*\<^sup>* s7 s10" using st10 by (rule rtranclp.rtrancl_into_rtrancl)
  then have "system_step\<^sup>*\<^sup>* s7 s11" using st11 by (rule rtranclp.rtrancl_into_rtrancl)
  then have "system_step\<^sup>*\<^sup>* s7 s12" using st12 by (rule rtranclp.rtrancl_into_rtrancl)
  then have "system_step\<^sup>*\<^sup>* s7 s13" using st13 by (rule rtranclp.rtrancl_into_rtrancl)
  then have "system_step\<^sup>*\<^sup>* s7 s14h"
    using st14h unfolding s14h_def by (rule rtranclp.rtrancl_into_rtrancl)
  then have "system_step\<^sup>*\<^sup>* s7 s14" using st14 by (rule rtranclp.rtrancl_into_rtrancl)
  then have steps: "system_step\<^sup>*\<^sup>* s7 s15" using st15 by (rule rtranclp.rtrancl_into_rtrancl)
  have proc: "lcp_has_processed (pes_lcp eng) 0"
    using apply_primary_accept_processed(1)[of req t primary_engine_initial]
    by (simp add: eng_def max0)
  have get_eng: "primary_realtime_get eng d = Realtime_from_internal c"
    using apply_primary_accept_realtime_get_self[OF fresh, of t]
    by (simp add: eng_def req_fields)
  show "\<exists>s_ack w st. system_reachable s_ack \<and> w \<in> sys_acked_writes s_ack
          \<and> wr_id w = d \<and> wr_content w = c \<and> wr_seq_no w = 0 \<and> wr_term w = t
          \<and> system_step\<^sup>*\<^sup>* s_ack st
          \<and> srv_primary (sys_routing st) = Some q \<and> sys_primary_aid st = Some q
          \<and> p \<notin> srv_assigned (sys_routing st)
          \<and> srv_relocation_target (sys_routing st) = None \<and> sys_relocation st = None
          \<and> srv_primary_term (sys_routing st) = t \<and> pts_operation (sys_terms st) = t
          \<and> w \<in> sys_acked_writes st \<and> copy_has_processed st p w
          \<and> rt_primary_mode (sys_tracker st) \<and> q \<in> rt_in_sync (sys_tracker st)
          \<and> system_realtime_get st d = Realtime_from_internal c"
  proof (intro exI conjI)
    show "system_reachable s7" by (rule r7)
    show "w \<in> sys_acked_writes s7" by (simp add: s7_def)
    show "wr_id w = d" by (simp add: w_def write_receipt_of_def req_fields)
    show "wr_content w = c" by (simp add: w_def write_receipt_of_def req_fields)
    show "wr_seq_no w = 0" by (simp add: w_def write_receipt_of_def)
    show "wr_term w = t" by (simp add: w_def write_receipt_of_def)
    show "system_step\<^sup>*\<^sup>* s7 s15" by (rule steps)
    show "srv_primary (sys_routing s15) = Some q" by (rule routing15(1))
    show "sys_primary_aid s15 = Some q" by (simp add: s15_def s14_simps)
    show "p \<notin> srv_assigned (sys_routing s15)" using pq by (simp add: routing15)
    show "srv_relocation_target (sys_routing s15) = None" by (rule routing15(3))
    show "sys_relocation s15 = None" by (simp add: s15_def s14_simps)
    show "srv_primary_term (sys_routing s15) = t" by (rule routing15(4))
    show "pts_operation (sys_terms s15) = t"
      by (simp add: s15_def s14_simps primary_terms_initial_def)
    show "w \<in> sys_acked_writes s15" by (simp add: s15_def s14_simps)
    show "copy_has_processed s15 p w"
      using proc
      by (simp add: copy_has_processed_def s15_def s14_simps replica_engine_of_primary_def
                    w_def write_receipt_of_def)
    show "rt_primary_mode (sys_tracker s15)" by (simp add: s15_def s14_simps)
    show "q \<in> rt_in_sync (sys_tracker s15)" by (simp add: s15_def s14_simps T13_fields)
    show "system_realtime_get s15 d = Realtime_from_internal c"
      by (simp add: system_realtime_get_def s15_def s14_simps get_eng)
  qed
  show "\<exists>st rel. system_reachable st \<and> sys_relocation st = Some rel
          \<and> rel_phase rel = Relocation_drained"
  proof (intro exI conjI)
    show "system_reachable s12" by (rule r12)
    show "sys_relocation s12 = Some rel1" by (simp add: s12_def)
    show "rel_phase rel1 = Relocation_drained" by (simp add: rel1_def)
  qed
  show "\<exists>st rel. system_reachable st \<and> sys_relocation st = Some rel
          \<and> rel_phase rel = Relocation_handoff_started"
  proof (intro exI conjI)
    show "system_reachable s13" by (rule r13)
    show "sys_relocation s13 = Some rel2" by (simp add: s13_def)
    show "rel_phase rel2 = Relocation_handoff_started" by (simp add: rel2_def)
  qed
  text \<open>\<open>q\<close> accepts a write conditional on \<open>w\<close>'s seqno and term.\<close>
  define s16 where "s16 = s15\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s15)\<rparr>"
  have "system_step s15 s16"
    unfolding s16_def
    by (rule sys_acquire_doc_lock) (simp add: s15_def s14_simps holds_doc_id_lock_def)
  with r15 have r16: "system_reachable s16"
    by (rule document_write_system.reachable_step)
  define s17 where "s17 =
    s16\<lparr>sys_permits := (sys_permits s16)\<lparr>op_active := op_active (sys_permits s16) + 1\<rparr>\<rparr>"
  have "system_step s16 s17"
    unfolding s17_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s16_def s15_def s14_simps operation_permits_initial_def
                      try_acquire_permit_def)
  with r16 have r17: "system_reachable s17"
    by (rule document_write_system.reachable_step)
  have s17_simps:
    "sys_primary s17 = eng" "sys_terms s17 = primary_terms_initial t"
    "sys_held_doc_ids s17 = {d}" "op_active (sys_permits s17) = 1"
    "sys_primary_aid s17 = Some q" "sys_routing s17 = sys_routing s15"
    by (simp_all add: s17_def s16_def s15_def s14_simps operation_permits_initial_def)
  define req2 where "req2 =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = Some 0,
     pwr_if_primary_term = Some t,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c2, pwr_refresh_policy = Refresh_none\<rparr>"
  have fresh2: "primary_append_only_fresh req2 (sys_primary s17)"
    by (simp add: primary_append_only_fresh_def req2_def primary_auto_id_step_def
                  plan_auto_id_index_mode_def can_optimize_add_document_def
                  has_auto_generated_id_def)
  define s18 where "s18 = system_apply_primary_write req2 t s17"
  have "system_step s17 s18"
    unfolding s18_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s17) (pwr_id req2)"
      by (simp add: s17_simps req2_def holds_doc_id_lock_def)
    show "op_active (sys_permits s17) > 0"
      by (simp add: s17_simps)
    show "rt_primary_mode (sys_tracker s17)"
      by (simp add: s17_def s16_def s15_def s14_simps)
    show "t = pts_operation (sys_terms s17)"
      by (simp add: s17_simps primary_terms_initial_def)
    show "primary_append_only_fresh req2 (sys_primary s17)"
      by (rule fresh2)
  qed
  with r17 have r18: "system_reachable s18"
    by (rule document_write_system.reachable_step)
  have cur2: "primary_current_version (sys_primary s17) d =
                Some (Index_version 0 t (wr_version w))"
  proof -
    have "fst (primary_auto_id_step req (pes_auto_id primary_engine_initial)) =
            Some Lucene_add_document
          \<longrightarrow> lvm_get (pes_version_map primary_engine_initial) (pwr_id req) = None"
      using fresh by (simp add: primary_append_only_fresh_def)
    from primary_accept_current_version[OF this, of t]
    show ?thesis
      by (simp add: s17_simps eng_def w_def write_receipt_of_def req_fields max0)
  qed
  have ok2: "primary_write_ok (sys_primary s17) req2"
    using cur2
    by (simp add: primary_write_ok_def req2_def primary_occ_ok_def primary_if_seq_ok_def
                  primary_version_ok_def is_version_conflict_for_writes_def
                  current_not_found_or_deleted_def current_seq_no_def
                  current_primary_term_def is_delete_version_def)
  have max17: "lcp_max_seq_no (pes_lcp (sys_primary s17)) = 0"
    using apply_primary_accept_max_seq_no[of req t primary_engine_initial]
    by (simp add: s17_simps eng_def max0)
  define w2 where
    "w2 = write_receipt_of req2 t 1 (primary_assigned_version req2 (sys_primary s17))"
  have acc18: "w2 \<in> sys_accepted_writes s18"
    using system_apply_primary_write_accept(2)[OF ok2, of t] max17
    by (simp add: s18_def w2_def)
  have s18_simps: "sys_primary_aid s18 = Some q"
    "sys_terms s18 = primary_terms_initial t" "sys_routing s18 = sys_routing s15"
    by (simp_all add: s18_def s17_simps system_apply_primary_write_def Let_def
               split: prod.splits)
  have get18: "system_realtime_get s18 d = Realtime_from_internal c2"
  proof -
    have "sys_primary s18 = snd (apply_primary_accept req2 t (sys_primary s17))"
      unfolding s18_def by (rule system_apply_primary_write_accept(1)[OF ok2])
    then have "system_realtime_get s18 d =
                 primary_realtime_get (snd (apply_primary_accept req2 t (sys_primary s17)))
                   (pwr_id req2)"
      by (simp add: system_realtime_get_def req2_def)
    also have "\<dots> = Realtime_from_internal c2"
      using apply_primary_accept_realtime_get_self[OF fresh2, of t]
      by (simp add: req2_def)
    finally show ?thesis .
  qed
  show "\<exists>st req w2. system_reachable st
          \<and> srv_primary (sys_routing st) = Some q \<and> sys_primary_aid st = Some q
          \<and> pts_operation (sys_terms st) = t
          \<and> pwr_id req = d \<and> pwr_content req = c2
          \<and> pwr_if_seq_no req = Some 0 \<and> pwr_if_primary_term req = Some t
          \<and> w2 \<in> sys_accepted_writes st
          \<and> w2 = write_receipt_of req t 1 (wr_version w2)
          \<and> system_realtime_get st d = Realtime_from_internal c2"
  proof (intro exI conjI)
    show "system_reachable s18" by (rule r18)
    show "srv_primary (sys_routing s18) = Some q" by (simp add: s18_simps routing15)
    show "sys_primary_aid s18 = Some q" by (simp add: s18_simps)
    show "pts_operation (sys_terms s18) = t"
      by (simp add: s18_simps primary_terms_initial_def)
    show "pwr_id req2 = d" by (simp add: req2_def)
    show "pwr_content req2 = c2" by (simp add: req2_def)
    show "pwr_if_seq_no req2 = Some 0" by (simp add: req2_def)
    show "pwr_if_primary_term req2 = Some t" by (simp add: req2_def)
    show "w2 \<in> sys_accepted_writes s18" by (rule acc18)
    show "w2 = write_receipt_of req2 t 1 (wr_version w2)"
      by (simp add: w2_def write_receipt_of_def)
    show "system_realtime_get s18 d = Realtime_from_internal c2" by (rule get18)
  qed
  show "\<exists>st w rr. system_reachable st \<and> w \<in> sys_acked_writes st
          \<and> wr_id w = d \<and> wr_seq_no w = 0
          \<and> q \<in> sys_peer_allocations st
          \<and> sys_recoveries st q = Some rr \<and> prc_phase rr = Recovery_tracked
          \<and> q \<in> system_replication_targets st \<and> q \<notin> rt_in_sync (sys_tracker st)
          \<and> copy_has_processed st q w"
  proof (intro exI conjI)
    show "system_reachable s9t" by (rule r9t)
    show "w \<in> sys_acked_writes s9t" by (simp add: s9t_def s9s_def s9u_def s9_simps)
    show "wr_id w = d" by (simp add: w_def write_receipt_of_def req_fields)
    show "wr_seq_no w = 0" by (simp add: w_def write_receipt_of_def)
    show "q \<in> sys_peer_allocations s9t" by (simp add: s9t_def s9s_def s9u_def s9_def)
    show "sys_recoveries s9t q = Some rq1" by (simp add: s9t_def rq1_def)
    show "prc_phase rq1 = Recovery_tracked" by (simp add: rq1_def)
    show "q \<in> system_replication_targets s9t"
      using pq pq[symmetric]
      by (simp add: system_replication_targets_def s9t_def s9s_simps T9c_def T9_fields
                    routing9)
    show "q \<notin> rt_in_sync (sys_tracker s9t)"
      using pq pq[symmetric] by (simp add: s9t_def T9c_def T9_fields)
    show "copy_has_processed s9t q w"
      using proc
      by (simp add: copy_has_processed_def s9t_def s9s_simps replica_engine_of_primary_def
                    w_def write_receipt_of_def)
  qed
qed

text \<open>
  Non-vacuity of the M100 replica translog and after-write action
  (FIDELITY_GAPS A5). With two copies \<open>p\<close> and \<open>r\<close> and translog durability
  REQUEST, \<open>p\<close> indexes \<open>d\<close> and \<open>r\<close> applies the write, appending it to its own
  translog. \<open>r\<close>'s after-write action must then sync that translog before
  \<open>r\<close> may answer, so the write cannot be acked. Once \<open>r\<close> has synced, it
  answers; the primary's own after-write action finishes and the write is
  acked, with \<open>r\<close> holding it at a synced location of its translog.
\<close>

lemma a5_replica_durability_witness:
  fixes d :: document_id and c :: document_content
    and orig :: operation_origin and p r :: allocation_id
  assumes pr: "p \<noteq> r"
  shows "\<exists>st w awa. system_reachable st \<and> sys_durability st = Durability_request
           \<and> sys_replica_after_writes st r w = Some awa \<and> awa_sync_pending awa
           \<and> \<not> after_write_may_respond awa \<and> \<not> system_ack_ok st w"
    and "\<exists>st w rop awa awa'. system_reachable st \<and> sys_durability st = Durability_request
           \<and> w \<in> sys_acked_writes st
           \<and> sys_replications st w = Some rop \<and> rop_targets rop = {r}
           \<and> rop_copies rop r = Some Copy_replicated
           \<and> replica_holds_durably (sys_replicas st r) (replica_op_of_receipt w)
           \<and> r \<in> rt_in_sync (srv_tracker (sys_routing st)) \<and> sys_primary_aid st \<noteq> Some r
           \<and> r \<notin> sys_crashed_copies st
           \<and> sys_replica_after_writes st r w = Some awa
           \<and> awa_durability awa = Durability_request
           \<and> sys_primary_aid st = Some p
           \<and> sys_primary_after_writes st w = Some awa'
           \<and> awa_durability awa' = Durability_request"
    and "\<exists>st w rop awa. system_reachable st \<and> sys_durability st = Durability_request
           \<and> sys_replications st w = Some rop \<and> replication_may_ack rop
           \<and> sys_primary_after_writes st w = Some awa
           \<and> awa_durability awa = Durability_request \<and> awa_sync_pending awa
           \<and> \<not> system_ack_ok st w"
proof -
  define t :: primary_term where "t = 1"
  have t: "0 < t" by (simp add: t_def)
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c, pwr_refresh_policy = Refresh_none\<rparr>"
  define w where
    "w = write_receipt_of req t 0 (primary_assigned_version req primary_engine_initial)"
  have pol: "wr_refresh_policy w = Refresh_none"
    by (simp add: w_def write_receipt_of_def req_def)
  obtain s4 where r4: "system_reachable s4" and tc4: "two_copy_state p r t s4"
    using a4_recovery_witness(3)[OF pr t] by blast
  note s4_facts = tc4[unfolded two_copy_state_def]
  text \<open>Writes now wait for the translog sync (\<open>index.translog.durability: request\<close>).\<close>
  define s4d where "s4d = s4\<lparr>sys_durability := Durability_request\<rparr>"
  have "system_step s4 s4d"
    unfolding s4d_def by (rule sys_set_durability)
  with r4 have r4d: "system_reachable s4d"
    by (rule document_write_system.reachable_step)
  define s5 where "s5 = s4d\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s4d)\<rparr>"
  have "system_step s4d s5"
    unfolding s5_def
    by (rule sys_acquire_doc_lock) (simp add: s4d_def s4_facts holds_doc_id_lock_def)
  with r4d have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  define s6 where "s6 =
    s5\<lparr>sys_permits := (sys_permits s5)\<lparr>op_active := op_active (sys_permits s5) + 1\<rparr>\<rparr>"
  have "system_step s5 s6"
    unfolding s6_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s5_def s4d_def s4_facts operation_permits_initial_def
                      try_acquire_permit_def)
  with r5 have r6: "system_reachable s6"
    by (rule document_write_system.reachable_step)
  have s6_simps:
    "sys_held_doc_ids s6 = {d}" "op_active (sys_permits s6) = 1"
    "sys_terms s6 = primary_terms_initial t" "sys_primary s6 = primary_engine_initial"
    "sys_replications s6 = Map.empty" "sys_tracker s6 = sys_tracker s4"
    "sys_replicas s6 = (\<lambda>aid. replica_engine_initial)"
    "sys_routing s6 = sys_routing s4"
    "sys_primary_after_writes s6 = Map.empty" "sys_durability s6 = Durability_request"
    "sys_accepted_writes s6 = {}" "sys_acked_writes s6 = {}"
    "sys_retired_allocations s6 = {}" "sys_primary_aid s6 = Some p"
    "sys_crashed_copies s6 = {}"
    by (simp_all add: s6_def s5_def s4d_def s4_facts operation_permits_initial_def)
  define s7 where "s7 = system_apply_primary_write req t s6"
  have "system_step s6 s7"
    unfolding s7_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s6) (pwr_id req)"
      by (simp add: s6_simps req_def holds_doc_id_lock_def)
    show "op_active (sys_permits s6) > 0"
      by (simp add: s6_simps)
    show "rt_primary_mode (sys_tracker s6)"
      by (simp add: s6_simps s4_facts)
    show "t = pts_operation (sys_terms s6)"
      by (simp add: s6_simps primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s6)"
      by (simp add: s6_simps primary_append_only_fresh_def req_def primary_auto_id_step_def
                    plan_auto_id_index_mode_def can_optimize_add_document_def
                    has_auto_generated_id_def)
  qed
  with r6 have r7: "system_reachable s7"
    by (rule document_write_system.reachable_step)
  have occ: "primary_write_ok (sys_primary s6) req"
    by (simp add: s6_simps req_def primary_write_ok_def primary_occ_ok_def
                  primary_if_seq_ok_def primary_version_ok_def
                  is_version_conflict_for_writes_def)
  have acc7: "sys_accepted_writes s7 = {w}"
    using system_apply_primary_write_accept(2)[OF occ, of t]
    by (simp add: s7_def w_def s6_simps primary_engine_initial_def lcp_initial_def
                  no_ops_performed_def)
  have s7_simps:
    "sys_replications s7 = Map.empty" "sys_tracker s7 = sys_tracker s4"
    "sys_replicas s7 = (\<lambda>aid. replica_engine_initial)"
    "sys_routing s7 = sys_routing s4"
    "op_active (sys_permits s7) = 1"
    "sys_primary_after_writes s7 = Map.empty" "sys_durability s7 = Durability_request"
    "sys_acked_writes s7 = {}" "sys_retired_allocations s7 = {}"
    "sys_primary_aid s7 = Some p" "sys_crashed_copies s7 = {}"
    by (simp_all add: s7_def s6_simps system_apply_primary_write_def Let_def
               split: prod.splits)
  have targets7: "system_replication_targets s7 = {r}"
    using pr by (auto simp: system_replication_targets_def s7_simps s4_facts)
  have unavailable7: "system_unavailable_in_sync s7 = {}"
    by (auto simp: system_unavailable_in_sync_def s7_simps s4_facts)
  define op8 where
    "op8 = mark_primary_applied {r} {} (sampled_replication_operation (pes_msu (sys_primary s7)))"
  define s8 where "s8 =
    s7\<lparr>sys_replications :=
          (sys_replications s7)(w \<mapsto>
            mark_primary_applied (system_replication_targets s7)
              (system_unavailable_in_sync s7)
              (sampled_replication_operation (pes_msu (sys_primary s7))))\<rparr>"
  have "system_step s7 s8"
    unfolding s8_def
    by (rule sys_mark_primary_applied) (simp_all add: acc7 s7_simps)
  with r7 have r8: "system_reachable s8"
    by (rule document_write_system.reachable_step)
  have op8_s8: "sys_replications s8 w = Some op8"
    by (simp add: s8_def op8_def targets7 unavailable7)
  have op8_fields: "rop_targets op8 = {r}" "rop_unavailable op8 = {}"
    "rop_copies op8 r = Some Copy_replica_pending"
    "\<And>a. a \<noteq> r \<Longrightarrow> rop_copies op8 a = None"
    "rop_primary_applied op8" "\<not> rop_failed op8"
    by (simp_all add: op8_def mark_primary_applied_fields replication_operation_initial_def)
  have s8_simps:
    "sys_tracker s8 = sys_tracker s4" "sys_replicas s8 = (\<lambda>aid. replica_engine_initial)"
    "op_active (sys_permits s8) = 1"
    "sys_primary_after_writes s8 = Map.empty" "sys_durability s8 = Durability_request"
    "sys_acked_writes s8 = {}" "sys_retired_allocations s8 = {}"
    "sys_crashed_copies s8 = {}" "sys_primary_aid s8 = Some p"
    "sys_routing s8 = sys_routing s4"
    by (simp_all add: s8_def s7_simps)
  have none8: "sys_replica_after_writes s8 r w = None"
  proof -
    have "sys_replica_after_writes s7 r w = None"
      using system_reachable_replica_after_write_live[OF r7, of r w]
      by (cases "sys_replica_after_writes s7 r w") (auto simp: s7_simps)
    then show ?thesis by (simp add: s8_def)
  qed
  text \<open>
    \<open>r\<close> applies the write, which appends it to \<open>r\<close>'s translog at \<open>loc9\<close>. Its
    after-write action has to sync that location before \<open>r\<close> may answer.
  \<close>
  have origin: "\<not> origin_is_from_translog (ro_origin (replica_op_of_receipt w))"
    by (simp add: replica_op_of_receipt_def origin_is_from_translog_def)
  define e9 where "e9 = snd (replica_apply_step (replica_op_of_receipt w)
                              (replica_advance_msu (rop_msu op8) replica_engine_initial))"
  define loc9 where "loc9 =
    Translog_location (tl_generation (res_translog replica_engine_initial))
      (tl_next_offset (res_translog replica_engine_initial)) 1"
  have loc9: "replica_translog_location (replica_op_of_receipt w) replica_engine_initial =
                Some loc9"
    unfolding loc9_def using origin by (rule replica_translog_location_Some)
  have op9_logged:
    "tl_ops (res_translog e9) loc9 = Some (translog_op_of_replica_op (replica_op_of_receipt w))"
    using replica_apply_step_translog_fields(1)[OF origin,
            of "replica_advance_msu (rop_msu op8) replica_engine_initial"]
    by (simp add: e9_def loc9_def)
  define awa9 where
    "awa9 = replica_write_after_write w False Durability_request replica_engine_initial"
  have awa9_fields: "awa_location awa9 = Some loc9" "awa_sync_pending awa9"
    "awa_durability awa9 = Durability_request" "\<not> awa_sync_failed awa9"
    "\<not> awa_refresh_pending awa9" "\<not> awa_refresh_failed awa9" "\<not> awa_core_pending awa9"
    using loc9
    by (simp_all add: awa9_def replica_write_after_write_def after_write_initial_def
                      after_write_finish_core_def needs_request_sync_def)
  have awa9_blocked: "\<not> after_write_may_respond awa9"
    using awa9_fields by (simp add: after_write_may_respond_def after_write_pending_count_def)
  define s8w where "s8w =
    s8\<lparr>
      sys_replicas := (sys_replicas s8)(r :=
        snd (replica_apply_step (replica_op_of_receipt w)
               (replica_advance_msu (rop_msu op8) (sys_replicas s8 r)))),
      sys_replica_after_writes := (sys_replica_after_writes s8)(r :=
        (sys_replica_after_writes s8 r)(w \<mapsto>
          replica_write_after_write w False (sys_durability s8) (sys_replicas s8 r)))
    \<rparr>"
  have "system_step s8 s8w"
    unfolding s8w_def
    by (rule sys_replica_write[where rop = op8])
       (simp_all add: s8_simps op8_s8 op8_fields none8 pol)
  with r8 have r8w: "system_reachable s8w"
    by (rule document_write_system.reachable_step)
  have s8w_simps:
    "op_active (sys_permits s8w) = 1" "sys_replications s8w = sys_replications s8"
    "sys_replica_after_writes s8w r w = Some awa9" "sys_replicas s8w r = e9"
    "sys_tracker s8w = sys_tracker s4"
    "sys_primary_after_writes s8w = Map.empty" "sys_durability s8w = Durability_request"
    "sys_acked_writes s8w = {}" "sys_retired_allocations s8w = {}"
    "sys_crashed_copies s8w = {}" "sys_primary_aid s8w = Some p"
    "sys_routing s8w = sys_routing s4"
    by (simp_all add: s8w_def s8_simps awa9_def e9_def)
  have no_ack8w: "\<not> system_ack_ok s8w w"
  proof
    assume "system_ack_ok s8w w"
    then have "replication_may_ack op8"
      using op8_s8 by (simp add: system_ack_ok_def s8w_simps)
    then show False
      using op8_fields(3) by (auto simp: replication_may_ack_iff copy_action_pending_def)
  qed
  show "\<exists>st w awa. system_reachable st \<and> sys_durability st = Durability_request
          \<and> sys_replica_after_writes st r w = Some awa \<and> awa_sync_pending awa
          \<and> \<not> after_write_may_respond awa \<and> \<not> system_ack_ok st w"
  proof (intro exI conjI)
    show "system_reachable s8w" by (rule r8w)
    show "sys_durability s8w = Durability_request" by (simp add: s8w_simps)
    show "sys_replica_after_writes s8w r w = Some awa9" by (simp add: s8w_simps)
    show "awa_sync_pending awa9" by (simp add: awa9_fields)
    show "\<not> after_write_may_respond awa9" by (rule awa9_blocked)
    show "\<not> system_ack_ok s8w w" by (rule no_ack8w)
  qed
  text \<open>\<open>r\<close> syncs its translog up to \<open>loc9\<close> (\<open>IndexShard.syncAfterWrite\<close>).\<close>
  define e9s where "e9s = replica_sync_translog loc9 e9"
  define awa9s where "awa9s = sync_after_write awa9"
  define s8y where "s8y =
    s8w\<lparr>
      sys_replicas := (sys_replicas s8w)(r := replica_sync_translog loc9 (sys_replicas s8w r)),
      sys_replica_after_writes := (sys_replica_after_writes s8w)(r :=
        (sys_replica_after_writes s8w r)(w \<mapsto> sync_after_write awa9))
    \<rparr>"
  have "system_step s8w s8y"
    unfolding s8y_def
    by (rule sys_replica_after_write_sync) (simp_all add: s8w_simps awa9_fields)
  with r8w have r8y: "system_reachable s8y"
    by (rule document_write_system.reachable_step)
  have awa9s_respond: "after_write_may_respond awa9s"
    using awa9_fields
    by (simp add: awa9s_def sync_after_write_def after_write_may_respond_def
                  after_write_pending_count_def)
  have s8y_simps:
    "op_active (sys_permits s8y) = 1" "sys_replications s8y = sys_replications s8"
    "sys_replica_after_writes s8y r w = Some awa9s" "sys_replicas s8y r = e9s"
    "sys_tracker s8y = sys_tracker s4"
    "sys_primary_after_writes s8y = Map.empty" "sys_durability s8y = Durability_request"
    "sys_acked_writes s8y = {}" "sys_retired_allocations s8y = {}"
    "sys_crashed_copies s8y = {}" "sys_primary_aid s8y = Some p"
    "sys_routing s8y = sys_routing s4"
    by (simp_all add: s8y_def s8w_simps awa9s_def e9s_def)
  text \<open>\<open>r\<close> answers success.\<close>
  define op9 where "op9 = op8\<lparr>rop_copies := (rop_copies op8)(r \<mapsto> Copy_replicated)\<rparr>"
  have rec9: "record_replica_response r Replica_success op8 = Some op9"
    by (simp add: record_replica_response_Some op9_def op8_fields)
  define s9 where "s9 = s8y\<lparr>sys_replications := (sys_replications s8y)(w \<mapsto> op9)\<rparr>"
  have "system_step s8y s9"
    unfolding s9_def
    by (rule sys_replica_respond_success[where rop = op8 and aid = r and awa = awa9s])
       (simp_all add: s8y_simps op8_s8 rec9 awa9s_respond)
  with r8y have r9: "system_reachable s9"
    by (rule document_write_system.reachable_step)
  have op9_copies: "rop_copies op9 a = (if a = r then Some Copy_replicated else None)" for a
    using op8_fields(4)[of a] by (simp add: op9_def)
  have may_ack9: "replication_may_ack op9"
    using op8_fields(5,6) op9_copies
    by (simp add: replication_may_ack_iff op9_def copy_action_pending_def)
  text \<open>
    The primary builds its after-write action for \<open>w\<close> at the location of
    \<open>w\<close>'s operation in its translog (M106, FIDELITY_GAPS A7): the first
    append of the primary's translog.
  \<close>
  define loc_p where "loc_p = Translog_location 1 0 1"
  have prim9: "sys_primary s9 = sys_primary s7"
    by (simp add: s9_def s8y_def s8w_def s8_def)
  have logged_p: "tl_ops (pes_translog (sys_primary s9)) loc_p = Some (receipt_translog_op w)"
    using system_apply_primary_write_accept(1)[OF occ, of t]
    by (simp add: prim9 s7_def s6_simps apply_primary_accept_translog translog_append_ops
                  loc_p_def w_def req_def receipt_translog_op_def translog_op_of_replica_op_def
                  replica_op_of_receipt_def write_receipt_of_def primary_engine_initial_def
                  lcp_initial_def no_ops_performed_def translog_initial_def)
  define awa_p where
    "awa_p = after_write_initial Durability_request (Some loc_p) False
               (pes_translog (sys_primary s9))"
  define s10a where "s10a =
    s9\<lparr>sys_primary_after_writes := (sys_primary_after_writes s9)(w \<mapsto>
          after_write_initial (sys_durability s9) (Some loc_p) False
            (pes_translog (sys_primary s9)))\<rparr>"
  have "system_step s9 s10a"
    unfolding s10a_def
  proof (rule sys_after_write_start)
    show "op_active (sys_permits s9) > 0" by (simp add: s9_def s8y_simps)
    show "w \<in> sys_accepted_writes s9" by (simp add: s9_def s8y_def s8w_def s8_def acc7)
    show "w \<in> dom (sys_replications s9)" by (simp add: s9_def)
    show "w \<notin> sys_acked_writes s9" by (simp add: s9_def s8y_simps)
    show "sys_primary_after_writes s9 w = None" by (simp add: s9_def s8y_simps)
    show "tl_ops (pes_translog (sys_primary s9)) loc_p = Some (receipt_translog_op w)"
      by (rule logged_p)
    show "False = (wr_refresh_policy w \<noteq> Refresh_none)" by (simp add: pol)
  qed
  with r9 have r10a: "system_reachable s10a"
    by (rule document_write_system.reachable_step)
  have s10a_aw: "sys_primary_after_writes s10a w = Some awa_p"
    by (simp add: s10a_def awa_p_def s9_def s8y_simps)
  define s10b where "s10b =
    s10a\<lparr>sys_primary_after_writes :=
           (sys_primary_after_writes s10a)(w \<mapsto> after_write_finish_core awa_p)\<rparr>"
  have "system_step s10a s10b"
    unfolding s10b_def by (rule sys_after_write_finish_core) (rule s10a_aw)
  with r10a have r10b: "system_reachable s10b"
    by (rule document_write_system.reachable_step)
  have pending_p: "awa_sync_pending (after_write_finish_core awa_p)"
    by (simp add: awa_p_def after_write_finish_core_def after_write_initial_def
                  needs_request_sync_def)
  have awa_p_fields: "awa_location (after_write_finish_core awa_p) = Some loc_p"
    "awa_durability (after_write_finish_core awa_p) = Durability_request"
    by (simp_all add: awa_p_def after_write_finish_core_def after_write_initial_def)
  have s10b_simps: "sys_durability s10b = Durability_request"
    "sys_replications s10b w = Some op9"
    "sys_primary_after_writes s10b w = Some (after_write_finish_core awa_p)"
    by (simp_all add: s10b_def s10a_def s9_def s8y_simps)
  text \<open>
    \<open>r\<close> has answered, so the replication operation allows the ack, but the
    primary's sync is still pending and the write cannot be acked.
  \<close>
  show "\<exists>st w rop awa. system_reachable st \<and> sys_durability st = Durability_request
          \<and> sys_replications st w = Some rop \<and> replication_may_ack rop
          \<and> sys_primary_after_writes st w = Some awa
          \<and> awa_durability awa = Durability_request \<and> awa_sync_pending awa
          \<and> \<not> system_ack_ok st w"
  proof (intro exI conjI)
    show "system_reachable s10b" by (rule r10b)
    show "sys_durability s10b = Durability_request" by (rule s10b_simps(1))
    show "sys_replications s10b w = Some op9" by (rule s10b_simps(2))
    show "replication_may_ack op9" by (rule may_ack9)
    show "sys_primary_after_writes s10b w = Some (after_write_finish_core awa_p)"
      by (rule s10b_simps(3))
    show "awa_durability (after_write_finish_core awa_p) = Durability_request"
      by (rule awa_p_fields(2))
    show "awa_sync_pending (after_write_finish_core awa_p)" by (rule pending_p)
    show "\<not> system_ack_ok s10b w"
      using pending_p
      by (simp add: system_ack_ok_def s10b_simps after_write_may_respond_def
                    after_write_pending_count_def)
  qed
  define s10c where "s10c =
    s10b\<lparr>
      sys_primary_after_writes :=
        (sys_primary_after_writes s10b)(w \<mapsto> sync_after_write (after_write_finish_core awa_p)),
      sys_primary := (sys_primary s10b)\<lparr>
        pes_translog := translog_sync_up_to loc_p (pes_translog (sys_primary s10b)),
        pes_lcp :=
          lcp_mark_persisted (lcp_processed_checkpoint (pes_lcp (sys_primary s10b)))
            (pes_lcp (sys_primary s10b))\<rparr>\<rparr>"
  have "system_step s10b s10c"
    unfolding s10c_def
    by (rule sys_after_write_sync)
       (simp_all add: s10b_def s10a_def s9_def s8y_simps pending_p awa_p_fields)
  with r10b have r10c: "system_reachable s10c"
    by (rule document_write_system.reachable_step)
  have may_p: "after_write_may_respond (sync_after_write (after_write_finish_core awa_p))"
    by (simp add: awa_p_def after_write_finish_core_def after_write_initial_def
                  needs_request_sync_def sync_after_write_def after_write_may_respond_def
                  after_write_pending_count_def)
  have ack10: "system_ack_ok s10c w"
    using may_ack9 may_p
    by (simp add: system_ack_ok_def s10c_def s10b_def s10a_def s9_def s8y_simps)
  define s11 where "s11 = s10c\<lparr>sys_acked_writes := insert w (sys_acked_writes s10c),
                                  sys_ack_history := insert w (sys_ack_history s10c)\<rparr>"
  have "system_step s10c s11"
    unfolding s11_def by (rule sys_ack_write[OF ack10])
  with r10c have r11: "system_reachable s11"
    by (rule document_write_system.reachable_step)
  have s11_simps: "sys_durability s11 = Durability_request" "w \<in> sys_acked_writes s11"
    "sys_replications s11 w = Some op9" "sys_replicas s11 r = e9s"
    "sys_replica_after_writes s11 r w = Some awa9s" "sys_tracker s11 = sys_tracker s4"
    "sys_primary_aid s11 = Some p" "sys_crashed_copies s11 = {}"
    "sys_primary_after_writes s11 w = Some (sync_after_write (after_write_finish_core awa_p))"
    "sys_routing s11 = sys_routing s4"
    by (simp_all add: s11_def s10c_def s10b_def s10a_def s9_def s8y_simps)
  have covers: "translog_synced_covers (translog_sync_up_to loc9 (res_translog e9)) loc9"
    using op9_logged by (rule translog_sync_up_to_covers)
  have awa9s_req: "awa_durability awa9s = Durability_request"
    using awa9_fields by (simp add: awa9s_def sync_after_write_def)
  show "\<exists>st w rop awa awa'. system_reachable st \<and> sys_durability st = Durability_request
          \<and> w \<in> sys_acked_writes st
          \<and> sys_replications st w = Some rop \<and> rop_targets rop = {r}
          \<and> rop_copies rop r = Some Copy_replicated
          \<and> replica_holds_durably (sys_replicas st r) (replica_op_of_receipt w)
          \<and> r \<in> rt_in_sync (srv_tracker (sys_routing st)) \<and> sys_primary_aid st \<noteq> Some r
          \<and> r \<notin> sys_crashed_copies st
          \<and> sys_replica_after_writes st r w = Some awa
          \<and> awa_durability awa = Durability_request
          \<and> sys_primary_aid st = Some p
          \<and> sys_primary_after_writes st w = Some awa'
          \<and> awa_durability awa' = Durability_request"
  proof (intro exI conjI)
    show "system_reachable s11" by (rule r11)
    show "sys_durability s11 = Durability_request" by (rule s11_simps(1))
    show "w \<in> sys_acked_writes s11" by (rule s11_simps(2))
    show "sys_replications s11 w = Some op9" by (rule s11_simps(3))
    show "rop_targets op9 = {r}" by (simp add: op9_def op8_fields)
    show "rop_copies op9 r = Some Copy_replicated" by (simp add: op9_def)
    show "replica_holds_durably (sys_replicas s11 r) (replica_op_of_receipt w)"
      using op9_logged covers
      by (auto simp: replica_holds_durably_def s11_simps e9s_def)
    show "r \<in> rt_in_sync (srv_tracker (sys_routing s11))" by (simp add: s11_simps s4_facts)
    show "sys_primary_aid s11 \<noteq> Some r" using pr by (simp add: s11_simps)
    show "r \<notin> sys_crashed_copies s11" by (simp add: s11_simps)
    show "sys_replica_after_writes s11 r w = Some awa9s" by (rule s11_simps(5))
    show "awa_durability awa9s = Durability_request" by (rule awa9s_req)
    show "sys_primary_aid s11 = Some p" by (rule s11_simps(7))
    show "sys_primary_after_writes s11 w =
            Some (sync_after_write (after_write_finish_core awa_p))"
      by (rule s11_simps(9))
    show "awa_durability (sync_after_write (after_write_finish_core awa_p)) =
            Durability_request"
      using awa_p_fields by (simp add: sync_after_write_def)
  qed
qed

subsection \<open>Acks across a restart (M104, FIDELITY_GAPS A6)\<close>

text \<open>
  A crash clears the engine's write sets, but the ack record keeps every
  acked write (M103). A restart replays the store's translog operations above
  the commit's local checkpoint into the new engine
  (\<^verbatim>\<open>IndexShard.openEngineAndRecoverFromTranslog\<close>, \<^verbatim>\<open>IndexShard.java:2532-2550\<close>;
  \<^verbatim>\<open>InternalEngine.recoverFromTranslogInternal\<close>, \<^verbatim>\<open>InternalEngine.java:673-683\<close>).
  When the store is of the copy's own line, the history writes whose
  operations it holds become the engine's kept writes, and T1 and T2 hold for
  them as for the writes the engine accepts. The commit holds no write its
  translog lacks, as no translog generation is ever trimmed (FIDELITY_GAPS
  B10), so the writes a store keeps are those of its translog.
\<close>

theorem restart_keeps_durable_acks:
  assumes r: "system_reachable st" and step: "system_step st st'"
    and dead: "aid \<in> sys_crashed_copies st" and revived: "aid \<notin> sys_crashed_copies st'"
    and own: "aid \<in> sys_own_stores st"
    and acked: "w \<in> sys_ack_history st"
    and has: "store_has_op (sys_stores st aid) (receipt_translog_op w)"
  shows "w \<in> sys_kept_writes st'"
    and "\<exists>w' \<in> sys_kept_writes st'. wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> system_realtime_get st' (wr_id w) = write_get_result w'"
proof -
  obtain locs where st': "st' = system_restart_from_store aid locs st"
    using crashed_copy_inert[OF r step dead] revived by blast
  have "w \<in> sys_history st"
    using system_reachable_history_sets_ok[OF r] acked by (auto simp: system_history_sets_ok_def)
  with has own show kept: "w \<in> sys_kept_writes st'"
    by (simp add: st' system_restart_from_store_def restart_kept_writes_def)
  have r': "system_reachable st'"
    using r step by (rule document_write_system.reachable_step)
  have A': "sys_accepted_writes st' = {}"
    by (simp add: st' system_restart_from_store_def)
  from system_reachable_kept_writes_ok[OF r'] kept A'
  show "\<exists>w' \<in> sys_kept_writes st'. wr_id w' = wr_id w
          \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
          \<and> system_realtime_get st' (wr_id w) = write_get_result w'"
    unfolding system_kept_writes_ok_def by blast
qed

text \<open>
  A write of the history whose version the commit shows for its document has
  its operation in the store's translog.
\<close>

lemma store_commit_has_op:
  assumes sc: "store_consistent db" and hist: "translog_in_history H (db_translog db)"
    and hu: "history_unique H" and w: "w \<in> H"
    and meta: "lucene_meta (db_lucene db) (wr_id w) = Some m"
    and sm: "ldm_seq_no m = wr_seq_no w" and tm: "ldm_primary_term m = wr_term w"
  shows "store_has_op db (receipt_translog_op w)"
proof -
  from sc have "lucene_logged (db_lucene db) (db_translog db)"
    by (simp add: store_consistent_def)
  with meta obtain l c where l: "tl_ops (db_translog db) l =
      Some (Translog_index (wr_id w) (ldm_seq_no m) (ldm_primary_term m) (ldm_version m) c)"
    unfolding lucene_logged_def by blast
  from hist[unfolded translog_in_history_def, rule_format, OF l]
  obtain w' where w': "w' \<in> H"
    and op: "Translog_index (wr_id w) (ldm_seq_no m) (ldm_primary_term m) (ldm_version m) c =
               receipt_translog_op w'"
    by auto
  have "wr_seq_no w' = wr_seq_no w \<and> wr_term w' = wr_term w"
    using op sm tm
    by (auto simp: receipt_translog_op_def translog_op_of_replica_op_def replica_op_of_receipt_def
             split: primary_write_kind.splits)
  with hu w w' have "w' = w"
    by (auto simp: history_unique_def)
  with l op show ?thesis
    by (auto simp: store_has_op_def)
qed

corollary restart_keeps_committed_acks:
  assumes r: "system_reachable st" and own: "aid \<in> sys_own_stores st"
    and dead: "aid \<in> sys_crashed_copies st" and acked: "w \<in> sys_ack_history st"
    and meta: "lucene_meta (db_lucene (sys_stores st aid)) (wr_id w) = Some m"
    and sm: "ldm_seq_no m = wr_seq_no w" and tm: "ldm_primary_term m = wr_term w"
  shows "store_has_op (sys_stores st aid) (receipt_translog_op w)"
proof (rule store_commit_has_op[where H = "sys_history st", OF _ _ _ _ meta sm tm])
  show "store_consistent (sys_stores st aid)"
    by (rule system_own_stores_okD(1)[OF system_reachable_own_stores_ok[OF r] own dead])
  show "translog_in_history (sys_history st) (db_translog (sys_stores st aid))"
    using system_reachable_provenance_ok[OF r]
    by (simp add: system_provenance_ok_def store_in_history_def)
  show "history_unique (sys_history st)"
    using system_reachable_history_terms_ok[OF r] by (simp add: system_history_terms_ok_def)
  show "w \<in> sys_history st"
    using system_reachable_history_sets_ok[OF r] acked by (auto simp: system_history_sets_ok_def)
qed

text \<open>
  T2 for the kept writes: a realtime get returns the kept write or a later
  write of its id that the engine kept or accepted.
\<close>

theorem kept_write_realtime_visible:
  assumes "system_reachable st" and "w \<in> sys_kept_writes st"
  shows "\<exists>w' \<in> sys_kept_writes st \<union> sys_accepted_writes st. wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> system_realtime_get st (wr_id w) = write_get_result w'"
  using system_reachable_kept_writes_ok[OF assms(1)] assms(2)
  unfolding system_kept_writes_ok_def by blast

text \<open>
  T1 for the kept writes: once the acting searcher has run an external
  refresh, a search shows the kept write unless a later write of its id is
  kept or accepted. After a restart that refresh is the post-recovery one
  (\<^verbatim>\<open>StoreRecovery.java:472\<close>); after a takeover it is the new primary's next
  refresh (M108).
\<close>

theorem kept_write_search_visible:
  assumes "system_reachable st" and "w \<in> sys_kept_writes st"
    and "searcher_refreshed (rls_searcher (sys_listeners st))"
  shows "system_search_get st (wr_id w) = write_search_result w
         \<or> receipt_superseded (sys_kept_writes st \<union> sys_accepted_writes st) w"
proof -
  have "w \<in> {w \<in> sys_kept_writes st. searcher_refreshed (rls_searcher (sys_listeners st))}
            \<union> sys_refreshed_writes st"
    using assms(2,3) by simp
  with system_reachable_kept_search_ok[OF assms(1)] show ?thesis
    unfolding system_kept_search_ok_def search_receipts_ok_def system_search_get_def by blast
qed

text \<open>
  M108 (FIDELITY_GAPS A9): a takeover gives the new primary the promoted
  copy's own searcher, over that copy's Lucene store, with reads allowed and
  no listener waiting (\<^verbatim>\<open>IndexShard.java:751\<close>, \<^verbatim>\<open>InternalEngine.java:329\<close>).
  Until its first external refresh a search shows nothing.
\<close>

theorem takeover_reads_promoted_engine:
  assumes "st' = system_hand_over_primary aid st"
  shows "rls_searcher (sys_listeners st') = restart_searcher (res_lucene (sys_replicas st aid))"
    and "rls_allowed (sys_listeners st')" and "rls_listeners (sys_listeners st') = []"
    and "system_search_get st' d = None"
  using assms
  by (simp_all add: system_hand_over_primary_def system_search_get_def
                    engine_visible_in_scope_def scope_generation_def restart_searcher_fields)

text \<open>
  A takeover keeps every history write the promoted engine covers: a
  realtime get on the new primary returns the write or a later write of its
  id that the takeover also kept, and once the new primary has refreshed, a
  search shows the write unless a later kept or accepted write supersedes it.
  Which acked writes the promoted engine covers is M109's and M110's.
\<close>

theorem takeover_keeps_covered_writes:
  assumes r: "system_reachable st" and step: "system_step st st'"
    and st': "st' = system_hand_over_primary aid st"
    and h: "w \<in> sys_history st"
    and cov: "engine_covers_write (sys_history st) (sys_replicas st aid) w"
  shows "w \<in> sys_kept_writes st'"
    and "\<exists>w' \<in> sys_kept_writes st'. wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> system_realtime_get st' (wr_id w) = write_get_result w'"
proof -
  show kept: "w \<in> sys_kept_writes st'"
    using st' h cov by (simp add: system_hand_over_primary_def takeover_kept_writes_def)
  have r': "system_reachable st'" using r step by (rule document_write_system.reachable_step)
  have "sys_accepted_writes st' = {}" using st' by (simp add: system_hand_over_primary_def)
  then show "\<exists>w' \<in> sys_kept_writes st'. wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> system_realtime_get st' (wr_id w) = write_get_result w'"
    using kept_write_realtime_visible[OF r' kept] by simp
qed

text \<open>
  M112 (FIDELITY_GAPS A9): a takeover by a started copy of the acting
  primary's line keeps every acked write and every kept write
  (\<open>takeover_keeps_acked_writes\<close>). A realtime get on the new primary returns
  each of them or a later write of its id that the takeover also kept. The
  takeover keeps them as kept writes, which stay until the next line starts;
  once the new primary has refreshed, a search shows each of them unless a
  later kept or accepted write supersedes it (\<open>kept_write_search_visible\<close>).
\<close>

theorem takeover_acked_writes_visible:
  assumes r: "system_reachable st" and step: "system_step st st'"
    and st': "st' = system_hand_over_primary aid st"
    and serving: "aid \<in> srv_serving (sys_routing st)" and other: "sys_primary_aid st \<noteq> Some aid"
    and line: "aid \<in> sys_line_copies st"
    and w: "w \<in> sys_acked_writes st \<union> sys_kept_writes st"
  shows "w \<in> sys_kept_writes st'"
    and "\<exists>w' \<in> sys_kept_writes st'. wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> system_realtime_get st' (wr_id w) = write_get_result w'"
proof -
  show kept: "w \<in> sys_kept_writes st'"
    using takeover_keeps_acked_writes[OF r serving other line] w st' by blast
  have r': "system_reachable st'" using r step by (rule document_write_system.reachable_step)
  have "sys_accepted_writes st' = {}" using st' by (simp add: system_hand_over_primary_def)
  then show "\<exists>w' \<in> sys_kept_writes st'. wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> system_realtime_get st' (wr_id w) = write_get_result w'"
    using kept_write_realtime_visible[OF r' kept] by simp
qed

text \<open>
  A relocation handoff keeps the line (M95): the target's primary engine is
  the source's, and the accepted, acked and kept writes carry over, so T2
  holds for each acked write on the target. The source joins the line with
  its own engine as its replica engine, until the master completes the
  relocation and removes it.
\<close>

theorem relocation_keeps_acked_writes:
  assumes r: "system_reachable st" and step: "system_step st st'"
    and st': "st' = system_complete_relocation_handoff source target st"
    and w: "w \<in> sys_acked_writes st"
  shows "w \<in> sys_acked_writes st'"
    and "\<exists>w' \<in> sys_accepted_writes st'. wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> system_realtime_get st' (wr_id w) = write_get_result w'"
proof -
  show acked: "w \<in> sys_acked_writes st'"
    using w st' by (simp add: system_complete_relocation_handoff_def)
  have r': "system_reachable st'" using r step by (rule document_write_system.reachable_step)
  show "\<exists>w' \<in> sys_accepted_writes st'. wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> system_realtime_get st' (wr_id w) = write_get_result w'"
    by (rule acked_realtime_get_visible_on_reachable[OF r' acked])
qed

text \<open>
  REQUEST against ASYNC on the replicas. Under REQUEST a replica syncs its
  translog before it answers (\<^verbatim>\<open>TransportWriteAction.AsyncAfterWriteAction\<close>,
  M100), so a replica the acked write targeted and the master still lists
  in-sync has the write's operation on disk, and a crash of that replica
  keeps it in its store. Under ASYNC the replica answers before the sync,
  and its crash may lose the operation (\<open>a6_async_replica_loss_witness\<close>).
\<close>

theorem acked_request_write_durable_in_replica_stores:
  assumes r: "system_reachable st" and acked: "w \<in> sys_acked_writes st"
    and rop: "sys_replications st w = Some rop" and tgt: "aid \<in> rop_targets rop"
    and insync: "aid \<in> rt_in_sync (srv_tracker (sys_routing st))"
    and replica: "sys_primary_aid st \<noteq> Some aid" and live: "aid \<notin> sys_crashed_copies st"
  shows "\<exists>awa. sys_replica_after_writes st aid w = Some awa \<and> after_write_may_respond awa
           \<and> (awa_durability awa = Durability_request \<longrightarrow>
                store_has_op (system_durable_store st aid) (receipt_translog_op w))"
proof -
  obtain rop' where rop': "sys_replications st w = Some rop'"
    and all: "\<forall>aid \<in> rop_targets rop'.
                (\<exists>awa. sys_replica_after_writes st aid w = Some awa
                   \<and> after_write_may_respond awa
                   \<and> (awa_durability awa = Durability_request \<longrightarrow>
                        replica_holds_durably (sys_replicas st aid) (replica_op_of_receipt w)))
                \<or> aid \<in> sys_retired_allocations st"
    using acked_write_durable_on_replicas[OF r acked] by blast
  from rop rop' have "rop' = rop" by simp
  moreover have "aid \<notin> sys_retired_allocations st"
    using retired_copy_never_started[OF r] insync by blast
  ultimately obtain awa where awa: "sys_replica_after_writes st aid w = Some awa"
    and may: "after_write_may_respond awa"
    and dur: "awa_durability awa = Durability_request \<longrightarrow>
                replica_holds_durably (sys_replicas st aid) (replica_op_of_receipt w)"
    using all tgt by blast
  have "store_has_op (system_durable_store st aid) (receipt_translog_op w)"
    if "replica_holds_durably (sys_replicas st aid) (replica_op_of_receipt w)"
    using that live replica
    by (auto simp: replica_holds_durably_def store_has_op_def system_durable_store_def
                   copy_translog_def store_after_crash_def translog_durable_ops
                   receipt_translog_op_def)
  with awa may dur show ?thesis by blast
qed

corollary acked_request_write_survives_replica_crash:
  assumes r: "system_reachable st" and acked: "w \<in> sys_acked_writes st"
    and rop: "sys_replications st w = Some rop" and tgt: "aid \<in> rop_targets rop"
    and insync: "aid \<in> rt_in_sync (srv_tracker (sys_routing st))"
    and replica: "sys_primary_aid st \<noteq> Some aid" and live: "aid \<notin> sys_crashed_copies st"
    and awa: "sys_replica_after_writes st aid w = Some awa"
    and req: "awa_durability awa = Durability_request"
    and step: "system_step st st'" and crash: "aid \<in> sys_crashed_copies st'"
  shows "store_has_op (sys_stores st' aid) (receipt_translog_op w)"
proof -
  have "store_has_op (system_durable_store st aid) (receipt_translog_op w)"
    using acked_request_write_durable_in_replica_stores[OF r acked rop tgt insync replica live]
      awa req
    by auto
  moreover have "system_durable_store st' aid = system_durable_store st aid"
    using crash_keeps_durable_stores[OF step live crash] by simp
  moreover have "system_durable_store st' aid = sys_stores st' aid"
    using crash by (simp add: system_durable_store_def)
  ultimately show ?thesis by simp
qed

text \<open>
  Non-vacuity of the ASYNC case. With two copies \<open>p\<close> and \<open>r\<close> and translog
  durability ASYNC, \<open>p\<close> indexes \<open>d\<close>, \<open>r\<close> applies the write and answers before
  any sync, and the write is acked. \<open>r\<close>'s node then crashes, and \<open>r\<close>'s store
  lacks the write's operation.
\<close>

lemma a6_async_replica_loss_witness:
  fixes d :: document_id and c :: document_content
    and orig :: operation_origin and p r :: allocation_id
  assumes pr: "p \<noteq> r"
  shows "\<exists>st st' w rop awa. system_reachable st \<and> sys_durability st = Durability_async
           \<and> w \<in> sys_acked_writes st
           \<and> sys_replications st w = Some rop \<and> rop_targets rop = {r}
           \<and> rop_copies rop r = Some Copy_replicated
           \<and> r \<in> rt_in_sync (srv_tracker (sys_routing st)) \<and> sys_primary_aid st \<noteq> Some r
           \<and> r \<notin> sys_crashed_copies st
           \<and> sys_replica_after_writes st r w = Some awa
           \<and> awa_durability awa = Durability_async
           \<and> system_step st st' \<and> r \<in> sys_crashed_copies st'
           \<and> \<not> store_has_op (sys_stores st' r) (receipt_translog_op w)"
proof -
  define t :: primary_term where "t = 1"
  have t: "0 < t" by (simp add: t_def)
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c, pwr_refresh_policy = Refresh_none\<rparr>"
  define w where
    "w = write_receipt_of req t 0 (primary_assigned_version req primary_engine_initial)"
  have pol: "wr_refresh_policy w = Refresh_none"
    by (simp add: w_def write_receipt_of_def req_def)
  obtain s4 where r4: "system_reachable s4" and tc4: "two_copy_state p r t s4"
    using a4_recovery_witness(3)[OF pr t] by blast
  note s4_facts = tc4[unfolded two_copy_state_def]
  have used_r: "r \<in> sys_used_allocations s4"
    using system_reachable_peer_recovery[OF r4] s4_facts
    by (auto simp: system_used_ok_def system_allocation_ids_def)
  define s5 where "s5 = s4\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s4)\<rparr>"
  have "system_step s4 s5"
    unfolding s5_def
    by (rule sys_acquire_doc_lock) (simp add: s4_facts holds_doc_id_lock_def)
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  define s6 where "s6 =
    s5\<lparr>sys_permits := (sys_permits s5)\<lparr>op_active := op_active (sys_permits s5) + 1\<rparr>\<rparr>"
  have "system_step s5 s6"
    unfolding s6_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s5_def s4_facts operation_permits_initial_def try_acquire_permit_def)
  with r5 have r6: "system_reachable s6"
    by (rule document_write_system.reachable_step)
  have s6_simps:
    "sys_held_doc_ids s6 = {d}" "op_active (sys_permits s6) = 1"
    "sys_terms s6 = primary_terms_initial t" "sys_primary s6 = primary_engine_initial"
    "sys_replications s6 = Map.empty" "sys_tracker s6 = sys_tracker s4"
    "sys_replicas s6 = (\<lambda>aid. replica_engine_initial)"
    "sys_routing s6 = sys_routing s4"
    "sys_primary_after_writes s6 = Map.empty" "sys_durability s6 = Durability_async"
    "sys_accepted_writes s6 = {}" "sys_acked_writes s6 = {}"
    "sys_retired_allocations s6 = {}" "sys_primary_aid s6 = Some p"
    "sys_crashed_copies s6 = {}" "sys_used_allocations s6 = sys_used_allocations s4"
    by (simp_all add: s6_def s5_def s4_facts operation_permits_initial_def)
  define s7 where "s7 = system_apply_primary_write req t s6"
  have "system_step s6 s7"
    unfolding s7_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s6) (pwr_id req)"
      by (simp add: s6_simps req_def holds_doc_id_lock_def)
    show "op_active (sys_permits s6) > 0"
      by (simp add: s6_simps)
    show "rt_primary_mode (sys_tracker s6)"
      by (simp add: s6_simps s4_facts)
    show "t = pts_operation (sys_terms s6)"
      by (simp add: s6_simps primary_terms_initial_def)
    show "primary_append_only_fresh req (sys_primary s6)"
      by (simp add: s6_simps primary_append_only_fresh_def req_def primary_auto_id_step_def
                    plan_auto_id_index_mode_def can_optimize_add_document_def
                    has_auto_generated_id_def)
  qed
  with r6 have r7: "system_reachable s7"
    by (rule document_write_system.reachable_step)
  have occ: "primary_write_ok (sys_primary s6) req"
    by (simp add: s6_simps req_def primary_write_ok_def primary_occ_ok_def
                  primary_if_seq_ok_def primary_version_ok_def
                  is_version_conflict_for_writes_def)
  have acc7: "sys_accepted_writes s7 = {w}"
    using system_apply_primary_write_accept(2)[OF occ, of t]
    by (simp add: s7_def w_def s6_simps primary_engine_initial_def lcp_initial_def
                  no_ops_performed_def)
  have s7_simps:
    "sys_replications s7 = Map.empty" "sys_tracker s7 = sys_tracker s4"
    "sys_replicas s7 = (\<lambda>aid. replica_engine_initial)"
    "sys_routing s7 = sys_routing s4"
    "op_active (sys_permits s7) = 1"
    "sys_primary_after_writes s7 = Map.empty" "sys_durability s7 = Durability_async"
    "sys_acked_writes s7 = {}" "sys_retired_allocations s7 = {}"
    "sys_primary_aid s7 = Some p" "sys_crashed_copies s7 = {}"
    "sys_used_allocations s7 = sys_used_allocations s4"
    by (simp_all add: s7_def s6_simps system_apply_primary_write_def Let_def
               split: prod.splits)
  have targets7: "system_replication_targets s7 = {r}"
    using pr by (auto simp: system_replication_targets_def s7_simps s4_facts)
  have unavailable7: "system_unavailable_in_sync s7 = {}"
    by (auto simp: system_unavailable_in_sync_def s7_simps s4_facts)
  define op8 where
    "op8 = mark_primary_applied {r} {} (sampled_replication_operation (pes_msu (sys_primary s7)))"
  define s8 where "s8 =
    s7\<lparr>sys_replications :=
          (sys_replications s7)(w \<mapsto>
            mark_primary_applied (system_replication_targets s7)
              (system_unavailable_in_sync s7)
              (sampled_replication_operation (pes_msu (sys_primary s7))))\<rparr>"
  have "system_step s7 s8"
    unfolding s8_def
    by (rule sys_mark_primary_applied) (simp_all add: acc7 s7_simps)
  with r7 have r8: "system_reachable s8"
    by (rule document_write_system.reachable_step)
  have op8_s8: "sys_replications s8 w = Some op8"
    by (simp add: s8_def op8_def targets7 unavailable7)
  have op8_fields: "rop_targets op8 = {r}" "rop_unavailable op8 = {}"
    "rop_copies op8 r = Some Copy_replica_pending"
    "\<And>a. a \<noteq> r \<Longrightarrow> rop_copies op8 a = None"
    "rop_primary_applied op8" "\<not> rop_failed op8"
    by (simp_all add: op8_def mark_primary_applied_fields replication_operation_initial_def)
  have s8_simps:
    "sys_tracker s8 = sys_tracker s4" "sys_replicas s8 = (\<lambda>aid. replica_engine_initial)"
    "op_active (sys_permits s8) = 1"
    "sys_primary_after_writes s8 = Map.empty" "sys_durability s8 = Durability_async"
    "sys_acked_writes s8 = {}" "sys_retired_allocations s8 = {}"
    "sys_crashed_copies s8 = {}" "sys_primary_aid s8 = Some p"
    "sys_used_allocations s8 = sys_used_allocations s4"
    "sys_routing s8 = sys_routing s4"
    by (simp_all add: s8_def s7_simps)
  have none8: "sys_replica_after_writes s8 r w = None"
  proof -
    have "sys_replica_after_writes s7 r w = None"
      using system_reachable_replica_after_write_live[OF r7, of r w]
      by (cases "sys_replica_after_writes s7 r w") (auto simp: s7_simps)
    then show ?thesis by (simp add: s8_def)
  qed
  text \<open>
    \<open>r\<close> applies the write, which appends it to \<open>r\<close>'s translog. Under ASYNC its
    after-write action has nothing to wait for.
  \<close>
  have origin: "\<not> origin_is_from_translog (ro_origin (replica_op_of_receipt w))"
    by (simp add: replica_op_of_receipt_def origin_is_from_translog_def)
  define e9 where "e9 = snd (replica_apply_step (replica_op_of_receipt w)
                              (replica_advance_msu (rop_msu op8) replica_engine_initial))"
  have e9_unsynced: "tl_synced (res_translog e9) = None"
    using replica_apply_step_translog_fields(4)[OF origin,
            of "replica_advance_msu (rop_msu op8) replica_engine_initial"]
    by (simp add: e9_def replica_engine_initial_def translog_initial_def)
  define awa9 where
    "awa9 = replica_write_after_write w False Durability_async replica_engine_initial"
  have awa9_fields: "awa_durability awa9 = Durability_async" "after_write_may_respond awa9"
    by (simp_all add: awa9_def replica_write_after_write_def after_write_initial_def
                      after_write_finish_core_def needs_request_sync_def
                      after_write_may_respond_def after_write_pending_count_def)
  define s8w where "s8w =
    s8\<lparr>
      sys_replicas := (sys_replicas s8)(r :=
        snd (replica_apply_step (replica_op_of_receipt w)
               (replica_advance_msu (rop_msu op8) (sys_replicas s8 r)))),
      sys_replica_after_writes := (sys_replica_after_writes s8)(r :=
        (sys_replica_after_writes s8 r)(w \<mapsto>
          replica_write_after_write w False (sys_durability s8) (sys_replicas s8 r)))
    \<rparr>"
  have "system_step s8 s8w"
    unfolding s8w_def
    by (rule sys_replica_write[where rop = op8])
       (simp_all add: s8_simps op8_s8 op8_fields none8 pol)
  with r8 have r8w: "system_reachable s8w"
    by (rule document_write_system.reachable_step)
  have s8w_simps:
    "op_active (sys_permits s8w) = 1" "sys_replications s8w = sys_replications s8"
    "sys_replica_after_writes s8w r w = Some awa9" "sys_replicas s8w r = e9"
    "sys_tracker s8w = sys_tracker s4"
    "sys_primary_after_writes s8w = Map.empty" "sys_durability s8w = Durability_async"
    "sys_acked_writes s8w = {}" "sys_retired_allocations s8w = {}"
    "sys_crashed_copies s8w = {}" "sys_primary_aid s8w = Some p"
    "sys_used_allocations s8w = sys_used_allocations s4"
    "sys_routing s8w = sys_routing s4"
    by (simp_all add: s8w_def s8_simps awa9_def e9_def)
  text \<open>\<open>r\<close> answers success before any sync.\<close>
  define op9 where "op9 = op8\<lparr>rop_copies := (rop_copies op8)(r \<mapsto> Copy_replicated)\<rparr>"
  have rec9: "record_replica_response r Replica_success op8 = Some op9"
    by (simp add: record_replica_response_Some op9_def op8_fields)
  define s9 where "s9 = s8w\<lparr>sys_replications := (sys_replications s8w)(w \<mapsto> op9)\<rparr>"
  have "system_step s8w s9"
    unfolding s9_def
    by (rule sys_replica_respond_success[where rop = op8 and aid = r and awa = awa9])
       (simp_all add: s8w_simps op8_s8 rec9 awa9_fields)
  with r8w have r9: "system_reachable s9"
    by (rule document_write_system.reachable_step)
  have op9_copies: "rop_copies op9 a = (if a = r then Some Copy_replicated else None)" for a
    using op8_fields(4)[of a] by (simp add: op9_def)
  text \<open>Under ASYNC the write is acked without an after-write action of the primary.\<close>
  have ack9: "system_ack_ok s9 w"
    using op8_fields(5,6) op9_copies
    by (simp add: system_ack_ok_def s9_def s8w_simps replication_may_ack_iff op9_def
                  copy_action_pending_def pol)
  define s10 where "s10 = s9\<lparr>sys_acked_writes := insert w (sys_acked_writes s9),
                                sys_ack_history := insert w (sys_ack_history s9)\<rparr>"
  have "system_step s9 s10"
    unfolding s10_def by (rule sys_ack_write[OF ack9])
  with r9 have r10: "system_reachable s10"
    by (rule document_write_system.reachable_step)
  have s10_simps: "sys_durability s10 = Durability_async" "w \<in> sys_acked_writes s10"
    "sys_replications s10 w = Some op9" "sys_replicas s10 r = e9"
    "sys_replica_after_writes s10 r w = Some awa9" "sys_tracker s10 = sys_tracker s4"
    "sys_primary_aid s10 = Some p" "sys_crashed_copies s10 = {}"
    "sys_used_allocations s10 = sys_used_allocations s4"
    "sys_routing s10 = sys_routing s4"
    by (simp_all add: s10_def s9_def s8w_simps)
  text \<open>\<open>r\<close>'s node crashes.\<close>
  define s11 where "s11 =
    s10\<lparr>
      sys_stores := (sys_stores s10)(r :=
        store_after_crash (sys_stores s10 r) (res_translog (sys_replicas s10 r))),
      sys_crashed_copies := insert r (sys_crashed_copies s10)
    \<rparr>"
  have st11: "system_step s10 s11"
    unfolding s11_def
    by (rule sys_crash_replica) (use pr used_r in \<open>simp_all add: s10_simps\<close>)
  have lost: "\<not> store_has_op (sys_stores s11 r) (receipt_translog_op w)"
    by (simp add: s11_def store_has_op_def store_after_crash_def s10_simps
                  translog_durable_unsynced[OF e9_unsynced])
  show ?thesis
  proof (intro exI conjI)
    show "system_reachable s10" by (rule r10)
    show "sys_durability s10 = Durability_async" by (rule s10_simps(1))
    show "w \<in> sys_acked_writes s10" by (rule s10_simps(2))
    show "sys_replications s10 w = Some op9" by (rule s10_simps(3))
    show "rop_targets op9 = {r}" by (simp add: op9_def op8_fields)
    show "rop_copies op9 r = Some Copy_replicated" by (simp add: op9_def)
    show "r \<in> rt_in_sync (srv_tracker (sys_routing s10))" by (simp add: s10_simps s4_facts)
    show "sys_primary_aid s10 \<noteq> Some r" using pr by (simp add: s10_simps)
    show "r \<notin> sys_crashed_copies s10" by (simp add: s10_simps)
    show "sys_replica_after_writes s10 r w = Some awa9" by (rule s10_simps(5))
    show "awa_durability awa9 = Durability_async" by (rule awa9_fields(1))
    show "system_step s10 s11" by (rule st11)
    show "r \<in> sys_crashed_copies s11" by (simp add: s11_def)
    show "\<not> store_has_op (sys_stores s11 r) (receipt_translog_op w)" by (rule lost)
  qed
qed

subsection \<open>A crashed copy can always come back (M105, FIDELITY_GAPS A6)\<close>

text \<open>
  On a reachable state every store's replay set is finite
  (\<open>reachable_store_replay_finite\<close>), so the restart needs only its own guards.
  With no routing primary, no started copy and no acting primary, the master
  can allocate a crashed in-sync copy as primary from its store
  (\<^verbatim>\<open>PrimaryShardAllocator\<close>, EXISTING_STORE) and the copy can then restart
  from it (\<^verbatim>\<open>IndexShard.openEngineAndRecoverFromTranslog\<close>). A copy of its own
  line keeps every acked write whose operation its store holds.
\<close>

theorem reachable_restart_enabled:
  assumes "system_reachable st"
    and "srv_primary (sys_routing st) = Some aid" and "aid \<in> system_initializing_copies st"
    and "rt_in_sync (srv_tracker (sys_routing st)) \<noteq> {}" and "sys_primary_aid st = None"
    and "aid \<in> sys_crashed_copies st"
  shows "\<exists>st'. system_step st st' \<and> sys_primary_aid st' = Some aid
           \<and> aid \<notin> sys_crashed_copies st'"
  by (rule restart_from_store_enabled[OF assms(2-6) reachable_store_replay_finite[OF assms(1)]])

lemma allocate_and_restart_crashed_copy:
  assumes r: "system_reachable st"
    and np: "srv_primary (sys_routing st) = None" and ns: "srv_serving (sys_routing st) = {}"
    and ins: "aid \<in> rt_in_sync (srv_tracker (sys_routing st))"
    and pn: "sys_primary_aid st = None" and dead: "aid \<in> sys_crashed_copies st"
  obtains st' st'' where "system_step st st'" and "system_reachable st'"
    and "system_step st' st''" and "sys_primary_aid st'' = Some aid"
    and "aid \<in> sys_crashed_copies st'" and "aid \<notin> sys_crashed_copies st''"
    and "sys_stores st' = sys_stores st" and "sys_own_stores st' = sys_own_stores st"
    and "sys_ack_history st' = sys_ack_history st"
proof -
  let ?st' = "st\<lparr>sys_routing := initialize_existing_primary aid (sys_routing st)\<rparr>"
  have step: "system_step st ?st'"
    using np ns ins by (rule sys_master_initialize_existing_primary)
  have r': "system_reachable ?st'"
    by (rule document_write_system.reachable_step[OF r step])
  have rp: "srv_primary (sys_routing ?st') = Some aid"
    and init: "aid \<in> system_initializing_copies ?st'"
    using ns ins by (auto simp: system_initializing_copies_def)
  have isn: "rt_in_sync (srv_tracker (sys_routing ?st')) \<noteq> {}"
    using ins by auto
  have pn': "sys_primary_aid ?st' = None" and dead': "aid \<in> sys_crashed_copies ?st'"
    using pn dead by simp_all
  obtain st'' where s2: "system_step ?st' st''" and pa: "sys_primary_aid st'' = Some aid"
    and rv: "aid \<notin> sys_crashed_copies st''"
    using reachable_restart_enabled[OF r' rp init isn pn' dead'] by blast
  show ?thesis
    by (rule that[OF step r' s2 pa dead' rv]) simp_all
qed

theorem crashed_in_sync_copy_restarts:
  assumes "system_reachable st"
    and "srv_primary (sys_routing st) = None" and "srv_serving (sys_routing st) = {}"
    and "aid \<in> rt_in_sync (srv_tracker (sys_routing st))"
    and "sys_primary_aid st = None" and "aid \<in> sys_crashed_copies st"
  shows "\<exists>st' st''. system_step st st' \<and> system_step st' st''
           \<and> sys_primary_aid st'' = Some aid \<and> aid \<notin> sys_crashed_copies st''"
  by (rule allocate_and_restart_crashed_copy[OF assms]) blast

theorem crashed_copy_restart_keeps_acks:
  assumes r: "system_reachable st"
    and np: "srv_primary (sys_routing st) = None" and ns: "srv_serving (sys_routing st) = {}"
    and ins: "aid \<in> rt_in_sync (srv_tracker (sys_routing st))"
    and pn: "sys_primary_aid st = None" and dead: "aid \<in> sys_crashed_copies st"
    and own: "aid \<in> sys_own_stores st"
  shows "\<exists>st' st''. system_step st st' \<and> system_step st' st''
           \<and> sys_primary_aid st'' = Some aid \<and> aid \<notin> sys_crashed_copies st''
           \<and> (\<forall>w \<in> sys_ack_history st.
                 store_has_op (sys_stores st aid) (receipt_translog_op w) \<longrightarrow>
                 w \<in> sys_kept_writes st''
                 \<and> (\<exists>w' \<in> sys_kept_writes st''. wr_id w' = wr_id w
                      \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
                      \<and> system_realtime_get st'' (wr_id w) = write_get_result w'))"
proof -
  obtain st' st'' where step: "system_step st st'" and r': "system_reachable st'"
    and step': "system_step st' st''" and pa: "sys_primary_aid st'' = Some aid"
    and dead': "aid \<in> sys_crashed_copies st'" and revived: "aid \<notin> sys_crashed_copies st''"
    and stores: "sys_stores st' = sys_stores st" and owns: "sys_own_stores st' = sys_own_stores st"
    and acks: "sys_ack_history st' = sys_ack_history st"
    by (rule allocate_and_restart_crashed_copy[OF r np ns ins pn dead])
  have own': "aid \<in> sys_own_stores st'" using own owns by simp
  have kept: "w \<in> sys_kept_writes st''
              \<and> (\<exists>w' \<in> sys_kept_writes st''. wr_id w' = wr_id w
                   \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
                   \<and> system_realtime_get st'' (wr_id w) = write_get_result w')"
    if acked: "w \<in> sys_ack_history st"
      and has: "store_has_op (sys_stores st aid) (receipt_translog_op w)" for w
  proof -
    have acked': "w \<in> sys_ack_history st'" using acked acks by simp
    have has': "store_has_op (sys_stores st' aid) (receipt_translog_op w)" using has stores by simp
    show ?thesis
      using restart_keeps_durable_acks[OF r' step' dead' revived own' acked' has'] by blast
  qed
  show ?thesis
    using step step' pa revived kept by blast
qed

subsection \<open>The primary's REQUEST durability (M106, FIDELITY_GAPS A7)\<close>

text \<open>
  Under REQUEST the primary syncs its translog up to the write's own
  location before it responds (\<^verbatim>\<open>TransportWriteAction.java:433\<close>,
  \<^verbatim>\<open>:500-506\<close>). So an acked write whose primary action was built under
  REQUEST is in the acting primary's durable store, the primary's crash
  keeps it, and when the primary's store is of its own line the restart
  keeps the write (M104). The primary counterpart of
  \<open>acked_request_write_durable_in_replica_stores\<close>.
\<close>

theorem acked_request_write_durable_on_primary:
  assumes r: "system_reachable st" and acked: "w \<in> sys_acked_writes st"
    and awa: "sys_primary_after_writes st w = Some awa"
    and req: "awa_durability awa = Durability_request"
    and p: "sys_primary_aid st = Some p"
  shows "store_has_op (system_durable_store st p) (receipt_translog_op w)"
proof -
  obtain loc where op: "tl_ops (pes_translog (sys_primary st)) loc = Some (receipt_translog_op w)"
    and cov: "translog_synced_covers (pes_translog (sys_primary st)) loc"
    using reachable_acked_request_primary_synced[OF r acked awa req] by blast
  have live: "p \<notin> sys_crashed_copies st"
    using system_reachable_crashed_ok[OF r] p by (simp add: system_crashed_ok_def)
  show ?thesis
    using op cov live p
    by (auto simp: store_has_op_def system_durable_store_def copy_translog_def
                   store_after_crash_def translog_durable_ops)
qed

lemma crash_keeps_own_store:
  assumes step: "system_step st st'"
    and old: "aid \<notin> sys_crashed_copies st" and new: "aid \<in> sys_crashed_copies st'"
    and own: "aid \<in> sys_own_stores st"
  shows "aid \<in> sys_own_stores st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_start_promotion a)
  with old new own show ?thesis
    by (auto simp: system_hand_over_primary_def closed_primary_copies_def)
next
  case (sys_restart_from_store a locs)
  with old new show ?thesis by (simp add: system_restart_from_store_def)
next
  case (sys_replica_permit_acquire a op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit a op_term gcp msu_marker st)"
    by (metis snd_conv)
  with old new show ?thesis
    by (simp add: system_apply_replica_permit_preserves_crash_fields)
next
  case (sys_primary_write_locked req pt)
  with old new show ?thesis
    by (simp add: system_apply_primary_write_preserves_crash_fields)
qed (use old new own in \<open>auto simp: system_set_cs_observer_def system_recover_from_store_def
                                  system_complete_relocation_handoff_def\<close>)

corollary acked_request_write_survives_primary_crash:
  assumes r: "system_reachable st" and acked: "w \<in> sys_acked_writes st"
    and awa: "sys_primary_after_writes st w = Some awa"
    and req: "awa_durability awa = Durability_request"
    and p: "sys_primary_aid st = Some p"
    and step: "system_step st st'" and crash: "p \<in> sys_crashed_copies st'"
  shows "store_has_op (sys_stores st' p) (receipt_translog_op w)"
proof -
  have live: "p \<notin> sys_crashed_copies st"
    using system_reachable_crashed_ok[OF r] p by (simp add: system_crashed_ok_def)
  have "store_has_op (system_durable_store st p) (receipt_translog_op w)"
    by (rule acked_request_write_durable_on_primary[OF r acked awa req p])
  moreover have "system_durable_store st' p = system_durable_store st p"
    using crash_keeps_durable_stores[OF step live crash] by simp
  moreover have "system_durable_store st' p = sys_stores st' p"
    using crash by (simp add: system_durable_store_def)
  ultimately show ?thesis by simp
qed

text \<open>
  While a copy is down its store does not change (\<open>crashed_copy_inert\<close>) and
  it stays of its own line: only a live copy leaves that line.
\<close>

lemma crashed_keeps_own_store:
  assumes ok: "system_crashed_ok st" and step: "system_step st st'"
    and dead: "aid \<in> sys_crashed_copies st" and own: "aid \<in> sys_own_stores st"
  shows "aid \<in> sys_own_stores st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_start_promotion a)
  with dead own show ?thesis by (auto simp: system_hand_over_primary_def)
next
  case (sys_recover_from_store a)
  have "sys_primary_aid st \<noteq> Some aid" using ok dead by (auto simp: system_crashed_ok_def)
  with sys_recover_from_store own show ?thesis by (auto simp: system_recover_from_store_def)
next
  case (sys_relocation_complete_handoff rel source)
  have "source \<noteq> aid"
    using ok dead sys_relocation_complete_handoff by (auto simp: system_crashed_ok_def)
  with sys_relocation_complete_handoff dead own show ?thesis
    by (auto simp: system_complete_relocation_handoff_def)
next
  case (sys_recovery_initiate_tracking a rr tracker')
  with dead own show ?thesis by auto
next
  case (sys_replica_permit_acquire a op_term gcp msu_marker outcome)
  then have st': "st' = snd (system_apply_replica_permit a op_term gcp msu_marker st)"
    by (metis snd_conv)
  with own show ?thesis
    by (simp add: system_apply_replica_permit_def Let_def split: prod.splits)
next
  case (sys_primary_write_locked req pt)
  with own show ?thesis by (simp add: system_apply_primary_write_preserves_crash_fields)
qed (use own in \<open>simp_all add: system_set_cs_observer_def system_restart_from_store_def\<close>)

text \<open>
  The primary crashes, stays down for any number of steps, and restarts from
  its store, which is of its own line: the restart keeps the write.
\<close>

corollary acked_request_write_kept_by_primary_restart:
  assumes r: "system_reachable st" and acked: "w \<in> sys_acked_writes st"
    and awa: "sys_primary_after_writes st w = Some awa"
    and req: "awa_durability awa = Durability_request"
    and p: "sys_primary_aid st = Some p" and own: "p \<in> sys_own_stores st"
    and step: "system_step st st'" and crash: "p \<in> sys_crashed_copies st'"
    and down: "(\<lambda>a b. system_step a b \<and> p \<in> sys_crashed_copies b)\<^sup>*\<^sup>* st' st''"
    and step': "system_step st'' st'''" and revived: "p \<notin> sys_crashed_copies st'''"
  shows "w \<in> sys_kept_writes st'''"
    and "\<exists>w' \<in> sys_kept_writes st'''. wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> system_realtime_get st''' (wr_id w) = write_get_result w'"
proof -
  have r': "system_reachable st'" by (rule document_write_system.reachable_step[OF r step])
  have live: "p \<notin> sys_crashed_copies st"
    using system_reachable_crashed_ok[OF r] p by (simp add: system_crashed_ok_def)
  have own': "p \<in> sys_own_stores st'" by (rule crash_keeps_own_store[OF step live crash own])
  have has': "store_has_op (sys_stores st' p) (receipt_translog_op w)"
    by (rule acked_request_write_survives_primary_crash[OF r acked awa req p step crash])
  have "w \<in> sys_ack_history st"
    using system_reachable_history_sets_ok[OF r] acked by (auto simp: system_history_sets_ok_def)
  then have hist': "w \<in> sys_ack_history st'"
    using system_step_history_mono(2)[OF step] by blast
  have "system_reachable st'' \<and> p \<in> sys_crashed_copies st'' \<and> p \<in> sys_own_stores st''
        \<and> sys_stores st'' p = sys_stores st' p \<and> w \<in> sys_ack_history st''"
    using down
  proof (induction rule: rtranclp_induct)
    case base
    show ?case using r' crash own' hist' by simp
  next
    case (step x y)
    then have rx: "system_reachable x" and dx: "p \<in> sys_crashed_copies x"
      and ox: "p \<in> sys_own_stores x" and sx: "sys_stores x p = sys_stores st' p"
      and hx: "w \<in> sys_ack_history x" and xy: "system_step x y"
      and dy: "p \<in> sys_crashed_copies y"
      by blast+
    have ry: "system_reachable y" by (rule document_write_system.reachable_step[OF rx xy])
    have "system_durable_store y p = system_durable_store x p"
      using crashed_copy_inert[OF rx xy dx] dy by (auto simp: system_restart_from_store_def)
    with dx dy have "sys_stores y p = sys_stores x p" by (simp add: system_durable_store_def)
    moreover have "p \<in> sys_own_stores y"
      by (rule crashed_keeps_own_store[OF system_reachable_crashed_ok[OF rx] xy dx ox])
    moreover have "w \<in> sys_ack_history y" using hx system_step_history_mono(2)[OF xy] by blast
    ultimately show ?case using ry dy sx by simp
  qed
  then have r'': "system_reachable st''" and dead'': "p \<in> sys_crashed_copies st''"
    and own'': "p \<in> sys_own_stores st''"
    and has'': "store_has_op (sys_stores st'' p) (receipt_translog_op w)"
    and hist'': "w \<in> sys_ack_history st''"
    using has' by auto
  show "w \<in> sys_kept_writes st'''"
    by (rule restart_keeps_durable_acks(1)[OF r'' step' dead'' revived own'' hist'' has''])
  show "\<exists>w' \<in> sys_kept_writes st'''. wr_id w' = wr_id w
          \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
          \<and> system_realtime_get st''' (wr_id w) = write_get_result w'"
    by (rule restart_keeps_durable_acks(2)[OF r'' step' dead'' revived own'' hist'' has''])
qed

text \<open>
  A failed sync or refresh fails the write's response
  (\<^verbatim>\<open>TransportWriteAction.java:442-457\<close>,
  \<^verbatim>\<open>ReplicationOperation.java:216-229\<close>). The primary's action for the
  write stays failed until the engine's writes are dropped, and a write whose
  action failed is not acked.
\<close>

theorem failed_primary_after_write_not_acked:
  assumes r: "system_reachable st"
    and aw: "sys_primary_after_writes st w = Some awa"
    and failed: "awa_sync_failed awa \<or> awa_refresh_failed awa"
  shows "w \<notin> sys_acked_writes st"
proof
  assume acked: "w \<in> sys_acked_writes st"
  have "after_write_may_respond awa"
    by (rule system_primary_after_writes_okD(3)[OF system_reachable_primary_after_writes_ok[OF r]
                                                   aw acked])
  with failed show False by (auto simp: after_write_may_respond_def)
qed

lemma failed_primary_after_write_stays_failed:
  assumes step: "system_step st st'"
    and aw: "sys_primary_after_writes st w = Some awa"
    and failed: "awa_sync_failed awa \<or> awa_refresh_failed awa"
  shows "(\<exists>awa'. sys_primary_after_writes st' w = Some awa'
            \<and> (awa_sync_failed awa' \<or> awa_refresh_failed awa'))
         \<or> sys_primary_after_writes st' = Map.empty"
  using step
proof (cases rule: system_step.cases)
  case (sys_after_write_start w' loc needs_refresh)
  with aw failed show ?thesis by (cases "w' = w") auto
next
  case (sys_after_write_finish_core w' awa')
  with aw failed show ?thesis by (cases "w' = w") (auto simp: after_write_finish_core_def)
next
  case (sys_after_write_sync w' awa' loc)
  with aw failed show ?thesis
    by (cases "w' = w") (auto simp: sync_after_write_def split: option.splits)
next
  case (sys_after_write_sync_fail w' awa')
  with aw failed show ?thesis by (cases "w' = w") (auto simp: sync_after_write_fail_def)
next
  case (sys_after_write_refresh_immediate w' awa' loc)
  with aw failed show ?thesis by (cases "w' = w") (auto simp: after_write_finish_refresh_def)
next
  case (sys_after_write_refresh_wait_until w' awa')
  with aw failed show ?thesis by (cases "w' = w") (auto simp: after_write_finish_refresh_def)
next
  case (sys_after_write_refresh_fail w' awa')
  with aw failed show ?thesis by (cases "w' = w") (auto simp: after_write_fail_refresh_def)
next
  case (sys_primary_write_locked req pt)
  with aw failed show ?thesis by (simp add: system_apply_primary_write_preserves_after_write)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have st': "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  have "sys_primary_after_writes st' = sys_primary_after_writes st"
    by (simp add: st' system_apply_replica_permit_def Let_def split: prod.splits)
  with aw failed show ?thesis by simp
qed (use aw failed in \<open>simp_all add: system_set_cs_observer_def system_hand_over_primary_def
                                    system_recover_from_store_def system_restart_from_store_def
                                    system_complete_relocation_handoff_def\<close>)

subsection \<open>Refresh policies (M107, FIDELITY_GAPS A8)\<close>

text \<open>
  A write's refresh policy decides its after-write refresh
  (\<^verbatim>\<open>TransportWriteAction.java:426\<close>, \<^verbatim>\<open>:459-507\<close>): IMMEDIATE refreshes the
  external reader (\<^verbatim>\<open>PostWriteRefresh.java:92-94\<close>), WAIT_UNTIL waits until a
  refresh covers the write (\<^verbatim>\<open>:96-102\<close>, \<^verbatim>\<open>RefreshListeners.java:132-167\<close>), or
  answers at once while reads are not allowed (\<^verbatim>\<open>IndexShard.java:4998-5020\<close>).
  On every reachable state, while reads are allowed, a primary action that
  finished its refresh without failing has its write refreshed, and so has an
  acked IMMEDIATE or WAIT_UNTIL write. The external searcher then returns the
  write's result unless a later write to the same id was accepted. Scope as
  for T1: the primary's searcher (B18) and the acting engine's writes (A6).
\<close>

theorem finished_refresh_covers_write_on_reachable:
  assumes "system_reachable st"
    and "sys_primary_after_writes st w = Some awa"
    and "wr_refresh_policy w \<noteq> Refresh_none"
    and "\<not> awa_refresh_pending awa" and "\<not> awa_refresh_failed awa"
    and "rls_allowed (sys_listeners st)"
  shows "w \<in> sys_refreshed_writes st"
  using system_reachable_refresh_policies_ok[OF assms(1)] assms(2-6)
  by (auto simp: system_refresh_policies_ok_def)

theorem acked_refresh_policy_refreshed_on_reachable:
  assumes "system_reachable st"
    and "w \<in> sys_acked_writes st"
    and "wr_refresh_policy w \<noteq> Refresh_none"
    and "rls_allowed (sys_listeners st)"
  shows "w \<in> sys_refreshed_writes st"
  using assms by (rule reachable_acked_refresh_policy_refreshed)

theorem acked_refresh_policy_search_visible_on_reachable:
  assumes "system_reachable st"
    and "w \<in> sys_acked_writes st"
    and "wr_refresh_policy w \<noteq> Refresh_none"
    and "rls_allowed (sys_listeners st)"
  shows "system_search_get st (wr_id w) = write_search_result w
         \<or> receipt_superseded (sys_accepted_writes st) w"
  using assms(1) reachable_acked_refresh_policy_refreshed[OF assms]
  by (rule refreshed_search_visible_on_reachable)

corollary acked_refresh_policy_index_search_visible_on_reachable:
  assumes "system_reachable st"
    and "w \<in> sys_acked_writes st"
    and "wr_refresh_policy w \<noteq> Refresh_none"
    and "rls_allowed (sys_listeners st)"
    and "wr_kind w = Primary_index"
  shows "system_search_get st (wr_id w) = Some (wr_content w)
         \<or> receipt_superseded (sys_accepted_writes st) w"
  using acked_refresh_policy_search_visible_on_reachable[OF assms(1-4)] assms(5)
  by (simp add: write_search_result_def)

text \<open>
  A write with policy IMMEDIATE or WAIT_UNTIL is not acked before the
  primary's action for it exists and has finished its refresh.
\<close>

lemma system_refresh_without_after_write_blocks_ack:
  assumes "sys_primary_after_writes st w = None"
    and "wr_refresh_policy w \<noteq> Refresh_none"
  shows "\<not> system_ack_ok st w"
  using assms by (simp add: system_ack_ok_def)

lemma system_pending_refresh_blocks_ack:
  assumes "sys_primary_after_writes st w = Some awa"
    and "awa_refresh_pending awa"
  shows "\<not> system_ack_ok st w"
  using assms
  by (simp add: system_ack_ok_def after_write_may_respond_def after_write_pending_count_def)

text \<open>
  Non-vacuity. A write with policy IMMEDIATE or WAIT_UNTIL on a one-copy index
  under ASYNC: once the primary has built its action and finished the core,
  the write's refresh is pending, reads are allowed and no refresh has
  covered the write, so it is not acked. Under WAIT_UNTIL a refresh of the
  shard covers the write and the action finishes; under IMMEDIATE the
  action's own refresh does. The write is then acked and search returns it.
\<close>

lemma a8_refresh_policy_witness:
  fixes t :: primary_term and p :: allocation_id
    and d :: document_id and c :: document_content and orig :: operation_origin
  assumes pol: "pol \<noteq> Refresh_none"
  shows "\<exists>st w awa. system_reachable st \<and> sys_primary_after_writes st w = Some awa
           \<and> awa_refresh_pending awa \<and> wr_refresh_policy w = pol
           \<and> rls_allowed (sys_listeners st) \<and> w \<notin> sys_refreshed_writes st
           \<and> \<not> system_ack_ok st w"
    and "\<exists>st w. system_reachable st \<and> w \<in> sys_acked_writes st
           \<and> wr_refresh_policy w = pol \<and> rls_allowed (sys_listeners st)
           \<and> wr_id w = d \<and> wr_kind w = Primary_index \<and> wr_content w = c
           \<and> system_search_get st d = Some c"
    and "\<exists>st w awa. system_reachable st \<and> sys_primary_after_writes st w = Some awa
           \<and> wr_refresh_policy w = pol \<and> \<not> awa_refresh_pending awa
           \<and> \<not> awa_refresh_failed awa \<and> rls_allowed (sys_listeners st)"
proof -
  define req where "req =
    \<lparr>pwr_id = d, pwr_kind = Primary_index, pwr_if_seq_no = None,
     pwr_if_primary_term = None,
     pwr_auto_id_timestamp = unset_auto_generated_timestamp,
     pwr_is_retry = False, pwr_origin = orig,
     pwr_version_type = Version_internal, pwr_version = versions_match_any,
     pwr_content = c, pwr_refresh_policy = pol\<rparr>"
  define w where
    "w = write_receipt_of req (Suc t) 0 (primary_assigned_version req primary_engine_initial)"
  have wpol: "wr_refresh_policy w = pol"
    by (simp add: w_def write_receipt_of_def req_def)
  have w_fields: "wr_id w = d" "wr_kind w = Primary_index" "wr_content w = c"
    by (simp_all add: w_def write_receipt_of_def req_def)
  obtain s0 where r0: "system_reachable s0" and oc: "one_copy_state p (Suc t) s0"
    using index_created_witness by blast
  note facts = oc[unfolded one_copy_state_def]
  have refr0: "sys_refreshed_writes s0 = {}"
    using system_reachable_search_receipts_ok[OF r0] facts
    by (auto simp: system_search_receipts_ok_def search_receipts_ok_def)
  define s1 where "s1 = s0\<lparr>sys_held_doc_ids := insert d (sys_held_doc_ids s0)\<rparr>"
  define s2 where "s2 =
    s1\<lparr>sys_permits := (sys_permits s1)\<lparr>op_active := op_active (sys_permits s1) + 1\<rparr>\<rparr>"
  define s3 where "s3 = system_apply_primary_write req (Suc t) s2"
  define rop where "rop =
    mark_primary_applied (system_replication_targets s3)
      (system_unavailable_in_sync s3) (sampled_replication_operation (pes_msu (sys_primary s3)))"
  define s4 where "s4 = s3\<lparr>sys_replications := (sys_replications s3)(w \<mapsto> rop)\<rparr>"
  have "system_step s0 s1"
    unfolding s1_def
    by (rule sys_acquire_doc_lock) (simp add: facts holds_doc_id_lock_def)
  with r0 have r1: "system_reachable s1"
    by (rule document_write_system.reachable_step)
  have "system_step s1 s2"
    unfolding s2_def
    by (rule sys_permits_try_acquire[where acquired = True])
       (simp_all add: s1_def facts operation_permits_initial_def try_acquire_permit_def)
  with r1 have r2: "system_reachable s2"
    by (rule document_write_system.reachable_step)
  have s2_simps:
    "sys_held_doc_ids s2 = {d}" "op_active (sys_permits s2) = 1"
    "rt_primary_mode (sys_tracker s2)"
    "sys_terms s2 = primary_terms_initial (Suc t)" "sys_primary s2 = primary_engine_initial"
    "sys_replications s2 = Map.empty" "rt_in_sync (sys_tracker s2) = {p}"
    "rt_tracked (sys_tracker s2) = {p}" "srv_assigned (sys_routing s2) = {p}"
    "sys_primary_aid s2 = Some p"
    "sys_primary_after_writes s2 = Map.empty" "sys_durability s2 = Durability_async"
    "sys_accepted_writes s2 = {}" "sys_acked_writes s2 = {}"
    "rls_allowed (sys_listeners s2)" "sys_refreshed_writes s2 = {}"
    by (simp_all add: s2_def s1_def facts operation_permits_initial_def refr0)
  have "system_step s2 s3"
    unfolding s3_def
  proof (rule sys_primary_write_locked)
    show "holds_doc_id_lock (sys_held_doc_ids s2) (pwr_id req)"
      by (simp add: s2_simps req_def holds_doc_id_lock_def)
    show "op_active (sys_permits s2) > 0"
      by (simp add: s2_simps)
    show "rt_primary_mode (sys_tracker s2)"
      by (simp add: s2_simps)
    show "Suc t = pts_operation (sys_terms s2)"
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
    using system_apply_primary_write_accept(2)[OF occ, of "Suc t"]
    by (simp add: s3_def w_def s2_simps primary_engine_initial_def lcp_initial_def
                  no_ops_performed_def)
  have s3_simps:
    "sys_replications s3 = Map.empty" "rt_in_sync (sys_tracker s3) = {p}"
    "rt_tracked (sys_tracker s3) = {p}" "srv_assigned (sys_routing s3) = {p}"
    "sys_primary_aid s3 = Some p"
    "sys_primary_after_writes s3 = Map.empty" "sys_durability s3 = Durability_async"
    "sys_acked_writes s3 = {}" "sys_refreshed_writes s3 = {}"
    "rls_allowed (sys_listeners s3)" "op_active (sys_permits s3) = 1"
    by (simp_all add: s3_def s2_simps system_apply_primary_write_preserves_replication
                      system_apply_primary_write_preserves_receipt_fields
                      system_apply_primary_write_preserves_after_write
                      system_apply_primary_write_preserves_durability
                      system_apply_primary_write_preserves_tracker
                      system_apply_primary_write_preserves_allocation_fields
                      system_apply_primary_write_preserves_allowed
                      system_apply_primary_write_preserves_permits)
  have "system_step s3 s4"
    unfolding s4_def rop_def
    by (rule sys_mark_primary_applied) (simp_all add: acc3 s3_simps)
  with r3 have r4: "system_reachable s4"
    by (rule document_write_system.reachable_step)
  have may_ack: "replication_may_ack rop"
    by (simp add: rop_def s3_simps mark_primary_applied_may_ack_iff
                  system_replication_targets_def system_unavailable_in_sync_def
                  replication_operation_initial_def)
  define loc where "loc = Translog_location 1 0 1"
  have logged: "tl_ops (pes_translog (sys_primary s4)) loc = Some (receipt_translog_op w)"
    using system_apply_primary_write_accept(1)[OF occ, of "Suc t"]
    by (simp add: s4_def s3_def s2_simps apply_primary_accept_translog translog_append_ops
                  loc_def w_def req_def receipt_translog_op_def translog_op_of_replica_op_def
                  replica_op_of_receipt_def write_receipt_of_def primary_engine_initial_def
                  lcp_initial_def no_ops_performed_def translog_initial_def)
  define awa0 where
    "awa0 = after_write_initial Durability_async (Some loc) True (pes_translog (sys_primary s4))"
  define s5 where "s5 =
    s4\<lparr>sys_primary_after_writes := (sys_primary_after_writes s4)(w \<mapsto>
          after_write_initial (sys_durability s4) (Some loc) True
            (pes_translog (sys_primary s4)))\<rparr>"
  have "system_step s4 s5"
    unfolding s5_def
  proof (rule sys_after_write_start)
    show "op_active (sys_permits s4) > 0" by (simp add: s4_def s3_simps)
    show "w \<in> sys_accepted_writes s4" by (simp add: s4_def acc3)
    show "w \<in> dom (sys_replications s4)" by (simp add: s4_def)
    show "w \<notin> sys_acked_writes s4" by (simp add: s4_def s3_simps)
    show "sys_primary_after_writes s4 w = None" by (simp add: s4_def s3_simps)
    show "tl_ops (pes_translog (sys_primary s4)) loc = Some (receipt_translog_op w)"
      by (rule logged)
    show "True = (wr_refresh_policy w \<noteq> Refresh_none)" by (simp add: wpol pol)
  qed
  with r4 have r5: "system_reachable s5"
    by (rule document_write_system.reachable_step)
  have aw5: "sys_primary_after_writes s5 w = Some awa0"
    by (simp add: s5_def awa0_def s4_def s3_simps)
  define awa1 where "awa1 = after_write_finish_core awa0"
  define s6 where "s6 = s5\<lparr>sys_primary_after_writes := (sys_primary_after_writes s5)(w \<mapsto> awa1)\<rparr>"
  have "system_step s5 s6"
    unfolding s6_def awa1_def by (rule sys_after_write_finish_core) (rule aw5)
  with r5 have r6: "system_reachable s6"
    by (rule document_write_system.reachable_step)
  have awa1_flags: "awa_refresh_pending awa1" "awa_location awa1 = Some loc"
    "after_write_may_respond (after_write_finish_refresh awa1)"
    by (simp_all add: awa1_def awa0_def after_write_finish_core_def after_write_initial_def
                      needs_request_sync_def after_write_may_respond_def
                      after_write_pending_count_def after_write_finish_refresh_def)
  have s6_simps:
    "sys_primary_after_writes s6 w = Some awa1" "sys_replications s6 w = Some rop"
    "sys_accepted_writes s6 = {w}" "sys_acked_writes s6 = {}" "sys_refreshed_writes s6 = {}"
    "rls_allowed (sys_listeners s6)"
    by (simp_all add: s6_def s5_def s4_def acc3 s3_simps)
  have "\<not> system_ack_ok s6 w"
    by (rule system_pending_refresh_blocks_ack[OF s6_simps(1) awa1_flags(1)])
  then show "\<exists>st w awa. system_reachable st \<and> sys_primary_after_writes st w = Some awa
           \<and> awa_refresh_pending awa \<and> wr_refresh_policy w = pol
           \<and> rls_allowed (sys_listeners st) \<and> w \<notin> sys_refreshed_writes st
           \<and> \<not> system_ack_ok st w"
    using r6 s6_simps awa1_flags(1) wpol by blast
  obtain s8 where r8: "system_reachable s8"
    and aw8: "sys_primary_after_writes s8 w = Some (after_write_finish_refresh awa1)"
    and rep8: "sys_replications s8 w = Some rop"
    and acc8: "sys_accepted_writes s8 = {w}"
    and allowed8: "rls_allowed (sys_listeners s8)"
  proof (cases pol)
    case Refresh_none
    with pol show ?thesis by simp
  next
    case Refresh_immediate
    define s8 where "s8 =
      s6\<lparr>sys_primary_after_writes :=
            (sys_primary_after_writes s6)(w \<mapsto> after_write_finish_refresh awa1),
          sys_listeners := post_write_refresh Refresh_immediate loc (sys_listeners s6),
          sys_refreshed_writes :=
            (if rls_allowed (sys_listeners s6)
             then sys_accepted_writes s6 else sys_refreshed_writes s6)\<rparr>"
    have "system_step s6 s8"
      unfolding s8_def
      by (rule sys_after_write_refresh_immediate)
         (simp_all add: s6_simps awa1_flags wpol Refresh_immediate)
    with r6 have "system_reachable s8"
      by (rule document_write_system.reachable_step)
    then show ?thesis
      by (rule that) (simp_all add: s8_def s6_simps rls_allowed_post_write_refresh)
  next
    case Refresh_wait_until
    define s7 where "s7 =
      s6\<lparr>sys_listeners := public_shard_refresh (sys_listeners s6),
          sys_refreshed_writes :=
            (if rls_allowed (sys_listeners s6)
             then sys_accepted_writes s6 else sys_refreshed_writes s6)\<rparr>"
    have "system_step s6 s7"
      unfolding s7_def by (rule sys_public_shard_refresh)
    with r6 have r7: "system_reachable s7"
      by (rule document_write_system.reachable_step)
    define s8 where "s8 =
      s7\<lparr>sys_primary_after_writes :=
            (sys_primary_after_writes s7)(w \<mapsto> after_write_finish_refresh awa1)\<rparr>"
    have "system_step s7 s8"
      unfolding s8_def
      by (rule sys_after_write_refresh_wait_until)
         (simp_all add: s7_def s6_simps awa1_flags wpol Refresh_wait_until)
    with r7 have "system_reachable s8"
      by (rule document_write_system.reachable_step)
    then show ?thesis
      by (rule that)
         (simp_all add: s8_def s7_def s6_simps public_shard_refresh_preserves_allowed)
  qed
  have done8: "\<not> awa_refresh_pending (after_write_finish_refresh awa1)"
    "\<not> awa_refresh_failed (after_write_finish_refresh awa1)"
    using after_write_may_respond_refresh_done[OF awa1_flags(3)] by simp_all
  show "\<exists>st w awa. system_reachable st \<and> sys_primary_after_writes st w = Some awa
           \<and> wr_refresh_policy w = pol \<and> \<not> awa_refresh_pending awa
           \<and> \<not> awa_refresh_failed awa \<and> rls_allowed (sys_listeners st)"
    using r8 aw8 wpol done8 allowed8 by blast
  have ack8: "system_ack_ok s8 w"
    using aw8 rep8 may_ack awa1_flags(3) by (simp add: system_ack_ok_def)
  define s9 where "s9 = s8\<lparr>sys_acked_writes := insert w (sys_acked_writes s8),
                              sys_ack_history := insert w (sys_ack_history s8)\<rparr>"
  have "system_step s8 s9"
    unfolding s9_def by (rule sys_ack_write[OF ack8])
  with r8 have r9: "system_reachable s9"
    by (rule document_write_system.reachable_step)
  have acked9: "w \<in> sys_acked_writes s9" by (simp add: s9_def)
  have acc9: "sys_accepted_writes s9 = {w}" by (simp add: s9_def acc8)
  have allowed9: "rls_allowed (sys_listeners s9)" by (simp add: s9_def allowed8)
  have pne: "wr_refresh_policy w \<noteq> Refresh_none" using wpol pol by simp
  have "system_search_get s9 (wr_id w) = write_search_result w
        \<or> receipt_superseded (sys_accepted_writes s9) w"
    by (rule acked_refresh_policy_search_visible_on_reachable[OF r9 acked9 pne allowed9])
  then have "system_search_get s9 d = Some c"
    using acc9 w_fields by (simp add: receipt_superseded_def write_search_result_def)
  then show "\<exists>st w. system_reachable st \<and> w \<in> sys_acked_writes st
           \<and> wr_refresh_policy w = pol \<and> rls_allowed (sys_listeners st)
           \<and> wr_id w = d \<and> wr_kind w = Primary_index \<and> wr_content w = c
           \<and> system_search_get st d = Some c"
    using r9 acked9 wpol allowed9 w_fields by blast
qed

end
