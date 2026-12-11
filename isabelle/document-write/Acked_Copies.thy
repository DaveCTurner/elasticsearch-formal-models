theory Acked_Copies
  imports Started_Copies Line_Copies
begin

section \<open>Every started copy holds the acked writes\<close>

text \<open>
  M112 (FIDELITY_GAPS A9). Every started copy other than the acting primary
  has processed every acked write, so a takeover by a copy of the acting
  primary's line keeps every acked write and every kept write.

  The invariant follows the started copies and the initializing copies the
  tracker tracks, other than the routing's primary, leaving out the acting
  primary. Each write's operation targets each of them unless the copy has
  processed the write (M111), and an operation that may ack has settled
  every target as replicated or removed; a removed copy is retired, which
  none of them is (M111). A copy joins the set when tracking starts or a
  relocation hands off, both of which give it a copy of the primary's
  engine, or when the master starts a copy the tracker already tracks. The
  master starts the routing's primary and completes a relocation only for
  the acting primary.
\<close>

definition covered_copies :: "system_state \<Rightarrow> allocation_id set" where
  "covered_copies st =
     (srv_serving (sys_routing st)
      \<union> (routing_recovering (sys_routing st) \<inter> rt_tracked (sys_tracker st)))
     - set_option (sys_primary_aid st)"

definition acked_copies_ok :: "system_state \<Rightarrow> bool" where
  "acked_copies_ok st \<longleftrightarrow>
     (\<forall>w rop. sys_replications st w = Some rop \<longrightarrow>
        (\<forall>s \<in> covered_copies st. s \<in> rop_targets rop \<or> copy_has_processed st s w))
     \<and> (\<forall>w \<in> sys_acked_writes st. \<forall>s \<in> covered_copies st. copy_has_processed st s w)"

lemma acked_copies_ok_initial:
  "acked_copies_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: acked_copies_ok_def system_initial_def)

lemma acked_copies_okD:
  assumes "acked_copies_ok st"
  shows "\<And>w rop s. sys_replications st w = Some rop \<Longrightarrow> s \<in> covered_copies st \<Longrightarrow>
           s \<in> rop_targets rop \<or> copy_has_processed st s w"
    and "\<And>w s. w \<in> sys_acked_writes st \<Longrightarrow> s \<in> covered_copies st \<Longrightarrow>
           copy_has_processed st s w"
  using assms unfolding acked_copies_ok_def by blast+

text \<open>
  A step keeps the invariant if each operation it has either was there with
  the same targets or reaches every followed copy, each acked write was
  acked or every followed copy processed it, and each followed copy was
  followed and kept what it processed, or has processed the write.
\<close>

lemma acked_copies_ok_frame:
  assumes inv: "acked_copies_ok st"
    and R: "\<And>w rop'. sys_replications st' w = Some rop' \<Longrightarrow>
              (\<exists>rop. sys_replications st w = Some rop \<and> rop_targets rop' = rop_targets rop)
              \<or> (\<forall>s \<in> covered_copies st'. s \<in> rop_targets rop' \<or> copy_has_processed st' s w)"
    and A: "\<And>w. w \<in> sys_acked_writes st' \<Longrightarrow>
              w \<in> sys_acked_writes st \<or> (\<forall>s \<in> covered_copies st'. copy_has_processed st' s w)"
    and C: "\<And>s w. s \<in> covered_copies st' \<Longrightarrow>
              w \<in> dom (sys_replications st') \<union> sys_acked_writes st' \<Longrightarrow>
              (s \<in> covered_copies st
               \<and> (copy_has_processed st s w \<longrightarrow> copy_has_processed st' s w))
              \<or> copy_has_processed st' s w"
  shows "acked_copies_ok st'"
  unfolding acked_copies_ok_def
proof (intro conjI allI impI ballI)
  fix w rop' s
  assume r': "sys_replications st' w = Some rop'" and s: "s \<in> covered_copies st'"
  have d: "w \<in> dom (sys_replications st') \<union> sys_acked_writes st'" using r' by blast
  from R[OF r'] show "s \<in> rop_targets rop' \<or> copy_has_processed st' s w"
  proof
    assume "\<exists>rop. sys_replications st w = Some rop \<and> rop_targets rop' = rop_targets rop"
    then obtain rop where r: "sys_replications st w = Some rop"
      and t: "rop_targets rop' = rop_targets rop" by blast
    from C[OF s d] show ?thesis
    proof
      assume c: "s \<in> covered_copies st
                 \<and> (copy_has_processed st s w \<longrightarrow> copy_has_processed st' s w)"
      then have s0: "s \<in> covered_copies st"
        and p: "copy_has_processed st s w \<longrightarrow> copy_has_processed st' s w" by simp_all
      from acked_copies_okD(1)[OF inv r s0] p t show ?thesis by auto
    next
      assume "copy_has_processed st' s w"
      then show ?thesis ..
    qed
  next
    assume "\<forall>s \<in> covered_copies st'. s \<in> rop_targets rop' \<or> copy_has_processed st' s w"
    with s show ?thesis by blast
  qed
next
  fix w s
  assume w: "w \<in> sys_acked_writes st'" and s: "s \<in> covered_copies st'"
  have d: "w \<in> dom (sys_replications st') \<union> sys_acked_writes st'" using w by blast
  from A[OF w] show "copy_has_processed st' s w"
  proof
    assume w0: "w \<in> sys_acked_writes st"
    from C[OF s d] show ?thesis
    proof
      assume c: "s \<in> covered_copies st
                 \<and> (copy_has_processed st s w \<longrightarrow> copy_has_processed st' s w)"
      then have s0: "s \<in> covered_copies st"
        and p: "copy_has_processed st s w \<longrightarrow> copy_has_processed st' s w" by simp_all
      from acked_copies_okD(2)[OF inv w0 s0] p show ?thesis by simp
    next
      assume "copy_has_processed st' s w"
      then show ?thesis .
    qed
  next
    assume "\<forall>s \<in> covered_copies st'. copy_has_processed st' s w"
    with s show ?thesis by blast
  qed
qed

text \<open>
  A step that keeps the operations and the acked writes, keeps what each
  copy processed and follows no new copy in primary mode. In replica mode
  there is no operation and no acked write (M111).
\<close>

lemma acked_copies_ok_shrink:
  assumes inv: "acked_copies_ok st"
    and quiet: "\<not> rt_primary_mode (sys_tracker st) \<Longrightarrow>
                  sys_replications st = Map.empty \<and> sys_acked_writes st = {}"
    and sub: "rt_primary_mode (sys_tracker st) \<Longrightarrow> covered_copies st' \<subseteq> covered_copies st"
    and P: "\<And>s w. copy_has_processed st s w \<Longrightarrow> copy_has_processed st' s w"
    and fields: "sys_replications st' = sys_replications st"
      "sys_acked_writes st' = sys_acked_writes st"
  shows "acked_copies_ok st'"
proof (cases "rt_primary_mode (sys_tracker st)")
  case True
  with sub have S: "covered_copies st' \<subseteq> covered_copies st" by blast
  show ?thesis
    unfolding acked_copies_ok_def fields
  proof (intro conjI allI impI ballI)
    fix w rop s
    assume r: "sys_replications st w = Some rop" and s: "s \<in> covered_copies st'"
    from s S have s0: "s \<in> covered_copies st" by blast
    from acked_copies_okD(1)[OF inv r s0] P
    show "s \<in> rop_targets rop \<or> copy_has_processed st' s w" by blast
  next
    fix w s
    assume w: "w \<in> sys_acked_writes st" and s: "s \<in> covered_copies st'"
    from s S have s0: "s \<in> covered_copies st" by blast
    from acked_copies_okD(2)[OF inv w s0] show "copy_has_processed st' s w" by (rule P)
  qed
next
  case False
  with quiet fields show ?thesis by (simp add: acked_copies_ok_def)
qed

lemma acked_copies_ok_rop_update:
  assumes inv: "acked_copies_ok st"
    and r: "sys_replications st w = Some rop" and t: "rop_targets rop' = rop_targets rop"
    and flds: "sys_replications st' = (sys_replications st)(w \<mapsto> rop')"
      "sys_acked_writes st' = sys_acked_writes st" "sys_replicas st' = sys_replicas st"
    and sub: "covered_copies st' \<subseteq> covered_copies st"
  shows "acked_copies_ok st'"
proof (rule acked_copies_ok_frame[OF inv])
  fix w0 rop0 assume r0: "sys_replications st' w0 = Some rop0"
  show "(\<exists>rop. sys_replications st w0 = Some rop \<and> rop_targets rop0 = rop_targets rop)
        \<or> (\<forall>s \<in> covered_copies st'. s \<in> rop_targets rop0 \<or> copy_has_processed st' s w0)"
  proof (cases "w0 = w")
    case True
    with r0 flds(1) have "rop0 = rop'" by simp
    with True r t show ?thesis by auto
  next
    case False
    with r0 flds(1) show ?thesis by simp
  qed
next
  fix s w0 assume "s \<in> covered_copies st'"
    and "w0 \<in> dom (sys_replications st') \<union> sys_acked_writes st'"
  with sub flds(3)
  show "(s \<in> covered_copies st
         \<and> (copy_has_processed st s w0 \<longrightarrow> copy_has_processed st' s w0))
        \<or> copy_has_processed st' s w0"
    by (auto simp: copy_has_processed_def)
qed (use flds(2) in simp)

lemma update_from_master_tracked_mono:
  assumes step: "update_from_master v ins ini T = Some T'" and mode: "rt_primary_mode T"
  shows "rt_tracked T' \<subseteq> rt_tracked T"
proof (cases "v \<le> rt_applied_cluster_state_version T")
  case True
  with step have "T' = T" by (simp add: update_from_master_def)
  then show ?thesis by simp
next
  case False
  obtain t1 removed where
    rm: "remove_unknown_allocations (ins \<union> ini) T = (t1, removed)"
    by (cases "remove_unknown_allocations (ins \<union> ini) T") auto
  have t1: "rt_tracked t1 \<subseteq> rt_tracked T" "rt_primary_mode t1 = rt_primary_mode T"
    using rm by (auto simp: remove_unknown_allocations_def Let_def)
  from step False rm t1 mode show ?thesis
    by (auto simp: update_from_master_def Let_def add_initializing_ids_primary_def
                   advance_global_checkpoint_def
             split: if_splits)
qed

subsection \<open>The invariant holds on every reachable state\<close>

lemma system_step_preserves_acked_copies_ok:
  assumes inv: "acked_copies_ok st" and reach: "system_reachable st"
    and step: "system_step st st'"
  shows "acked_copies_ok st'"
proof -
  have rok: "system_replication_ok st" by (rule system_reachable_replication_ok[OF reach])
  have wr: "system_write_receipts_ok st" by (rule system_reachable_write_receipts_ok[OF reach])
  have pp: "system_primary_processed_ok st"
    by (rule system_reachable_primary_processed_ok[OF reach])
  have sco: "system_started_copies_ok st" by (rule system_reachable_started_copies_ok[OF reach])
  have used: "system_used_ok st" using system_reachable_peer_recovery[OF reach] by simp
  have rto: "relocation_target_ok (sys_routing st)"
    by (rule system_reachable_relocation_target_ok[OF reach])
  have sa: "srv_serving (sys_routing st) \<subseteq> srv_assigned (sys_routing st)"
    by (rule system_reachable_serving_assigned[OF reach])
  have quiet: "sys_replications st = Map.empty \<and> sys_acked_writes st = {}"
    if "\<not> rt_primary_mode (sys_tracker st)"
    using replica_mode_writes_nothing(2,3)[OF reach that] by simp
  have accepted: "w \<in> sys_accepted_writes st"
    if "w \<in> dom (sys_replications st) \<union> sys_acked_writes st" for w
    using wr that by (auto simp: system_write_receipts_ok_def)
  have primary_done: "lcp_has_processed (pes_lcp (sys_primary st)) (wr_seq_no w)"
    if "w \<in> dom (sys_replications st) \<union> sys_acked_writes st" for w
    using pp accepted[OF that] by (simp add: system_primary_processed_ok_def)
  have untracked: "a \<notin> rt_tracked (sys_tracker st)" if "a \<notin> sys_used_allocations st" for a
    using used that
    by (auto simp: system_used_ok_def system_allocation_ids_def known_allocation_ids_def)
  have serving_tracked: "srv_serving (sys_routing st) \<subseteq> rt_tracked (sys_tracker st)"
    if "rt_primary_mode (sys_tracker st)"
    using sco that by (auto simp: system_started_copies_ok_def started_primary_mode_ok_def)
  have ready_tracked: "s \<in> rt_tracked (sys_tracker st)"
    if "rt_primary_mode (sys_tracker st)" "s \<in> routing_recovering (sys_routing st)"
      "sys_recoveries st s = Some rr" "recovery_ready rr" for s rr
    using sco that by (auto simp: system_started_copies_ok_def started_primary_mode_ok_def)
  have not_retired: "s \<notin> sys_retired_allocations st" if "s \<in> covered_copies st" for s
    using retired_copy_never_started[OF reach] that
    by (auto simp: covered_copies_def routing_recovering_def system_initializing_copies_def)
  note frame = acked_copies_ok_frame[OF inv]
  note shrink = acked_copies_ok_shrink[OF inv quiet]
  show ?thesis
    using step
  proof (cases rule: system_step.cases)
    case (sys_mark_primary_applied w)
    let ?rop = "mark_primary_applied (system_replication_targets st)
                  (system_unavailable_in_sync st)
                  (sampled_replication_operation (pes_msu (sys_primary st)))"
    have st': "st' = st\<lparr>sys_replications := (sys_replications st)(w \<mapsto> ?rop)\<rparr>"
      using sys_mark_primary_applied by simp
    have on: "rt_primary_mode (sys_tracker st)"
    proof (rule ccontr)
      assume "\<not> rt_primary_mode (sys_tracker st)"
      from replica_mode_writes_nothing(1)[OF reach this] sys_mark_primary_applied(2)
      show False by simp
    qed
    have cov: "covered_copies st' = covered_copies st"
      using st' by (simp add: covered_copies_def)
    have pr: "copy_has_processed st' s w0 = copy_has_processed st s w0" for s w0
      using st' by (simp add: copy_has_processed_def)
    have tg: "s \<in> rop_targets ?rop" if "s \<in> covered_copies st" for s
      using that serving_tracked[OF on] sa
      by (auto simp: covered_copies_def routing_recovering_def mark_primary_applied_fields
                     system_replication_targets_def)
    show ?thesis
    proof (rule frame)
      fix w0 rop' assume r: "sys_replications st' w0 = Some rop'"
      show "(\<exists>rop. sys_replications st w0 = Some rop \<and> rop_targets rop' = rop_targets rop)
            \<or> (\<forall>s \<in> covered_copies st'. s \<in> rop_targets rop' \<or> copy_has_processed st' s w0)"
      proof (cases "w0 = w")
        case True
        with r st' have "rop' = ?rop" by simp
        with tg cov show ?thesis by auto
      next
        case False
        with r st' show ?thesis by simp
      qed
    qed (use st' cov pr in auto)
  next
    case (sys_ack_write w)
    obtain rop where r: "sys_replications st w = Some rop" and ma: "replication_may_ack rop"
      using system_ack_ok_operation[OF sys_ack_write(2)] by blast
    have ok: "replication_copies_ok st w rop" using rok r by (simp add: system_replication_ok_def)
    have wf: "replication_operation_well_formed rop"
      using ok by (simp add: replication_copies_ok_def)
    have proc: "copy_has_processed st s w" if s: "s \<in> covered_copies st" for s
      using acked_copies_okD(1)[OF inv r s]
    proof
      assume t: "s \<in> rop_targets rop"
      from replication_may_ack_resolved(1)[OF ma wf] t
      have "rop_copies rop s = Some Copy_replicated \<or> rop_copies rop s = Some Copy_removed"
        by blast
      then show ?thesis
      proof
        assume "rop_copies rop s = Some Copy_replicated"
        with ok show ?thesis unfolding replication_copies_ok_def by blast
      next
        assume "rop_copies rop s = Some Copy_removed"
        with ok have "s \<in> sys_retired_allocations st"
          unfolding replication_copies_ok_def by blast
        with not_retired[OF s] show ?thesis by contradiction
      qed
    next
      assume "copy_has_processed st s w"
      then show ?thesis .
    qed
    have flds: "sys_replications st' = sys_replications st"
      "sys_acked_writes st' = insert w (sys_acked_writes st)"
      using sys_ack_write(1) by simp_all
    have cov: "covered_copies st' = covered_copies st"
      using sys_ack_write(1) by (simp add: covered_copies_def)
    have pr: "copy_has_processed st' s w0 = copy_has_processed st s w0" for s w0
      using sys_ack_write(1) by (simp add: copy_has_processed_def)
    show ?thesis
    proof (rule frame)
      fix w0 assume "w0 \<in> sys_acked_writes st'"
      then have "w0 = w \<or> w0 \<in> sys_acked_writes st" using flds by simp
      then show "w0 \<in> sys_acked_writes st
                 \<or> (\<forall>s \<in> covered_copies st'. copy_has_processed st' s w0)"
        using proc cov pr by auto
    qed (use flds cov pr in auto)
  next
    case (sys_recovery_initiate_tracking aid rr tracker')
    note f = initiate_tracking_fields[OF sys_recovery_initiate_tracking(9)]
    have flds: "sys_routing st' = sys_routing st" "sys_primary_aid st' = sys_primary_aid st"
      "sys_replications st' = sys_replications st" "sys_acked_writes st' = sys_acked_writes st"
      "rt_tracked (sys_tracker st') = insert aid (rt_tracked (sys_tracker st))"
      using sys_recovery_initiate_tracking(1) f(1) by simp_all
    have rep: "sys_replicas st' s =
                 (if s = aid then replica_engine_of_primary (sys_primary st)
                    (rt_global_checkpoint (sys_tracker st)) (res_translog (sys_replicas st aid))
                  else sys_replicas st s)" for s
      using sys_recovery_initiate_tracking(1) by simp
    show ?thesis
    proof (rule frame)
      fix s w assume s: "s \<in> covered_copies st'"
        and d: "w \<in> dom (sys_replications st') \<union> sys_acked_writes st'"
      from d flds have d0: "w \<in> dom (sys_replications st) \<union> sys_acked_writes st" by simp
      show "(s \<in> covered_copies st
             \<and> (copy_has_processed st s w \<longrightarrow> copy_has_processed st' s w))
            \<or> copy_has_processed st' s w"
      proof (cases "s = aid")
        case True
        then show ?thesis
          using primary_done[OF d0] rep[of aid]
          by (simp add: copy_has_processed_def replica_engine_of_primary_def)
      next
        case False
        then have "s \<in> covered_copies st" using s flds by (auto simp: covered_copies_def)
        moreover have "copy_has_processed st' s w = copy_has_processed st s w"
          using False rep[of s] by (simp add: copy_has_processed_def)
        ultimately show ?thesis by simp
      qed
    qed (use flds in simp_all)
  next
    case (sys_relocation_complete_handoff rel source)
    have st': "st' = system_complete_relocation_handoff source (rel_target rel) st"
      using sys_relocation_complete_handoff by simp
    have flds: "sys_routing st' = sys_routing st" "sys_primary_aid st' = Some (rel_target rel)"
      "sys_replications st' = sys_replications st" "sys_acked_writes st' = sys_acked_writes st"
      "rt_tracked (sys_tracker st') = rt_tracked (sys_tracker st)"
      using st' by (simp_all add: system_complete_relocation_handoff_def)
    have rep: "sys_replicas st' s =
                 (if s = source then replica_engine_of_primary (sys_primary st)
                    (rt_global_checkpoint (sys_tracker st)) (res_translog (sys_replicas st source))
                  else sys_replicas st s)" for s
      using st' by (simp add: system_complete_relocation_handoff_def)
    show ?thesis
    proof (rule frame)
      fix s w assume s: "s \<in> covered_copies st'"
        and d: "w \<in> dom (sys_replications st') \<union> sys_acked_writes st'"
      from d flds have d0: "w \<in> dom (sys_replications st) \<union> sys_acked_writes st" by simp
      show "(s \<in> covered_copies st
             \<and> (copy_has_processed st s w \<longrightarrow> copy_has_processed st' s w))
            \<or> copy_has_processed st' s w"
      proof (cases "s = source")
        case True
        then show ?thesis
          using primary_done[OF d0] rep[of source]
          by (simp add: copy_has_processed_def replica_engine_of_primary_def)
      next
        case False
        then have "s \<in> covered_copies st"
          using s flds sys_relocation_complete_handoff(4) by (auto simp: covered_copies_def)
        moreover have "copy_has_processed st' s w = copy_has_processed st s w"
          using False rep[of s] by (simp add: copy_has_processed_def)
        ultimately show ?thesis by simp
      qed
    qed (use flds in simp_all)
  next
    case (sys_replica_write w rop aid needs_refresh)
    show ?thesis
      by (rule shrink)
         (use sys_replica_write in
            \<open>auto simp: covered_copies_def copy_has_processed_def
                       replica_apply_step_keeps_processed\<close>)
  next
    case (sys_replica_after_write_sync aid w awa loc)
    show ?thesis
      by (rule shrink)
         (use sys_replica_after_write_sync in \<open>auto simp: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_replica_translog_sync aid loc)
    show ?thesis
      by (rule shrink)
         (use sys_replica_translog_sync in \<open>auto simp: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have st': "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    show ?thesis
      by (rule shrink)
         (simp_all add: st' covered_copies_def copy_has_processed_def
                        system_apply_replica_permit_preserves_tracker
                        system_apply_replica_permit_preserves_replication
                        system_apply_replica_permit_preserves_receipts
                        system_apply_replica_permit_preserves_allocation_fields
                        system_apply_replica_permit_keeps_replica_lcp)
  next
    case (sys_primary_write_locked req pt)
    show ?thesis
      by (rule shrink)
         (use sys_primary_write_locked in
            \<open>simp_all add: covered_copies_def copy_has_processed_def
                           system_apply_primary_write_preserves_tracker
                           system_apply_primary_write_preserves_replication
                           system_apply_primary_write_preserves_receipt_fields
                           system_apply_primary_write_preserves_allocation_fields\<close>)
  next
    case (sys_replica_respond_success w rop aid awa rop')
    have t: "rop_targets rop' = rop_targets rop"
      using sys_replica_respond_success(7) by (auto simp: record_replica_response_Some)
    show ?thesis
      by (rule acked_copies_ok_rop_update[OF inv sys_replica_respond_success(3) t])
         (use sys_replica_respond_success in \<open>auto simp: covered_copies_def\<close>)
  next
    case (sys_replication_record_failure w rop aid rop')
    have t: "rop_targets rop' = rop_targets rop"
      using sys_replication_record_failure(3) by (auto simp: record_replica_response_Some)
    show ?thesis
      by (rule acked_copies_ok_rop_update[OF inv sys_replication_record_failure(2) t])
         (use sys_replication_record_failure in \<open>auto simp: covered_copies_def\<close>)
  next
    case (sys_replication_no_longer_primary w rop aid rop')
    have t: "rop_targets rop' = rop_targets rop"
      using sys_replication_no_longer_primary(3) by (auto simp: fail_no_longer_primary_Some)
    show ?thesis
      by (rule acked_copies_ok_rop_update[OF inv sys_replication_no_longer_primary(2) t])
         (use sys_replication_no_longer_primary in \<open>auto simp: covered_copies_def\<close>)
  next
    case (sys_replication_complete_mark_stale w rop aid rop')
    have t: "rop_targets rop' = rop_targets rop"
      using sys_replication_complete_mark_stale(3) by (auto simp: complete_mark_stale_Some)
    show ?thesis
      by (rule acked_copies_ok_rop_update[OF inv sys_replication_complete_mark_stale(2) t])
         (use sys_replication_complete_mark_stale in \<open>auto simp: covered_copies_def\<close>)
  next
    case (sys_replication_complete_fail_shard w rop aid rop')
    have t: "rop_targets rop' = rop_targets rop"
      using sys_replication_complete_fail_shard(3) by (auto simp: complete_fail_shard_Some)
    show ?thesis
      by (rule acked_copies_ok_rop_update[OF inv sys_replication_complete_fail_shard(2) t])
         (use sys_replication_complete_fail_shard in \<open>auto simp: covered_copies_def\<close>)
  next
    case (sys_recovery_mark_in_sync aid rr tracker' waiting)
    note f = begin_mark_tracked[OF sys_recovery_mark_in_sync(9)]
    show ?thesis
      by (rule shrink)
         (use sys_recovery_mark_in_sync f in \<open>simp_all add: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_recovery_fail aid rr)
    show ?thesis
      by (rule shrink)
         (use sys_recovery_fail in \<open>simp_all add: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_relocation_start_handoff rel source tracker')
    note f = handoff_tracked[OF disjI1[OF sys_relocation_start_handoff(10)]]
    show ?thesis
      by (rule shrink)
         (use sys_relocation_start_handoff f in
            \<open>simp_all add: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_relocation_abort_handoff rel tracker' permits')
    note f = handoff_tracked[OF disjI2[OF sys_relocation_abort_handoff(4)]]
    show ?thesis
      by (rule shrink)
         (use sys_relocation_abort_handoff f in
            \<open>simp_all add: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
    note f = notify_tracked[OF sys_tracker_lcp_may_notify(2)]
    show ?thesis
      by (rule shrink)
         (use sys_tracker_lcp_may_notify f in
            \<open>simp_all add: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_tracker_update_from_master version tracker')
    have mono: "rt_tracked tracker' \<subseteq> rt_tracked (sys_tracker st)"
      if "rt_primary_mode (sys_tracker st)"
      by (rule update_from_master_tracked_mono[OF sys_tracker_update_from_master(2) that])
    show ?thesis
      by (rule shrink)
         (use sys_tracker_update_from_master mono in
            \<open>auto simp: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_tracker_activate_primary primary_aid local_checkpoint tracker')
    have off: "\<not> rt_primary_mode (sys_tracker st)"
      using activate_primary_mode_mode(1)[OF sys_tracker_activate_primary(2)] .
    show ?thesis
      by (rule shrink) (use sys_tracker_activate_primary off in \<open>simp_all add: copy_has_processed_def\<close>)
  next
    case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
    have off: "\<not> rt_primary_mode (sys_tracker st)"
      using activate_primary_mode_mode(1)[OF sys_promotion_activate(8)] .
    show ?thesis
      by (rule shrink) (use sys_promotion_activate off in \<open>simp_all add: copy_has_processed_def\<close>)
  next
    case (sys_master_initialize_replica p aid)
    have nt: "aid \<notin> rt_tracked (sys_tracker st)"
      using untracked sys_master_initialize_replica(5) by blast
    note ir = initialize_replica_routing(2)[of aid "sys_routing st"]
    show ?thesis
      by (rule shrink)
         (use sys_master_initialize_replica nt ir in
            \<open>auto simp: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_master_start_relocation source target)
    have nt: "target \<notin> rt_tracked (sys_tracker st)"
      using untracked sys_master_start_relocation(9) by blast
    note sp = start_primary_relocation_routing(2,4)[of target "sys_routing st"]
    show ?thesis
      by (rule shrink)
         (use sys_master_start_relocation nt sp in
            \<open>auto simp: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_master_initialize_primary aid)
    show ?thesis
      by (rule shrink)
         (use sys_master_initialize_primary in
            \<open>auto simp: covered_copies_def copy_has_processed_def routing_recovering_def\<close>)
  next
    case (sys_master_initialize_existing_primary aid)
    show ?thesis
      by (rule shrink)
         (use sys_master_initialize_existing_primary in
            \<open>auto simp: covered_copies_def copy_has_processed_def routing_recovering_def\<close>)
  next
    case (sys_master_start_replica aid rr)
    have init: "aid \<in> routing_initializing (sys_routing st)"
      using sys_master_start_replica by (simp add: system_initializing_copies_routing)
    have rec: "aid \<in> routing_recovering (sys_routing st)"
      using init sys_master_start_replica(4) by (simp add: routing_recovering_def)
    have tr: "aid \<in> rt_tracked (sys_tracker st)" if "rt_primary_mode (sys_tracker st)"
      using ready_tracked[OF that rec sys_master_start_replica(5)] sys_master_start_replica(6)
      by (simp add: recovery_ready_def)
    note sr = start_replica_routing(2)[OF init]
    show ?thesis
      by (rule shrink)
         (use sys_master_start_replica rec tr sr in
            \<open>auto simp: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_master_start_primary aid)
    have init: "aid \<in> routing_initializing (sys_routing st)"
      using sys_master_start_primary by (simp add: system_initializing_copies_routing)
    note sr = start_replica_routing(2)[OF init]
    show ?thesis
      by (rule shrink)
         (use sys_master_start_primary sr in
            \<open>auto simp: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_master_complete_relocation target rr)
    obtain s0 where s0: "srv_primary (sys_routing st) = Some s0"
      using sys_master_complete_relocation by auto
    have ra: "routing_assigned_ok (sys_routing st)"
      using sco by (simp add: system_started_copies_ok_def)
    note cr = complete_primary_relocation_routing[OF s0 sys_master_complete_relocation(2) ra rto]
    show ?thesis
      by (rule shrink)
         (use sys_master_complete_relocation cr in
            \<open>auto simp: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_fail_shard_copy aid choice modify_step outcome)
    note fr = fail_and_promote_routing(3)[where aid = aid and c = choice and m = modify_step
                and oc = outcome and R = "sys_routing st"]
    note fc = fail_and_promote_recovering(1)[where aid = aid and c = choice and m = modify_step
                and oc = outcome and R = "sys_routing st"]
    show ?thesis
      by (rule shrink)
         (use sys_fail_shard_copy fr fc in \<open>auto simp: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_fail_node_copies aids choice modify_step outcome)
    note fr = fail_node_copies_routing(2,5)[where aids = aids and choice = choice
                and m = modify_step and oc = outcome and R = "sys_routing st"]
    show ?thesis
      by (rule shrink)
         (use sys_fail_node_copies fr in \<open>auto simp: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_unassign_shard_copy aid modify_step outcome)
    note ur = unassign_shard_copy_routing(2,4)[where aid = aid and m = modify_step
                and oc = outcome and R = "sys_routing st", OF sys_unassign_shard_copy(2)]
    show ?thesis
      by (rule shrink)
         (use sys_unassign_shard_copy ur in \<open>auto simp: covered_copies_def copy_has_processed_def\<close>)
  next
    case (sys_start_promotion aid)
    show ?thesis
      using sys_start_promotion by (simp add: acked_copies_ok_def system_hand_over_primary_def)
  next
    case (sys_recover_from_store aid)
    show ?thesis
      using sys_recover_from_store by (simp add: acked_copies_ok_def system_recover_from_store_def)
  next
    case (sys_restart_from_store aid locs)
    show ?thesis
      using sys_restart_from_store
      by (simp add: acked_copies_ok_def system_restart_from_store_def)
  next
    case (sys_crash_primary p)
    show ?thesis using sys_crash_primary by (simp add: acked_copies_ok_def)
  qed ((rule shrink; simp add: covered_copies_def copy_has_processed_def
                               system_set_cs_observer_def)+)
qed

theorem system_reachable_acked_copies_ok:
  "system_reachable st \<Longrightarrow> acked_copies_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using acked_copies_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_acked_copies_ok by blast
qed

subsection \<open>Theorems\<close>

text \<open>
  Every started copy other than the acting primary has processed every
  acked write, and so has every initializing copy the acting primary
  tracks, other than the routing's primary.
\<close>

theorem acked_write_on_started_copies:
  assumes "system_reachable st" and "w \<in> sys_acked_writes st"
    and "s \<in> srv_serving (sys_routing st)" and "sys_primary_aid st \<noteq> Some s"
  shows "copy_has_processed st s w"
proof -
  have "s \<in> covered_copies st" using assms(3,4) by (auto simp: covered_copies_def)
  with acked_copies_okD(2)[OF system_reachable_acked_copies_ok[OF assms(1)] assms(2)]
  show ?thesis by blast
qed

theorem acked_write_on_tracked_copies:
  assumes "system_reachable st" and "w \<in> sys_acked_writes st"
    and "s \<in> system_initializing_copies st" and "srv_primary (sys_routing st) \<noteq> Some s"
    and "s \<in> rt_tracked (sys_tracker st)" and "sys_primary_aid st \<noteq> Some s"
  shows "copy_has_processed st s w"
proof -
  have "s \<in> covered_copies st"
    using assms(3-6)
    by (auto simp: covered_copies_def routing_recovering_def system_initializing_copies_def)
  with acked_copies_okD(2)[OF system_reachable_acked_copies_ok[OF assms(1)] assms(2)]
  show ?thesis by blast
qed

text \<open>
  A takeover by a started copy of the acting primary's line keeps every
  acked write and every kept write: the copy processed each acked write,
  and a copy of the line covers each write it processed and each kept
  write (M110).
\<close>

theorem takeover_keeps_acked_writes:
  assumes reach: "system_reachable st" and serving: "r \<in> srv_serving (sys_routing st)"
    and other: "sys_primary_aid st \<noteq> Some r" and line: "r \<in> sys_line_copies st"
  shows "sys_acked_writes st \<union> sys_kept_writes st
           \<subseteq> sys_kept_writes (system_hand_over_primary r st)"
proof
  fix w assume w: "w \<in> sys_acked_writes st \<union> sys_kept_writes st"
  have kept': "sys_kept_writes (system_hand_over_primary r st) =
                 {w \<in> sys_history st. engine_covers_write (sys_history st) (sys_replicas st r) w}"
    by (simp add: system_hand_over_primary_def takeover_kept_writes_def)
  from w have "w \<in> sys_acked_writes st \<or> w \<in> sys_kept_writes st" by blast
  then have "w \<in> sys_history st \<and> engine_covers_write (sys_history st) (sys_replicas st r) w"
  proof
    assume a: "w \<in> sys_acked_writes st"
    have p: "copy_has_processed st r w"
      by (rule acked_write_on_started_copies[OF reach a serving other])
    have "engine_covers_write (sys_history st) (sys_replicas st r) w"
      by (rule line_copy_covers_acked_writes[OF reach line a p])
    moreover have "w \<in> sys_history st"
      using system_reachable_history_sets_ok[OF reach] a by (auto simp: system_history_sets_ok_def)
    ultimately show ?thesis by simp
  next
    assume k: "w \<in> sys_kept_writes st"
    have "engine_covers_write (sys_history st) (sys_replicas st r) w"
      by (rule line_copy_covers_kept_writes[OF reach line k])
    moreover have "w \<in> sys_history st"
      using system_reachable_line_base_ok[OF reach] k by (auto simp: system_line_base_ok_def)
    ultimately show ?thesis by simp
  qed
  then show "w \<in> sys_kept_writes (system_hand_over_primary r st)" by (simp add: kept')
qed

end
