theory Started_Copies
  imports System
begin

section \<open>The acting primary replicates to every started copy\<close>

text \<open>
  M111 (FIDELITY_GAPS A9). In primary mode the acting primary's tracker tracks
  every copy the master has started, so each write's replication operation
  targets every started copy other than the acting primary. This rests on two
  of Java's orders (\<open>System\<close>, M111): a copy is retired only once the master
  has it neither in-sync nor initializing, and primary mode activates only once
  the tracker holds the master's in-sync copies.

  The invariant follows the initializing copies other than the routing's
  primary too. They have a recovery only while the acting primary's pending
  term is the routing's term, and none while an acting primary is still a
  replica; once that recovery is finalized the tracker tracks them, so the
  master starts only tracked copies.
\<close>

subsection \<open>Routing views\<close>

definition routing_recovering :: "shard_routing_view \<Rightarrow> allocation_id set" where
  "routing_recovering R = routing_initializing R - set_option (srv_primary R)"

definition routing_known :: "shard_routing_view \<Rightarrow> allocation_id set" where
  "routing_known R = rt_in_sync (srv_tracker R) \<union> routing_initializing R"

definition routing_assigned_ok :: "shard_routing_view \<Rightarrow> bool" where
  "routing_assigned_ok R \<longleftrightarrow>
     srv_serving R \<subseteq> srv_assigned R
     \<and> (\<forall>t. srv_relocation_target R = Some t \<longrightarrow> t \<in> srv_assigned R)"

lemma system_initializing_copies_routing:
  "system_initializing_copies st = routing_initializing (sys_routing st)"
  by (simp add: system_initializing_copies_def)

lemma routing_recovering_known: "routing_recovering R \<subseteq> routing_known R"
  by (auto simp: routing_recovering_def routing_known_def)

lemma routing_views_cluster [simp]:
  "routing_recovering (R\<lparr>srv_cluster := c\<rparr>) = routing_recovering R"
  "routing_known (R\<lparr>srv_cluster := c\<rparr>) = routing_known R"
  "routing_assigned_ok (R\<lparr>srv_cluster := c\<rparr>) = routing_assigned_ok R"
  by (simp_all add: routing_recovering_def routing_known_def routing_assigned_ok_def)

lemma fail_shard_copy_routing:
  "routing_known (fail_shard_copy aid m oc R) \<subseteq> routing_known R"
  "routing_assigned_ok R \<Longrightarrow> routing_assigned_ok (fail_shard_copy aid m oc R)"
  using in_sync_after_removal_subset[of aid R] fail_shard_copy_initializing[of aid m oc R]
  by (auto simp: fail_shard_copy_def routing_known_def routing_assigned_ok_def
                 relocation_after_removal_def split: if_splits)

lemma fail_shard_copy_primary_initializing:
  assumes "srv_primary R = Some aid" and "copy_failure_applies aid m oc R"
  shows "routing_initializing (fail_shard_copy aid m oc R) = {}"
  using assms
  by (auto simp: fail_shard_copy_def copy_failure_applies_def copies_failed_with_def)

lemma fail_shard_copy_recovering:
  "routing_recovering (fail_shard_copy aid m oc R) \<subseteq> routing_recovering R"
proof (cases "copy_failure_applies aid m oc R \<and> srv_primary R = Some aid")
  case True
  then have "routing_initializing (fail_shard_copy aid m oc R) = {}"
    using fail_shard_copy_primary_initializing by blast
  then show ?thesis by (auto simp: routing_recovering_def)
next
  case False
  then have "srv_primary (fail_shard_copy aid m oc R) = srv_primary R"
    by (auto simp: fail_shard_copy_def copy_failure_applies_def)
  with fail_shard_copy_initializing[of aid m oc R] show ?thesis
    by (auto simp: routing_recovering_def)
qed

lemma fail_and_promote_routing:
  "routing_known (fail_and_promote aid c m oc R) \<subseteq> routing_known R"
  "routing_assigned_ok R \<Longrightarrow> routing_assigned_ok (fail_and_promote aid c m oc R)"
  "srv_serving (fail_and_promote aid c m oc R) \<subseteq> srv_serving R"
  using fail_shard_copy_routing[where aid = aid and m = m and oc = oc and R = R]
    fail_shard_copy_shrinks(1)[of aid m oc R]
  by (simp_all add: routing_known_def routing_assigned_ok_def)

lemma fail_and_promote_recovering:
  "routing_recovering (fail_and_promote aid c m oc R) \<subseteq> routing_recovering R"
  "srv_primary_term R < srv_primary_term (fail_and_promote aid c m oc R) \<Longrightarrow>
     routing_recovering (fail_and_promote aid c m oc R) = {}"
proof -
  have act: "routing_recovering (fail_and_promote aid c m oc R) = {}"
    if "active_primary_fails aid m oc R"
  proof -
    from that have "routing_initializing (fail_shard_copy aid m oc R) = {}"
      by (intro fail_shard_copy_primary_initializing) (simp_all add: active_primary_fails_def)
    then show ?thesis by (auto simp: routing_recovering_def)
  qed
  show "routing_recovering (fail_and_promote aid c m oc R) \<subseteq> routing_recovering R"
  proof (cases "active_primary_fails aid m oc R")
    case True
    then show ?thesis using act by simp
  next
    case False
    then have "fail_and_promote aid c m oc R = fail_shard_copy aid m oc R"
      by (simp add: fail_and_promote_def)
    then show ?thesis using fail_shard_copy_recovering by simp
  qed
  show "routing_recovering (fail_and_promote aid c m oc R) = {}"
    if "srv_primary_term R < srv_primary_term (fail_and_promote aid c m oc R)"
  proof -
    from that have "active_primary_fails aid m oc R"
      by (simp add: fail_and_promote_primary(2) split: if_splits)
    then show ?thesis by (rule act)
  qed
qed

lemma fail_copies_in_turn_routing:
  "routing_known (fail_copies_in_turn aids choice m oc R) \<subseteq> routing_known R
   \<and> routing_recovering (fail_copies_in_turn aids choice m oc R) \<subseteq> routing_recovering R
   \<and> (srv_primary_term R < srv_primary_term (fail_copies_in_turn aids choice m oc R) \<longrightarrow>
        routing_recovering (fail_copies_in_turn aids choice m oc R) = {})
   \<and> (routing_assigned_ok R \<longrightarrow> routing_assigned_ok (fail_copies_in_turn aids choice m oc R))"
proof (induction aids arbitrary: R)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  define s1 where "s1 = fail_and_promote x (choice x) m oc R"
  define F where "F = fail_copies_in_turn xs choice m oc s1"
  have F: "fail_copies_in_turn (x # xs) choice m oc R = F"
    by (simp add: F_def s1_def)
  note IH = Cons.IH[of s1, folded F_def]
  have k1: "routing_known s1 \<subseteq> routing_known R"
    unfolding s1_def by (rule fail_and_promote_routing(1))
  have r1: "routing_recovering s1 \<subseteq> routing_recovering R"
    unfolding s1_def by (rule fail_and_promote_recovering(1))
  have t1: "srv_primary_term R < srv_primary_term s1 \<Longrightarrow> routing_recovering s1 = {}"
    unfolding s1_def by (rule fail_and_promote_recovering(2))
  have tm1: "srv_primary_term R \<le> srv_primary_term s1"
    unfolding s1_def by (rule fail_and_promote_term(1))
  have a1: "routing_assigned_ok R \<Longrightarrow> routing_assigned_ok s1"
    unfolding s1_def by (rule fail_and_promote_routing(2))
  from IH have kF: "routing_known F \<subseteq> routing_known s1"
    and rF: "routing_recovering F \<subseteq> routing_recovering s1"
    and tF: "srv_primary_term s1 < srv_primary_term F \<Longrightarrow> routing_recovering F = {}"
    and aF: "routing_assigned_ok s1 \<Longrightarrow> routing_assigned_ok F"
    by simp_all
  have tR: "routing_recovering F = {}" if lt: "srv_primary_term R < srv_primary_term F"
  proof (cases "srv_primary_term R < srv_primary_term s1")
    case True
    with t1 rF show ?thesis by simp
  next
    case False
    with tm1 have "srv_primary_term s1 = srv_primary_term R" by simp
    with lt show ?thesis by (intro tF) simp
  qed
  show ?case
    unfolding F
  proof (intro conjI impI)
    show "routing_known F \<subseteq> routing_known R" using kF k1 by (rule subset_trans)
    show "routing_recovering F \<subseteq> routing_recovering R" using rF r1 by (rule subset_trans)
    show "routing_recovering F = {}" if "srv_primary_term R < srv_primary_term F"
      using that by (rule tR)
    show "routing_assigned_ok F" if "routing_assigned_ok R"
      using a1[OF that] by (rule aF)
  qed
qed

lemma fail_node_copies_routing:
  "routing_known (fail_node_copies aids choice m oc R) \<subseteq> routing_known R"
  "routing_recovering (fail_node_copies aids choice m oc R) \<subseteq> routing_recovering R"
  "srv_primary_term R < srv_primary_term (fail_node_copies aids choice m oc R) \<Longrightarrow>
     routing_recovering (fail_node_copies aids choice m oc R) = {}"
  "routing_assigned_ok R \<Longrightarrow> routing_assigned_ok (fail_node_copies aids choice m oc R)"
  "srv_serving (fail_node_copies aids choice m oc R) \<subseteq> srv_serving R"
proof -
  define F where "F = fail_copies_in_turn aids choice m oc R"
  have eq: "routing_known (fail_node_copies aids choice m oc R) = routing_known F"
    "routing_recovering (fail_node_copies aids choice m oc R) = routing_recovering F"
    "routing_assigned_ok (fail_node_copies aids choice m oc R) = routing_assigned_ok F"
    "srv_serving (fail_node_copies aids choice m oc R) = srv_serving F"
    "srv_primary_term (fail_node_copies aids choice m oc R) =
       min (srv_primary_term F) (Suc (srv_primary_term R))"
    by (simp_all add: fail_node_copies_def F_def Let_def routing_known_def routing_recovering_def
                      routing_assigned_ok_def)
  note P = fail_copies_in_turn_routing[where aids = aids and choice = choice and m = m and oc = oc
             and R = R, folded F_def]
  have S: "srv_serving F \<subseteq> srv_serving R"
    using fail_copies_in_turn_props[where aids = aids and choice = choice and modify_step = m
            and outcome = oc and st = R]
    by (simp add: F_def)
  show "routing_known (fail_node_copies aids choice m oc R) \<subseteq> routing_known R"
    "routing_recovering (fail_node_copies aids choice m oc R) \<subseteq> routing_recovering R"
    "routing_assigned_ok R \<Longrightarrow> routing_assigned_ok (fail_node_copies aids choice m oc R)"
    "srv_serving (fail_node_copies aids choice m oc R) \<subseteq> srv_serving R"
    using P S by (simp_all add: eq)
  show "routing_recovering (fail_node_copies aids choice m oc R) = {}"
    if "srv_primary_term R < srv_primary_term (fail_node_copies aids choice m oc R)"
    using that P by (simp add: eq)
qed

lemma unassign_shard_copy_routing:
  assumes "srv_primary R \<noteq> Some aid"
  shows "routing_known (unassign_shard_copy aid m oc R) \<subseteq> routing_known R"
    and "routing_recovering (unassign_shard_copy aid m oc R) \<subseteq> routing_recovering R"
    and "routing_assigned_ok R \<Longrightarrow> routing_assigned_ok (unassign_shard_copy aid m oc R)"
    and "srv_serving (unassign_shard_copy aid m oc R) \<subseteq> srv_serving R"
  using assms in_sync_after_removal_subset[of aid R]
  by (auto simp: unassign_shard_copy_def routing_known_def routing_recovering_def
                 routing_assigned_ok_def copies_failed_with_def relocation_after_removal_def
           split: if_splits)

lemma start_replica_routing:
  assumes "aid \<in> routing_initializing R"
  shows "routing_known (start_replica aid R) \<subseteq> routing_known R"
    and "routing_recovering (start_replica aid R) \<subseteq> routing_recovering R"
    and "routing_assigned_ok R \<Longrightarrow> routing_assigned_ok (start_replica aid R)"
  using assms
  by (auto simp: routing_known_def routing_recovering_def routing_assigned_ok_def)

lemma initialize_replica_routing:
  "routing_known (initialize_replica aid R) \<subseteq> routing_known R \<union> {aid}"
  "routing_recovering (initialize_replica aid R) \<subseteq> routing_recovering R \<union> {aid}"
  "routing_assigned_ok R \<Longrightarrow> routing_assigned_ok (initialize_replica aid R)"
  by (auto simp: routing_known_def routing_recovering_def routing_assigned_ok_def)

lemma start_primary_relocation_routing:
  "routing_known (start_primary_relocation t R) \<subseteq> routing_known R \<union> {t}"
  "routing_recovering (start_primary_relocation t R) \<subseteq> routing_recovering R \<union> {t}"
  "routing_assigned_ok R \<Longrightarrow> routing_assigned_ok (start_primary_relocation t R)"
  "srv_serving (start_primary_relocation t R) = srv_serving R"
  "srv_primary_term (start_primary_relocation t R) = srv_primary_term R"
  by (auto simp: start_primary_relocation_def routing_known_def routing_recovering_def
                 routing_assigned_ok_def)

lemma initialize_primary_routing:
  assumes "started_primary_ok R" and "srv_primary R = None"
  shows "routing_known (initialize_primary aid R) \<subseteq> routing_known R \<union> {aid}"
    and "routing_recovering (initialize_primary aid R) = {}"
    and "routing_assigned_ok R \<Longrightarrow> routing_assigned_ok (initialize_primary aid R)"
  using assms
  by (auto simp: started_primary_ok_def routing_known_def routing_recovering_def
                 routing_assigned_ok_def)

lemma initialize_existing_primary_routing:
  assumes "started_primary_ok R" and "srv_primary R = None"
    and "aid \<in> rt_in_sync (srv_tracker R)"
  shows "routing_known (initialize_existing_primary aid R) \<subseteq> routing_known R"
    and "routing_recovering (initialize_existing_primary aid R) = {}"
    and "routing_assigned_ok R \<Longrightarrow> routing_assigned_ok (initialize_existing_primary aid R)"
  using assms
  by (auto simp: started_primary_ok_def routing_known_def routing_recovering_def
                 routing_assigned_ok_def)

lemma complete_primary_relocation_routing:
  assumes "srv_primary R = Some s" and "srv_relocation_target R = Some t"
    and "routing_assigned_ok R" and "relocation_target_ok R"
  shows "routing_known (complete_primary_relocation R) \<subseteq> routing_known R"
    and "routing_recovering (complete_primary_relocation R) \<subseteq> routing_recovering R"
    and "routing_assigned_ok (complete_primary_relocation R)"
    and "srv_serving (complete_primary_relocation R) = insert t (srv_serving R - {s})"
    and "t \<in> routing_initializing R"
  using assms
  by (auto simp: complete_primary_relocation_def routing_known_def routing_recovering_def
                 routing_assigned_ok_def relocation_target_ok_def
                 add_in_sync_def clear_pending_in_sync_def remove_from_in_sync_def)

subsection \<open>Tracker steps\<close>

lemma notify_tracked:
  assumes "update_local_checkpoint_may_notify a lc T = Some T'"
  shows "rt_tracked T' = rt_tracked T" and "rt_primary_mode T' = rt_primary_mode T"
  using assms
  by (auto simp: update_local_checkpoint_may_notify_def update_local_checkpoint_def
                 add_in_sync_def clear_pending_in_sync_def advance_global_checkpoint_def Let_def
           split: if_splits)

lemma begin_mark_tracked:
  assumes "begin_mark_allocation_in_sync a lc T = Some (T', waiting)"
  shows "rt_tracked T' = rt_tracked T" and "rt_primary_mode T' = rt_primary_mode T"
  using assms
  by (auto simp: begin_mark_allocation_in_sync_def update_local_checkpoint_def
                 add_in_sync_def clear_pending_in_sync_def mark_pending_in_sync_def
                 advance_global_checkpoint_def Let_def
           split: if_splits)

lemma interrupt_tracked [simp]:
  "rt_tracked (interrupt_pending_in_sync_wait a T) = rt_tracked T"
  "rt_primary_mode (interrupt_pending_in_sync_wait a T) = rt_primary_mode T"
  by (simp_all add: interrupt_pending_in_sync_wait_def clear_pending_in_sync_def
                    advance_global_checkpoint_def)

lemma handoff_tracked:
  assumes "start_relocation_handoff T = Some T' \<or> abort_relocation_handoff T = Some T'"
  shows "rt_tracked T' = rt_tracked T" and "rt_primary_mode T' = rt_primary_mode T"
  using assms
  by (auto simp: start_relocation_handoff_def abort_relocation_handoff_def split: if_splits)

lemma activate_primary_tracked:
  assumes "activate_primary_mode a lc T = Some T'"
  shows "rt_tracked T' = insert a (rt_tracked T)"
  using assms
  by (auto simp: activate_primary_mode_def update_local_checkpoint_def add_in_sync_def
                 clear_pending_in_sync_def advance_global_checkpoint_def
           split: if_splits)

lemma remove_in_sync_tracked [simp]:
  "rt_tracked (remove_in_sync a T) = rt_tracked T - {a}"
  "rt_primary_mode (remove_in_sync a T) = rt_primary_mode T"
  by (simp_all add: remove_in_sync_def)

lemma update_from_master_tracked:
  assumes step: "update_from_master v ins ini T = Some T'" and mode: "rt_primary_mode T"
  shows "rt_tracked T \<inter> (ins \<union> ini) \<subseteq> rt_tracked T'"
proof (cases "v \<le> rt_applied_cluster_state_version T")
  case True
  with step have "T' = T" by (simp add: update_from_master_def)
  then show ?thesis by simp
next
  case False
  obtain t1 removed where
    rm: "remove_unknown_allocations (ins \<union> ini) T = (t1, removed)"
    by (cases "remove_unknown_allocations (ins \<union> ini) T") auto
  have t1: "rt_tracked T \<inter> (ins \<union> ini) \<subseteq> rt_tracked t1"
    "rt_primary_mode t1 = rt_primary_mode T"
    using rm by (auto simp: remove_unknown_allocations_def Let_def)
  from step False rm t1 mode show ?thesis
    by (auto simp: update_from_master_def Let_def add_initializing_ids_primary_def
                   advance_global_checkpoint_def
             split: if_splits)
qed

subsection \<open>The invariant\<close>

definition recovery_ready :: "peer_recovery \<Rightarrow> bool" where
  "recovery_ready rr \<longleftrightarrow> prc_phase rr = Recovery_finalized \<or> prc_phase rr = Recovery_done"

definition started_retired_ok :: "system_state \<Rightarrow> bool" where
  "started_retired_ok st \<longleftrightarrow>
     sys_retired_allocations st \<inter> routing_known (sys_routing st) = {}"

definition started_term_ok :: "system_state \<Rightarrow> bool" where
  "started_term_ok st \<longleftrightarrow>
     (\<forall>s \<in> routing_recovering (sys_routing st). sys_recoveries st s \<noteq> None \<longrightarrow>
        srv_primary_term (sys_routing st) \<le> pts_pending (sys_terms st))"

definition started_replica_mode_ok :: "system_state \<Rightarrow> bool" where
  "started_replica_mode_ok st \<longleftrightarrow>
     (\<not> rt_primary_mode (sys_tracker st) \<longrightarrow>
        (sys_primary_aid st \<noteq> None \<longrightarrow>
           (\<forall>s \<in> routing_recovering (sys_routing st). sys_recoveries st s = None))
        \<and> sys_replications st = Map.empty
        \<and> sys_accepted_writes st = {} \<and> sys_acked_writes st = {})"

definition started_primary_mode_ok :: "system_state \<Rightarrow> bool" where
  "started_primary_mode_ok st \<longleftrightarrow>
     (rt_primary_mode (sys_tracker st) \<longrightarrow>
        srv_serving (sys_routing st) \<subseteq> rt_tracked (sys_tracker st)
        \<and> (\<forall>a. sys_primary_aid st = Some a \<longrightarrow> a \<in> routing_known (sys_routing st) \<longrightarrow>
              a \<in> rt_tracked (sys_tracker st))
        \<and> (\<forall>s \<in> routing_recovering (sys_routing st). \<forall>rr. sys_recoveries st s = Some rr \<longrightarrow>
              recovery_ready rr \<longrightarrow> s \<in> rt_tracked (sys_tracker st))
        \<and> (\<forall>t \<in> rel_target ` set_option (sys_relocation st).
              t \<in> routing_known (sys_routing st) \<longrightarrow> t \<in> rt_tracked (sys_tracker st)))"

definition system_started_copies_ok :: "system_state \<Rightarrow> bool" where
  "system_started_copies_ok st \<longleftrightarrow>
     started_retired_ok st \<and> routing_assigned_ok (sys_routing st) \<and> started_term_ok st
     \<and> started_replica_mode_ok st \<and> started_primary_mode_ok st"

lemma system_started_copies_ok_initial:
  "system_started_copies_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_started_copies_ok_def started_retired_ok_def started_term_ok_def
                started_replica_mode_ok_def started_primary_mode_ok_def routing_assigned_ok_def
                system_initial_def shard_routing_initial_def replication_tracker_initial_def)

lemma started_copies_ok_frame:
  assumes inv: "system_started_copies_ok st"
    and si: "srv_serving (sys_routing st) \<subseteq> rt_in_sync (srv_tracker (sys_routing st))"
    and R1: "sys_retired_allocations st' \<inter> routing_known (sys_routing st')
               \<subseteq> sys_retired_allocations st \<inter> routing_known (sys_routing st)"
    and R2: "routing_assigned_ok (sys_routing st) \<Longrightarrow> routing_assigned_ok (sys_routing st')"
    and B: "\<And>s. s \<in> routing_recovering (sys_routing st') \<Longrightarrow> sys_recoveries st' s \<noteq> None \<Longrightarrow>
              s \<in> routing_recovering (sys_routing st) \<and> sys_recoveries st s \<noteq> None
              \<and> srv_primary_term (sys_routing st') \<le> srv_primary_term (sys_routing st)
              \<and> pts_pending (sys_terms st) \<le> pts_pending (sys_terms st')"
    and M1: "\<not> rt_primary_mode (sys_tracker st') \<Longrightarrow> \<not> rt_primary_mode (sys_tracker st)"
    and M2: "\<not> rt_primary_mode (sys_tracker st') \<Longrightarrow> sys_primary_aid st' \<noteq> None \<Longrightarrow>
               sys_primary_aid st \<noteq> None"
    and M3: "\<not> rt_primary_mode (sys_tracker st') \<Longrightarrow>
               sys_replications st' = sys_replications st
               \<and> sys_accepted_writes st' = sys_accepted_writes st
               \<and> sys_acked_writes st' = sys_acked_writes st"
    and P1: "rt_primary_mode (sys_tracker st') \<Longrightarrow> rt_primary_mode (sys_tracker st)"
    and P2: "rt_primary_mode (sys_tracker st') \<Longrightarrow>
               rt_tracked (sys_tracker st) \<inter> routing_known (sys_routing st)
                 \<subseteq> rt_tracked (sys_tracker st')"
    and P3: "rt_primary_mode (sys_tracker st') \<Longrightarrow>
               srv_serving (sys_routing st') - srv_serving (sys_routing st)
                 \<subseteq> rt_tracked (sys_tracker st')"
    and P4: "\<And>a. rt_primary_mode (sys_tracker st') \<Longrightarrow> sys_primary_aid st' = Some a \<Longrightarrow>
               a \<in> routing_known (sys_routing st') \<Longrightarrow>
               (sys_primary_aid st = Some a \<and> a \<in> routing_known (sys_routing st))
               \<or> a \<in> rt_tracked (sys_tracker st')"
    and P5: "\<And>s rr'. rt_primary_mode (sys_tracker st') \<Longrightarrow>
               s \<in> routing_recovering (sys_routing st') \<Longrightarrow>
               sys_recoveries st' s = Some rr' \<Longrightarrow> recovery_ready rr' \<Longrightarrow>
               (s \<in> routing_recovering (sys_routing st)
                \<and> (\<exists>rr. sys_recoveries st s = Some rr \<and> recovery_ready rr))
               \<or> s \<in> rt_tracked (sys_tracker st')"
    and P6: "\<And>t. rt_primary_mode (sys_tracker st') \<Longrightarrow>
               t \<in> rel_target ` set_option (sys_relocation st') \<Longrightarrow>
               t \<in> routing_known (sys_routing st') \<Longrightarrow>
               (t \<in> rel_target ` set_option (sys_relocation st)
                \<and> t \<in> routing_known (sys_routing st))
               \<or> t \<in> rt_tracked (sys_tracker st')"
  shows "system_started_copies_ok st'"
proof -
  from inv have I1: "started_retired_ok st" and I2: "routing_assigned_ok (sys_routing st)"
    and I3: "started_term_ok st" and I4: "started_replica_mode_ok st"
    and I5: "started_primary_mode_ok st"
    by (simp_all add: system_started_copies_ok_def)
  have G1: "started_retired_ok st'"
    using I1 R1 by (auto simp: started_retired_ok_def)
  have G2: "routing_assigned_ok (sys_routing st')" by (rule R2[OF I2])
  have G3: "started_term_ok st'"
    unfolding started_term_ok_def
  proof (intro ballI impI)
    fix s assume s: "s \<in> routing_recovering (sys_routing st')"
      and r: "sys_recoveries st' s \<noteq> None"
    from B[OF s r] have s0: "s \<in> routing_recovering (sys_routing st)" "sys_recoveries st s \<noteq> None"
      and t1: "srv_primary_term (sys_routing st') \<le> srv_primary_term (sys_routing st)"
      and t2: "pts_pending (sys_terms st) \<le> pts_pending (sys_terms st')"
      by simp_all
    from I3 s0 have "srv_primary_term (sys_routing st) \<le> pts_pending (sys_terms st)"
      unfolding started_term_ok_def by blast
    with t1 t2 show "srv_primary_term (sys_routing st') \<le> pts_pending (sys_terms st')"
      by linarith
  qed
  have G4: "started_replica_mode_ok st'"
    unfolding started_replica_mode_ok_def
  proof (intro impI)
    assume nm: "\<not> rt_primary_mode (sys_tracker st')"
    have nm0: "\<not> rt_primary_mode (sys_tracker st)" by (rule M1[OF nm])
    from I4 nm0 have
      none: "sys_primary_aid st \<noteq> None \<Longrightarrow>
               (\<forall>s \<in> routing_recovering (sys_routing st). sys_recoveries st s = None)"
      and w: "sys_replications st = Map.empty" "sys_accepted_writes st = {}"
        "sys_acked_writes st = {}"
      by (simp_all add: started_replica_mode_ok_def)
    have "\<forall>s \<in> routing_recovering (sys_routing st'). sys_recoveries st' s = None"
      if p: "sys_primary_aid st' \<noteq> None"
    proof
      fix s assume s: "s \<in> routing_recovering (sys_routing st')"
      have old: "s \<in> routing_recovering (sys_routing st) \<and> sys_recoveries st s \<noteq> None"
        if r: "sys_recoveries st' s \<noteq> None"
        using B[OF s r] by simp
      have all: "\<forall>s \<in> routing_recovering (sys_routing st). sys_recoveries st s = None"
        by (rule none[OF M2[OF nm p]])
      show "sys_recoveries st' s = None"
      proof (rule ccontr)
        assume r: "sys_recoveries st' s \<noteq> None"
        from old[OF r] have s0: "s \<in> routing_recovering (sys_routing st)"
          and r0: "sys_recoveries st s \<noteq> None" by simp_all
        from all s0 have "sys_recoveries st s = None" by (rule bspec)
        with r0 show False by contradiction
      qed
    qed
    with M3[OF nm] w
    show "(sys_primary_aid st' \<noteq> None \<longrightarrow>
             (\<forall>s \<in> routing_recovering (sys_routing st'). sys_recoveries st' s = None))
          \<and> sys_replications st' = Map.empty
          \<and> sys_accepted_writes st' = {} \<and> sys_acked_writes st' = {}"
      by simp
  qed
  have G5: "started_primary_mode_ok st'"
    unfolding started_primary_mode_ok_def
  proof (intro impI conjI)
    assume m: "rt_primary_mode (sys_tracker st')"
    have m0: "rt_primary_mode (sys_tracker st)" by (rule P1[OF m])
    from I5 m0 have
      c1: "srv_serving (sys_routing st) \<subseteq> rt_tracked (sys_tracker st)"
      and c2: "\<And>a. sys_primary_aid st = Some a \<Longrightarrow> a \<in> routing_known (sys_routing st) \<Longrightarrow>
                 a \<in> rt_tracked (sys_tracker st)"
      and c3: "\<And>s rr. s \<in> routing_recovering (sys_routing st) \<Longrightarrow>
                 sys_recoveries st s = Some rr \<Longrightarrow> recovery_ready rr \<Longrightarrow>
                 s \<in> rt_tracked (sys_tracker st)"
      and c4: "\<And>t. t \<in> rel_target ` set_option (sys_relocation st) \<Longrightarrow>
                 t \<in> routing_known (sys_routing st) \<Longrightarrow> t \<in> rt_tracked (sys_tracker st)"
      by (auto simp: started_primary_mode_ok_def)
    have tk: "a \<in> rt_tracked (sys_tracker st')"
      if "a \<in> rt_tracked (sys_tracker st)" "a \<in> routing_known (sys_routing st)" for a
      using P2[OF m] that by blast
    show "srv_serving (sys_routing st') \<subseteq> rt_tracked (sys_tracker st')"
    proof
      fix a assume a: "a \<in> srv_serving (sys_routing st')"
      show "a \<in> rt_tracked (sys_tracker st')"
      proof (cases "a \<in> srv_serving (sys_routing st)")
        case True
        with c1 si have "a \<in> rt_tracked (sys_tracker st)" "a \<in> routing_known (sys_routing st)"
          by (auto simp: routing_known_def)
        then show ?thesis by (rule tk)
      next
        case False
        with a P3[OF m] show ?thesis by blast
      qed
    qed
    show "\<forall>a. sys_primary_aid st' = Some a \<longrightarrow> a \<in> routing_known (sys_routing st') \<longrightarrow>
            a \<in> rt_tracked (sys_tracker st')"
      using P4[OF m] c2 tk by blast
    show "\<forall>s \<in> routing_recovering (sys_routing st'). \<forall>rr. sys_recoveries st' s = Some rr \<longrightarrow>
            recovery_ready rr \<longrightarrow> s \<in> rt_tracked (sys_tracker st')"
      using P5[OF m] c3 tk routing_recovering_known by blast
    show "\<forall>t \<in> rel_target ` set_option (sys_relocation st').
            t \<in> routing_known (sys_routing st') \<longrightarrow> t \<in> rt_tracked (sys_tracker st')"
      using P6[OF m] c4 tk by blast
  qed
  show ?thesis using G1 G2 G3 G4 G5 by (simp add: system_started_copies_ok_def)
qed

text \<open>
  A step of the master that changes only the routing, with the ids it adds in
  \<open>N\<close>: fresh ones, which no state other than the routing mentions.
\<close>

lemma started_copies_ok_routing_step:
  assumes inv: "system_started_copies_ok st"
    and si: "srv_serving (sys_routing st) \<subseteq> rt_in_sync (srv_tracker (sys_routing st))"
    and fields: "sys_retired_allocations st' = sys_retired_allocations st"
      "sys_tracker st' = sys_tracker st" "sys_primary_aid st' = sys_primary_aid st"
      "sys_terms st' = sys_terms st" "sys_recoveries st' = sys_recoveries st"
      "sys_relocation st' = sys_relocation st" "sys_replications st' = sys_replications st"
      "sys_accepted_writes st' = sys_accepted_writes st"
      "sys_acked_writes st' = sys_acked_writes st"
    and K: "routing_known (sys_routing st') \<subseteq> routing_known (sys_routing st) \<union> N"
    and RC: "routing_recovering (sys_routing st') \<subseteq> routing_recovering (sys_routing st) \<union> N"
    and N: "\<And>a. a \<in> N \<Longrightarrow> a \<notin> sys_retired_allocations st \<and> sys_recoveries st a = None
              \<and> sys_primary_aid st \<noteq> Some a \<and> a \<notin> rel_target ` set_option (sys_relocation st)"
    and T: "srv_primary_term (sys_routing st) < srv_primary_term (sys_routing st') \<Longrightarrow>
              routing_recovering (sys_routing st') = {}"
    and A: "routing_assigned_ok (sys_routing st) \<Longrightarrow> routing_assigned_ok (sys_routing st')"
    and S: "rt_primary_mode (sys_tracker st) \<Longrightarrow>
              srv_serving (sys_routing st') - srv_serving (sys_routing st)
                \<subseteq> rt_tracked (sys_tracker st)"
  shows "system_started_copies_ok st'"
proof (rule started_copies_ok_frame[OF inv si])
  show "sys_retired_allocations st' \<inter> routing_known (sys_routing st')
          \<subseteq> sys_retired_allocations st \<inter> routing_known (sys_routing st)"
    using K N fields(1) by blast
  show "routing_assigned_ok (sys_routing st')" if "routing_assigned_ok (sys_routing st)"
    using that by (rule A)
  show "s \<in> routing_recovering (sys_routing st) \<and> sys_recoveries st s \<noteq> None
        \<and> srv_primary_term (sys_routing st') \<le> srv_primary_term (sys_routing st)
        \<and> pts_pending (sys_terms st) \<le> pts_pending (sys_terms st')"
    if s: "s \<in> routing_recovering (sys_routing st')" and r: "sys_recoveries st' s \<noteq> None" for s
  proof -
    have "srv_primary_term (sys_routing st') \<le> srv_primary_term (sys_routing st)"
    proof (rule ccontr)
      assume "\<not> srv_primary_term (sys_routing st') \<le> srv_primary_term (sys_routing st)"
      then have "routing_recovering (sys_routing st') = {}" by (intro T) simp
      with s show False by simp
    qed
    then show ?thesis using s r RC N fields by auto
  qed
  show "s \<in> routing_recovering (sys_routing st)
          \<and> (\<exists>rr. sys_recoveries st s = Some rr \<and> recovery_ready rr)
        \<or> s \<in> rt_tracked (sys_tracker st')"
    if "s \<in> routing_recovering (sys_routing st')" "sys_recoveries st' s = Some rr'"
      "recovery_ready rr'" for s rr'
    using that RC N fields by auto
  show "sys_primary_aid st = Some a \<and> a \<in> routing_known (sys_routing st)
        \<or> a \<in> rt_tracked (sys_tracker st')"
    if "sys_primary_aid st' = Some a" "a \<in> routing_known (sys_routing st')" for a
    using that K N fields by auto
  show "t \<in> rel_target ` set_option (sys_relocation st) \<and> t \<in> routing_known (sys_routing st)
        \<or> t \<in> rt_tracked (sys_tracker st')"
    if "t \<in> rel_target ` set_option (sys_relocation st')" "t \<in> routing_known (sys_routing st')"
    for t
    using that K N fields by auto
  show "srv_serving (sys_routing st') - srv_serving (sys_routing st) \<subseteq> rt_tracked (sys_tracker st')"
    if "rt_primary_mode (sys_tracker st')"
    using S that fields by simp
qed (use fields in simp_all)

lemma system_step_preserves_started_copies_ok:
  assumes inv: "system_started_copies_ok st" and reach: "system_reachable st"
    and step: "system_step st st'"
  shows "system_started_copies_ok st'"
proof -
  have si: "srv_serving (sys_routing st) \<subseteq> rt_in_sync (srv_tracker (sys_routing st))"
    using system_reachable_serving_in_sync[OF reach] by (simp add: system_serving_in_sync_ok_def)
  have trk: "tracker_tracking_ok (sys_tracker st)"
    using system_reachable_tracking_ok[OF reach] by (simp add: system_tracking_ok_def)
  have used: "system_used_ok st" using system_reachable_peer_recovery[OF reach] by simp
  have spo: "started_primary_ok (sys_routing st)"
    by (rule system_reachable_started_primary_ok[OF reach])
  have rto: "relocation_target_ok (sys_routing st)"
    by (rule system_reachable_relocation_target_ok[OF reach])
  have relok: "system_relocation_ok st" by (rule system_reachable_relocation_ok[OF reach])
  from inv have I1: "started_retired_ok st" and I2: "routing_assigned_ok (sys_routing st)"
    and I3: "started_term_ok st" and I4: "started_replica_mode_ok st"
    and I5: "started_primary_mode_ok st"
    by (simp_all add: system_started_copies_ok_def)
  have fresh: "sys_recoveries st a = None \<and> sys_primary_aid st \<noteq> Some a
                 \<and> a \<notin> rel_target ` set_option (sys_relocation st)"
    if "a \<notin> sys_used_allocations st" for a
    using used that by (auto simp: system_used_ok_def system_allocation_ids_def)
  have mode_of_rop: "rt_primary_mode (sys_tracker st)" if "sys_replications st w = Some rop" for w rop
    using I4 that by (auto simp: started_replica_mode_ok_def)
  have mode_of_acc: "rt_primary_mode (sys_tracker st)" if "w \<in> sys_accepted_writes st" for w
    using I4 that by (auto simp: started_replica_mode_ok_def)
  have in_sync_tracked: "rt_in_sync (sys_tracker st) \<subseteq> rt_tracked (sys_tracker st)"
    using trk by (simp add: tracker_tracking_ok_def)
  have c2: "a \<in> rt_tracked (sys_tracker st)"
    if "rt_primary_mode (sys_tracker st)" "sys_primary_aid st = Some a"
      "a \<in> routing_known (sys_routing st)" for a
    using I5 that by (auto simp: started_primary_mode_ok_def)
  have c3: "s \<in> rt_tracked (sys_tracker st)"
    if "rt_primary_mode (sys_tracker st)" "s \<in> routing_recovering (sys_routing st)"
      "sys_recoveries st s = Some rr" "recovery_ready rr" for s rr
    using I5 that by (auto simp: started_primary_mode_ok_def)
  have c4: "t \<in> rt_tracked (sys_tracker st)"
    if "rt_primary_mode (sys_tracker st)" "t \<in> rel_target ` set_option (sys_relocation st)"
      "t \<in> routing_known (sys_routing st)" for t
    using I5 that by (auto simp: started_primary_mode_ok_def)
  note frame = started_copies_ok_frame[OF inv si]
  note routing_step = started_copies_ok_routing_step[OF inv si]
  show ?thesis
    using step
  proof (cases rule: system_step.cases)
    case (sys_mark_primary_applied w)
    have on: "rt_primary_mode (sys_tracker st)" using mode_of_acc sys_mark_primary_applied by blast
    show ?thesis by (rule frame) (use sys_mark_primary_applied on in simp_all)
  next
    case (sys_master_initialize_replica p aid)
    show ?thesis
      by (rule routing_step[where N = "{aid}"])
         (use sys_master_initialize_replica fresh initialize_replica_routing in auto)
  next
    case (sys_recovery_start aid source)
    let ?rr = "peer_recovery_initial source (srv_relocation_target (sys_routing st) = Some aid)"
    have nr: "\<not> recovery_ready ?rr"
      by (simp add: recovery_ready_def peer_recovery_initial_def)
    show ?thesis
      unfolding system_started_copies_ok_def
    proof (intro conjI)
      show "started_retired_ok st'" using I1 sys_recovery_start by (simp add: started_retired_ok_def)
      show "routing_assigned_ok (sys_routing st')" using I2 sys_recovery_start by simp
      show "started_term_ok st'" using I3 sys_recovery_start by (auto simp: started_term_ok_def)
      show "started_replica_mode_ok st'"
        using sys_recovery_start by (simp add: started_replica_mode_ok_def)
      show "started_primary_mode_ok st'"
        using I5 sys_recovery_start nr by (auto simp: started_primary_mode_ok_def)
    qed
  next
    case (sys_recovery_initiate_tracking aid rr tracker')
    note f = initiate_tracking_fields[OF sys_recovery_initiate_tracking(9)]
    show ?thesis
      by (rule frame)
         (use sys_recovery_initiate_tracking f in \<open>auto simp: recovery_ready_def split: if_splits\<close>)
  next
    case (sys_recovery_mark_in_sync aid rr tracker' waiting)
    note f = begin_mark_tracked[OF sys_recovery_mark_in_sync(9)]
    have flds: "sys_routing st' = sys_routing st"
      "sys_retired_allocations st' = sys_retired_allocations st"
      "sys_terms st' = sys_terms st" "sys_primary_aid st' = sys_primary_aid st"
      "sys_relocation st' = sys_relocation st" "sys_replications st' = sys_replications st"
      "sys_accepted_writes st' = sys_accepted_writes st"
      "sys_acked_writes st' = sys_acked_writes st" "sys_tracker st' = tracker'"
      using sys_recovery_mark_in_sync(1) by simp_all
    have rec: "sys_recoveries st s \<noteq> None" if "sys_recoveries st' s \<noteq> None" for s
      using that sys_recovery_mark_in_sync(1,2) by (cases "s = aid") simp_all
    have ready: "sys_recoveries st s = Some rr'"
      if "sys_recoveries st' s = Some rr'" "recovery_ready rr'" for s rr'
      using that sys_recovery_mark_in_sync(1)
      by (cases "s = aid") (auto simp: recovery_ready_def)
    show ?thesis
      by (rule frame) (use flds f rec ready in auto)
  next
    case (sys_recovery_finalize aid rr)
    have tracked: "aid \<in> rt_tracked (sys_tracker st)"
      using sys_recovery_finalize in_sync_tracked by auto
    show ?thesis
      by (rule frame) (use sys_recovery_finalize tracked in \<open>auto split: if_splits\<close>)
  next
    case (sys_recovery_done aid rr)
    show ?thesis
      by (rule frame) (use sys_recovery_done in \<open>auto simp: recovery_ready_def split: if_splits\<close>)
  next
    case (sys_recovery_fail aid rr)
    show ?thesis
      by (rule frame) (use sys_recovery_fail in \<open>auto simp: recovery_ready_def split: if_splits\<close>)
  next
    case (sys_master_start_replica aid rr)
    have init: "aid \<in> routing_initializing (sys_routing st)"
      using sys_master_start_replica by (simp add: system_initializing_copies_routing)
    have tracked: "aid \<in> rt_tracked (sys_tracker st)" if "rt_primary_mode (sys_tracker st)"
      using c3[OF that, of aid rr] init sys_master_start_replica
      by (simp add: routing_recovering_def recovery_ready_def)
    show ?thesis
      by (rule routing_step[where N = "{}"])
         (use sys_master_start_replica start_replica_routing[OF init] tracked in auto)
  next
    case (sys_start_promotion aid)
    have norec: "sys_recoveries st s = None" if "s \<in> routing_recovering (sys_routing st)" for s
    proof (rule ccontr)
      assume "sys_recoveries st s \<noteq> None"
      with I3 that have "srv_primary_term (sys_routing st) \<le> pts_pending (sys_terms st)"
        unfolding started_term_ok_def by blast
      with sys_start_promotion show False by simp
    qed
    show ?thesis
      unfolding system_started_copies_ok_def
    proof (intro conjI)
      show "started_retired_ok st'"
        using I1 sys_start_promotion
        by (simp add: started_retired_ok_def system_hand_over_primary_def)
      show "routing_assigned_ok (sys_routing st')"
        using I2 sys_start_promotion by (simp add: system_hand_over_primary_def)
      show "started_term_ok st'"
        using I3 sys_start_promotion by (simp add: started_term_ok_def system_hand_over_primary_def)
      show "started_replica_mode_ok st'"
        using norec sys_start_promotion
        by (simp add: started_replica_mode_ok_def system_hand_over_primary_def)
      show "started_primary_mode_ok st'"
        using sys_start_promotion
        by (simp add: started_primary_mode_ok_def system_hand_over_primary_def)
    qed
  next
    case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
    have off: "\<not> rt_primary_mode (sys_tracker st)"
      using activate_primary_mode_mode(1)[OF sys_promotion_activate(8)] .
    have on: "rt_primary_mode tracker'"
      using activate_primary_mode_mode(2)[OF sys_promotion_activate(8)]
        notify_tracked(2)[OF sys_promotion_activate(9)] by simp
    have tr: "rt_tracked tracker' = insert aid (rt_tracked (sys_tracker st))"
      using activate_primary_tracked[OF sys_promotion_activate(8)]
        notify_tracked(1)[OF sys_promotion_activate(9)] by simp
    have norec: "sys_recoveries st s = None" if "s \<in> routing_recovering (sys_routing st)" for s
      using I4 off sys_promotion_activate that by (auto simp: started_replica_mode_ok_def)
    have norel: "sys_relocation st = None"
      using relok off by (cases "sys_relocation st") (auto simp: system_relocation_ok_def)
    have serv: "srv_serving (sys_routing st) \<subseteq> rt_tracked tracker'"
      using si sys_promotion_activate(6) in_sync_tracked tr by auto
    show ?thesis
      unfolding system_started_copies_ok_def
    proof (intro conjI)
      show "started_retired_ok st'" using I1 sys_promotion_activate by (simp add: started_retired_ok_def)
      show "routing_assigned_ok (sys_routing st')" using I2 sys_promotion_activate by simp
      show "started_term_ok st'"
        using norec sys_promotion_activate by (simp add: started_term_ok_def)
      show "started_replica_mode_ok st'"
        using sys_promotion_activate on by (simp add: started_replica_mode_ok_def)
      show "started_primary_mode_ok st'"
        using sys_promotion_activate on tr serv norec norel
        by (auto simp: started_primary_mode_ok_def)
    qed
  next
    case (sys_master_start_relocation source target)
    show ?thesis
      by (rule routing_step[where N = "{target}"])
         (use sys_master_start_relocation fresh start_primary_relocation_routing in auto)
  next
    case (sys_relocation_block_operations source target rr permits')
    have tgt: "target \<in> rt_tracked (sys_tracker st)"
      using sys_relocation_block_operations in_sync_tracked by auto
    show ?thesis
      by (rule frame) (use sys_relocation_block_operations tgt in auto)
  next
    case (sys_relocation_drain rel permits')
    show ?thesis by (rule frame) (use sys_relocation_drain in auto)
  next
    case (sys_relocation_start_handoff rel source tracker')
    note f = handoff_tracked[OF disjI1[OF sys_relocation_start_handoff(10)]]
    show ?thesis
      by (rule frame) (use sys_relocation_start_handoff f in auto)
  next
    case (sys_relocation_complete_handoff rel source)
    have on: "rt_primary_mode (sys_tracker st)"
      using relok sys_relocation_complete_handoff by (simp add: system_relocation_ok_def)
    have tgt: "rel_target rel \<in> rt_tracked (sys_tracker st)"
      if "rel_target rel \<in> routing_known (sys_routing st)"
      using c4[OF on] that sys_relocation_complete_handoff by auto
    show ?thesis
      by (rule frame)
         (use sys_relocation_complete_handoff on tgt in
            \<open>auto simp: system_complete_relocation_handoff_def\<close>)
  next
    case (sys_relocation_abort_handoff rel tracker' permits')
    note f = handoff_tracked[OF disjI2[OF sys_relocation_abort_handoff(4)]]
    show ?thesis
      by (rule frame) (use sys_relocation_abort_handoff f in auto)
  next
    case (sys_master_complete_relocation target rr)
    obtain s where s: "srv_primary (sys_routing st) = Some s"
      using sys_master_complete_relocation by auto
    note cr = complete_primary_relocation_routing[OF s sys_master_complete_relocation(2) I2 rto]
    note cf = complete_primary_relocation_fields[OF s sys_master_complete_relocation(2)]
    have tracked: "target \<in> rt_tracked (sys_tracker st)" if "rt_primary_mode (sys_tracker st)"
      using c2[OF that] cr(5) sys_master_complete_relocation by (simp add: routing_known_def)
    show ?thesis
      by (rule routing_step[where N = "{}"])
         (use sys_master_complete_relocation cr cf tracked in auto)
  next
    case (sys_master_initialize_primary aid)
    note ip = initialize_primary_routing[OF spo sys_master_initialize_primary(2)]
    show ?thesis
      by (rule routing_step[where N = "{aid}"])
         (use sys_master_initialize_primary fresh ip in auto)
  next
    case (sys_master_initialize_existing_primary aid)
    note ip = initialize_existing_primary_routing[OF spo sys_master_initialize_existing_primary(2)
                sys_master_initialize_existing_primary(4)]
    show ?thesis
      by (rule routing_step[where N = "{}"])
         (use sys_master_initialize_existing_primary ip in auto)
  next
    case (sys_recover_from_store aid)
    have norec: "routing_recovering (sys_routing st) = {}"
      using spo sys_recover_from_store
      by (auto simp: started_primary_ok_def routing_recovering_def system_initializing_copies_def)
    show ?thesis
      unfolding system_started_copies_ok_def
    proof (intro conjI)
      show "started_retired_ok st'"
        using I1 sys_recover_from_store
        by (simp add: started_retired_ok_def system_recover_from_store_def)
      show "routing_assigned_ok (sys_routing st')"
        using I2 sys_recover_from_store by (simp add: system_recover_from_store_def)
      show "started_term_ok st'"
        using sys_recover_from_store
        by (simp add: started_term_ok_def system_recover_from_store_def primary_terms_initial_def)
      show "started_replica_mode_ok st'"
        using norec sys_recover_from_store
        by (simp add: started_replica_mode_ok_def system_recover_from_store_def)
      show "started_primary_mode_ok st'"
        using sys_recover_from_store
        by (simp add: started_primary_mode_ok_def system_recover_from_store_def
                      replication_tracker_initial_def)
    qed
  next
    case (sys_restart_from_store aid locs)
    have norec: "routing_recovering (sys_routing st) = {}"
      using spo sys_restart_from_store
      by (auto simp: started_primary_ok_def routing_recovering_def system_initializing_copies_def)
    show ?thesis
      unfolding system_started_copies_ok_def
    proof (intro conjI)
      show "started_retired_ok st'"
        using I1 sys_restart_from_store
        by (simp add: started_retired_ok_def system_restart_from_store_def)
      show "routing_assigned_ok (sys_routing st')"
        using I2 sys_restart_from_store by (simp add: system_restart_from_store_def)
      show "started_term_ok st'"
        using sys_restart_from_store
        by (simp add: started_term_ok_def system_restart_from_store_def primary_terms_initial_def)
      show "started_replica_mode_ok st'"
        using norec sys_restart_from_store
        by (simp add: started_replica_mode_ok_def system_restart_from_store_def)
      show "started_primary_mode_ok st'"
        using sys_restart_from_store
        by (simp add: started_primary_mode_ok_def system_restart_from_store_def
                      replication_tracker_initial_def)
    qed
  next
    case (sys_master_start_primary aid)
    have init: "aid \<in> routing_initializing (sys_routing st)"
      using sys_master_start_primary by (simp add: system_initializing_copies_routing)
    have tracked: "aid \<in> rt_tracked (sys_tracker st)" if "rt_primary_mode (sys_tracker st)"
      using c2[OF that] init sys_master_start_primary by (simp add: routing_known_def)
    show ?thesis
      by (rule routing_step[where N = "{}"])
         (use sys_master_start_primary start_replica_routing[OF init] tracked in auto)
  next
    case (sys_fail_shard_copy aid choice modify_step outcome)
    note fr = fail_and_promote_routing[where aid = aid and c = choice and m = modify_step
                and oc = outcome and R = "sys_routing st"]
    note fc = fail_and_promote_recovering[where aid = aid and c = choice and m = modify_step
                and oc = outcome and R = "sys_routing st"]
    show ?thesis
      by (rule routing_step[where N = "{}"]) (use sys_fail_shard_copy fr fc in auto)
  next
    case (sys_fail_node_copies aids choice modify_step outcome)
    note fr = fail_node_copies_routing[where aids = aids and choice = choice and m = modify_step
                and oc = outcome and R = "sys_routing st"]
    show ?thesis
      by (rule routing_step[where N = "{}"]) (use sys_fail_node_copies fr in auto)
  next
    case (sys_unassign_shard_copy aid modify_step outcome)
    note ur = unassign_shard_copy_routing[where aid = aid and m = modify_step and oc = outcome
                and R = "sys_routing st", OF sys_unassign_shard_copy(2)]
    show ?thesis
      by (rule routing_step[where N = "{}"]) (use sys_unassign_shard_copy ur in auto)
  next
    case (sys_crash_primary p)
    show ?thesis
      unfolding system_started_copies_ok_def
    proof (intro conjI)
      show "started_retired_ok st'" using I1 sys_crash_primary by (simp add: started_retired_ok_def)
      show "routing_assigned_ok (sys_routing st')" using I2 sys_crash_primary by simp
      show "started_term_ok st'" using I3 sys_crash_primary by (simp add: started_term_ok_def)
      show "started_replica_mode_ok st'"
        using sys_crash_primary by (simp add: started_replica_mode_ok_def)
      show "started_primary_mode_ok st'"
        using sys_crash_primary
        by (simp add: started_primary_mode_ok_def replication_tracker_initial_def)
    qed
  next
    case (sys_primary_write_locked req pt)
    show ?thesis
      by (rule frame)
         (use sys_primary_write_locked in
            \<open>simp_all add: system_apply_primary_write_preserves_tracker
                           system_apply_primary_write_preserves_recovery
                           system_apply_primary_write_preserves_replication
                           system_apply_primary_write_preserves_terms
                           system_apply_primary_write_preserves_receipt_fields
                           system_apply_primary_write_preserves_allocation_fields
                           system_apply_primary_write_preserves_permits\<close>)
  next
    case (sys_ack_write w)
    have on: "rt_primary_mode (sys_tracker st)"
      using sys_ack_write mode_of_rop by (auto simp: system_ack_ok_def split: option.splits)
    show ?thesis by (rule frame) (use sys_ack_write on in simp_all)
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have st': "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    show ?thesis
      by (rule frame)
         (simp_all add: st' system_apply_replica_permit_preserves_tracker
                        system_apply_replica_permit_preserves_recovery
                        system_apply_replica_permit_preserves_replication
                        system_apply_replica_permit_preserves_terms
                        system_apply_replica_permit_preserves_receipts
                        system_apply_replica_permit_preserves_allocation_fields
                        system_apply_replica_permit_preserves_relocation)
  next
    case (sys_replica_respond_success w rop aid awa rop')
    have on: "rt_primary_mode (sys_tracker st)" using sys_replica_respond_success mode_of_rop by blast
    show ?thesis by (rule frame) (use sys_replica_respond_success on in simp_all)
  next
    case (sys_replication_record_failure w rop aid rop')
    have on: "rt_primary_mode (sys_tracker st)" using sys_replication_record_failure mode_of_rop by blast
    show ?thesis by (rule frame) (use sys_replication_record_failure on in simp_all)
  next
    case (sys_replication_no_longer_primary w rop aid rop')
    have on: "rt_primary_mode (sys_tracker st)"
      using sys_replication_no_longer_primary mode_of_rop by blast
    show ?thesis by (rule frame) (use sys_replication_no_longer_primary on in simp_all)
  next
    case (sys_replication_complete_mark_stale w rop aid rop')
    have on: "rt_primary_mode (sys_tracker st)" using mode_of_rop sys_replication_complete_mark_stale by blast
    have out: "aid \<notin> routing_known (sys_routing st)"
      using sys_replication_complete_mark_stale
      by (simp add: routing_known_def system_initializing_copies_routing)
    show ?thesis
      by (rule frame) (use sys_replication_complete_mark_stale on out in auto)
  next
    case (sys_replication_complete_fail_shard w rop aid rop')
    have on: "rt_primary_mode (sys_tracker st)" using mode_of_rop sys_replication_complete_fail_shard by blast
    have out: "aid \<notin> routing_known (sys_routing st)"
      using sys_replication_complete_fail_shard
      by (simp add: routing_known_def system_initializing_copies_routing)
    show ?thesis
      by (rule frame) (use sys_replication_complete_fail_shard on out in auto)
  next
    case (sys_tracker_activate_primary primary_aid local_checkpoint tracker')
    have off: "\<not> rt_primary_mode (sys_tracker st)"
      using activate_primary_mode_mode(1)[OF sys_tracker_activate_primary(2)] .
    have on: "rt_primary_mode tracker'"
      using activate_primary_mode_mode(2)[OF sys_tracker_activate_primary(2)] .
    have tr: "rt_tracked tracker' = insert primary_aid (rt_tracked (sys_tracker st))"
      using activate_primary_tracked[OF sys_tracker_activate_primary(2)] .
    have norec: "sys_recoveries st s = None" if "s \<in> routing_recovering (sys_routing st)" for s
      using I4 off sys_tracker_activate_primary that by (auto simp: started_replica_mode_ok_def)
    have norel: "sys_relocation st = None"
      using relok off by (cases "sys_relocation st") (auto simp: system_relocation_ok_def)
    have serv: "srv_serving (sys_routing st) \<subseteq> rt_tracked tracker'"
      using si sys_tracker_activate_primary(4) in_sync_tracked tr by auto
    show ?thesis
      unfolding system_started_copies_ok_def
    proof (intro conjI)
      show "started_retired_ok st'"
        using I1 sys_tracker_activate_primary by (simp add: started_retired_ok_def)
      show "routing_assigned_ok (sys_routing st')" using I2 sys_tracker_activate_primary by simp
      show "started_term_ok st'" using I3 sys_tracker_activate_primary by (simp add: started_term_ok_def)
      show "started_replica_mode_ok st'"
        using sys_tracker_activate_primary on by (simp add: started_replica_mode_ok_def)
      show "started_primary_mode_ok st'"
        using sys_tracker_activate_primary on tr serv norec norel
        by (auto simp: started_primary_mode_ok_def)
    qed
  next
    case (sys_tracker_lcp_may_notify allocation_id local_checkpoint tracker')
    note f = notify_tracked[OF sys_tracker_lcp_may_notify(2)]
    show ?thesis
      by (rule frame) (use sys_tracker_lcp_may_notify f in auto)
  next
    case (sys_tracker_update_from_master version tracker')
    note f = update_from_master_keeps_flags[OF sys_tracker_update_from_master(2)]
    have keep: "rt_tracked (sys_tracker st) \<inter> routing_known (sys_routing st) \<subseteq> rt_tracked tracker'"
      if "rt_primary_mode (sys_tracker st)"
      using update_from_master_tracked[OF sys_tracker_update_from_master(2) that]
      by (simp add: routing_known_def system_initializing_copies_routing)
    show ?thesis
      by (rule frame) (use sys_tracker_update_from_master f keep in auto)
  qed ((rule frame; simp add: system_set_cs_observer_def)+)
qed

theorem system_reachable_started_copies_ok:
  "system_reachable st \<Longrightarrow> system_started_copies_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_started_copies_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_started_copies_ok by blast
qed

subsection \<open>What the invariant says\<close>

text \<open>
  A copy the primary retired is never again in the master's in-sync set, never
  started and never initializing, so the master neither starts nor promotes it.
\<close>

theorem retired_copy_never_started:
  assumes "system_reachable st"
  shows "sys_retired_allocations st \<inter>
           (rt_in_sync (srv_tracker (sys_routing st)) \<union> srv_serving (sys_routing st)
            \<union> system_initializing_copies st) = {}"
proof -
  have "started_retired_ok st"
    using system_reachable_started_copies_ok[OF assms] by (simp add: system_started_copies_ok_def)
  moreover have "srv_serving (sys_routing st) \<subseteq> rt_in_sync (srv_tracker (sys_routing st))"
    using system_reachable_serving_in_sync[OF assms] by (simp add: system_serving_in_sync_ok_def)
  ultimately show ?thesis
    by (auto simp: started_retired_ok_def routing_known_def system_initializing_copies_routing)
qed

text \<open>
  An acting primary still in replica mode has accepted, replicated and acked
  nothing, and no copy recovers from it.
\<close>

theorem replica_mode_writes_nothing:
  assumes "system_reachable st" and "\<not> rt_primary_mode (sys_tracker st)"
  shows "sys_accepted_writes st = {}" and "sys_replications st = Map.empty"
    and "sys_acked_writes st = {}"
    and "sys_primary_aid st \<noteq> None \<Longrightarrow> s \<in> system_initializing_copies st \<Longrightarrow>
           srv_primary (sys_routing st) \<noteq> Some s \<Longrightarrow> sys_recoveries st s = None"
  using system_reachable_started_copies_ok[OF assms(1)] assms(2)
  by (auto simp: system_started_copies_ok_def started_replica_mode_ok_def
                 routing_recovering_def system_initializing_copies_routing)

text \<open>
  In primary mode the tracker tracks every started copy, the acting primary
  while the master has it in-sync or initializing, and every initializing copy
  other than the routing's primary whose recovery has been finalized.
\<close>

theorem primary_tracks_started_copies:
  assumes "system_reachable st" and "rt_primary_mode (sys_tracker st)"
  shows "srv_serving (sys_routing st) \<subseteq> rt_tracked (sys_tracker st)"
    and "sys_primary_aid st = Some a \<Longrightarrow>
           a \<in> rt_in_sync (srv_tracker (sys_routing st)) \<union> system_initializing_copies st \<Longrightarrow>
           a \<in> rt_tracked (sys_tracker st)"
    and "s \<in> system_initializing_copies st \<Longrightarrow> srv_primary (sys_routing st) \<noteq> Some s \<Longrightarrow>
           sys_recoveries st s = Some rr \<Longrightarrow> prc_phase rr \<in> {Recovery_finalized, Recovery_done} \<Longrightarrow>
           s \<in> rt_tracked (sys_tracker st)"
  using system_reachable_started_copies_ok[OF assms(1)] assms(2)
  by (auto simp: system_started_copies_ok_def started_primary_mode_ok_def routing_known_def
                 routing_recovering_def recovery_ready_def system_initializing_copies_routing)

lemma system_reachable_serving_assigned:
  assumes "system_reachable st"
  shows "srv_serving (sys_routing st) \<subseteq> srv_assigned (sys_routing st)"
  using system_reachable_started_copies_ok[OF assms]
  by (simp add: system_started_copies_ok_def routing_assigned_ok_def)

text \<open>
  The step that creates a write's replication operation (only
  \<open>sys_mark_primary_applied\<close> does) targets every started copy other than the
  acting primary.
\<close>

theorem new_replication_targets_started_copies:
  assumes reach: "system_reachable st" and step: "system_step st st'"
    and none: "sys_replications st w = None" and some: "sys_replications st' w = Some rop"
  shows "srv_serving (sys_routing st) - set_option (sys_primary_aid st) \<subseteq> rop_targets rop"
proof -
  have "w \<in> sys_accepted_writes st"
    by (rule system_step_creates_replication(2)[OF step none some])
  then have "rt_primary_mode (sys_tracker st)"
    using replica_mode_writes_nothing(1)[OF reach] by blast
  then have "srv_serving (sys_routing st) \<subseteq> rt_tracked (sys_tracker st)"
    by (rule primary_tracks_started_copies(1)[OF reach])
  moreover have "srv_serving (sys_routing st) \<subseteq> srv_assigned (sys_routing st)"
    by (rule system_reachable_serving_assigned[OF reach])
  ultimately show ?thesis
    using system_step_new_replication_group(1)[OF step none some] by auto
qed

end
