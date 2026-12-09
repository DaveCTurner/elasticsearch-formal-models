theory Stale_Cluster_State
  imports Cluster_State
begin

section \<open>A13 stale Cluster_State views / failed-late RMW\<close>

text \<open>
  Assumption A13 (M39): master failover appears as register faults
  (\<open>Cluster_state_failed\<close> / \<open>Cluster_state_thrown\<close>) plus stale local views of
  the cluster-state register. A local view may lag the register; RMW success
  from a stale view is refused (failed-late adversary).
\<close>

record cluster_state_observer =
  cso_register :: cluster_state_register
  cso_view :: cluster_state

definition cluster_state_observer_initial ::
  "cluster_state \<Rightarrow> cluster_state_observer"
  where
  "cluster_state_observer_initial cs =
     \<lparr>cso_register = \<lparr>cluster_state_value = cs\<rparr>, cso_view = cs\<rparr>"

definition view_is_fresh :: "cluster_state_observer \<Rightarrow> bool" where
  "view_is_fresh obs \<longleftrightarrow>
     cso_view obs = cluster_state_value (cso_register obs)"

definition refresh_cluster_state_view ::
  "cluster_state_observer \<Rightarrow> cluster_state_observer"
  where
  "refresh_cluster_state_view obs =
     obs\<lparr>cso_view := cluster_state_value (cso_register obs)\<rparr>"

text \<open>
  Adversary advances (or faults) the register without refreshing the local
  view, modelling publication lag after master failover.
\<close>

definition adversary_cluster_state_rmw ::
  "cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow>
     cluster_state_observer \<Rightarrow> cluster_state_observer"
  where
  "adversary_cluster_state_rmw modify_step outcome obs =
     (if \<not> cluster_state_rmw_allowed
             (cluster_state_value (cso_register obs)) modify_step outcome
      then obs
      else
        obs\<lparr>cso_register :=
              cso_register obs\<lparr>cluster_state_value :=
                apply_cluster_state_rmw
                  (cluster_state_value (cso_register obs))
                  modify_step outcome\<rparr>\<rparr>)"

text \<open>
  RMW attempted from the local view. Success is allowed only when the view is
  fresh and the modify step yields the claimed new state; otherwise the
  register is unchanged (failed-late).
\<close>

definition rmw_from_view ::
  "cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow>
     cluster_state_observer \<Rightarrow> cluster_state_observer"
  where
  "rmw_from_view modify_step outcome obs =
     (if \<not> view_is_fresh obs then obs
      else if \<not> cluster_state_rmw_allowed
                  (cluster_state_value (cso_register obs)) modify_step outcome
           then obs
      else if outcome = Cluster_state_failed \<or> outcome = Cluster_state_thrown
           then obs
      else
        refresh_cluster_state_view
          (obs\<lparr>cso_register :=
                 cso_register obs\<lparr>cluster_state_value :=
                   apply_cluster_state_rmw
                     (cluster_state_value (cso_register obs))
                     modify_step outcome\<rparr>\<rparr>))"

lemma refresh_makes_fresh:
  "view_is_fresh (refresh_cluster_state_view obs)"
  by (simp add: refresh_cluster_state_view_def view_is_fresh_def)

lemma adversary_success_can_stale:
  assumes "cluster_state_rmw_allowed
             (cluster_state_value (cso_register obs))
             modify_step
             (Cluster_state_success new_state)"
    and "cso_view obs \<noteq> new_state"
  shows "\<not> view_is_fresh
           (adversary_cluster_state_rmw modify_step
              (Cluster_state_success new_state) obs)"
  using assms
  by (simp add: adversary_cluster_state_rmw_def view_is_fresh_def
                apply_cluster_state_rmw_def)

lemma adversary_failed_unchanged:
  "adversary_cluster_state_rmw modify_step Cluster_state_failed obs =
     (if \<not> cluster_state_rmw_allowed
             (cluster_state_value (cso_register obs)) modify_step
             Cluster_state_failed
      then obs
      else obs\<lparr>cso_register :=
                 cso_register obs\<lparr>cluster_state_value :=
                   cluster_state_value (cso_register obs)\<rparr>\<rparr>)"
  by (simp add: adversary_cluster_state_rmw_def apply_cluster_state_rmw_def)

lemma stale_rmw_from_view_noop:
  assumes "\<not> view_is_fresh obs"
  shows "rmw_from_view modify_step outcome obs = obs"
  using assms by (simp add: rmw_from_view_def)

lemma fresh_success_updates_register_and_view:
  assumes "view_is_fresh obs"
    and "cluster_state_rmw_allowed
           (cluster_state_value (cso_register obs))
           modify_step
           (Cluster_state_success new_state)"
  shows "cluster_state_value
           (cso_register
              (rmw_from_view modify_step (Cluster_state_success new_state) obs)) =
         new_state"
    and "view_is_fresh
           (rmw_from_view modify_step (Cluster_state_success new_state) obs)"
  using assms
  by (simp_all add: rmw_from_view_def refresh_cluster_state_view_def
                    view_is_fresh_def apply_cluster_state_rmw_def)

lemma failed_late_leaves_register:
  assumes "view_is_fresh obs"
  shows "cluster_state_value
           (cso_register (rmw_from_view modify_step Cluster_state_failed obs)) =
         cluster_state_value (cso_register obs)"
    and "cluster_state_value
           (cso_register (rmw_from_view modify_step Cluster_state_thrown obs)) =
         cluster_state_value (cso_register obs)"
  using assms
  by (simp_all add: rmw_from_view_def cluster_state_rmw_allowed_def)

end
