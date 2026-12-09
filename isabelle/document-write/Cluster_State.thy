theory Cluster_State
  imports Transition_System
begin

section \<open>Cluster state as a linearizable RMW register\<close>

text \<open>
  Document-write depends on cluster coordination only through a global
  linearizable read-modify-write register whose value is the cluster state
  (DESIGN §2.1). Successful updates are reliable; updates may fail or throw
  without changing the register. This is not a re-proof of election or
  publication (\<open>isabelle/cluster-coordination\<close>).
\<close>

typedecl cluster_state

datatype cluster_state_outcome =
    Cluster_state_success cluster_state
  | Cluster_state_failed
  | Cluster_state_thrown

text \<open>
  A modify step is a function from the current value. On success it returns the
  new value; on failure or throw the register is unchanged.
\<close>

type_synonym cluster_state_modify = "cluster_state \<Rightarrow> cluster_state option"

definition apply_cluster_state_rmw ::
  "cluster_state \<Rightarrow> cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow> cluster_state"
  where
  "apply_cluster_state_rmw current modify_step outcome =
     (case outcome of
        Cluster_state_success new_state \<Rightarrow> new_state
      | Cluster_state_failed \<Rightarrow> current
      | Cluster_state_thrown \<Rightarrow> current)"

definition cluster_state_rmw_allowed ::
  "cluster_state \<Rightarrow> cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow> bool"
  where
  "cluster_state_rmw_allowed current modify_step outcome \<longleftrightarrow>
     (case outcome of
        Cluster_state_success new_state \<Rightarrow> modify_step current = Some new_state
      | Cluster_state_failed \<Rightarrow> True
      | Cluster_state_thrown \<Rightarrow> True)"

lemma cluster_state_success_reliable:
  assumes "cluster_state_rmw_allowed current modify_step (Cluster_state_success new_state)"
  shows "apply_cluster_state_rmw current modify_step (Cluster_state_success new_state) = new_state"
    and "modify_step current = Some new_state"
  using assms by (simp_all add: cluster_state_rmw_allowed_def apply_cluster_state_rmw_def)

lemma cluster_state_failed_unchanged:
  "apply_cluster_state_rmw current modify_step Cluster_state_failed = current"
  by (simp add: apply_cluster_state_rmw_def)

lemma cluster_state_thrown_unchanged:
  "apply_cluster_state_rmw current modify_step Cluster_state_thrown = current"
  by (simp add: apply_cluster_state_rmw_def)

subsection \<open>Register transition system\<close>

record cluster_state_register =
  cluster_state_value :: cluster_state

definition cluster_state_register_initial :: "cluster_state \<Rightarrow> cluster_state_register \<Rightarrow> bool"
  where "cluster_state_register_initial initial_value register \<longleftrightarrow>
           cluster_state_value register = initial_value"

inductive cluster_state_register_step ::
  "cluster_state_register \<Rightarrow> cluster_state_register \<Rightarrow> bool"
  where
  cluster_state_rmw:
    "cluster_state_rmw_allowed (cluster_state_value register) modify_step outcome \<Longrightarrow>
     cluster_state_register_step register
       (register\<lparr>cluster_state_value :=
          apply_cluster_state_rmw (cluster_state_value register) modify_step outcome\<rparr>)"

locale cluster_state_register_system =
  fixes initial_value :: cluster_state
begin

definition initial :: "cluster_state_register \<Rightarrow> bool" where
  "initial register \<longleftrightarrow> cluster_state_register_initial initial_value register"

definition step :: "cluster_state_register \<Rightarrow> cluster_state_register \<Rightarrow> bool" where
  "step \<equiv> cluster_state_register_step"

sublocale transition_system initial step .

definition register_holds :: "cluster_state_register \<Rightarrow> cluster_state \<Rightarrow> bool" where
  "register_holds register value \<longleftrightarrow> cluster_state_value register = value"

lemma initial_holds_initial_value:
  "initial register \<Longrightarrow> register_holds register initial_value"
  by (simp add: initial_def cluster_state_register_initial_def register_holds_def)

lemma step_cases_value:
  assumes "step register register'"
  shows "\<exists>modify_step outcome.
           cluster_state_rmw_allowed (cluster_state_value register) modify_step outcome
           \<and> cluster_state_value register' =
               apply_cluster_state_rmw (cluster_state_value register) modify_step outcome"
  using assms unfolding step_def
  by (cases rule: cluster_state_register_step.cases) auto

lemma successful_rmw_updates_register:
  assumes "cluster_state_rmw_allowed current modify_step (Cluster_state_success new_state)"
  shows "register_holds
           \<lparr>cluster_state_value =
              apply_cluster_state_rmw current modify_step (Cluster_state_success new_state)\<rparr>
           new_state"
  using assms by (simp add: register_holds_def apply_cluster_state_rmw_def)

end

end
