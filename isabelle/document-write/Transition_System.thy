theory Transition_System
  imports Main
begin

section \<open>Generic transition system\<close>

text \<open>
  A state type, an initial-state predicate and a step relation. Invariant proofs
  go through \<open>invariant_rule\<close> (same pattern as the snapshots model).
\<close>

locale transition_system =
  fixes initial :: "'state \<Rightarrow> bool"
    and step :: "'state \<Rightarrow> 'state \<Rightarrow> bool"
begin

inductive reachable :: "'state \<Rightarrow> bool" where
  reachable_initial: "initial state \<Longrightarrow> reachable state"
| reachable_step: "reachable state \<Longrightarrow> step state state' \<Longrightarrow> reachable state'"

lemma invariant_rule:
  assumes "\<And>state. initial state \<Longrightarrow> invariant state"
    and "\<And>state state'. reachable state \<Longrightarrow> invariant state \<Longrightarrow> step state state'
           \<Longrightarrow> invariant state'"
  shows "reachable state \<Longrightarrow> invariant state"
  by (induction rule: reachable.induct) (use assms in blast)+

end

end
