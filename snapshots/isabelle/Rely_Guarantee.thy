theory Rely_Guarantee
  imports Transition_System
begin

section \<open>A subsystem under a rely condition\<close>

text \<open>
  A subsystem is described by its implementation model: a local state (its in-flight records) and a
  local step relation that may read and change the shared state (the blob container and the
  cluster-state register). Its environment is every other actor. The only thing known about the
  environment is the rely relation: an environment move changes the shared state from one value to
  another related by @{text rely}, and leaves the local state alone. Whether a move is allowed may
  depend on the current local state (for instance, the environment must not remove the blobs that
  this subsystem's own records list). A rely that does not care about the local state ignores its
  first argument.

  The composite state is the pair of local state and shared state. The frame of both kinds of step
  comes from the pair: an environment step keeps the local component, and a local step changes the
  shared component only through the relation @{text local_step} that the subsystem defines on it.

  Local state, shared state and events are type parameters, so nothing here depends on snapshots.

  A subsystem proof proceeds in this order:
  \<^enum> state the guarantee as a predicate @{text guarantee} on local and shared state;
  \<^enum> prove the three obligations @{text guarantee_initial}, @{text guarantee_local_step} and
    @{text guarantee_environment_step} separately;
  \<^enum> conclude with @{text guarantee_holds}, which says that the guarantee holds in every reachable
    composite state.

  Each obligation may assume that the composite state is reachable, and that the guarantee holds in
  the pre-state. Use only the clauses of the guarantee that the step needs.
\<close>

locale rely_guarantee =
  fixes initial :: "'local \<Rightarrow> 'shared \<Rightarrow> bool"
    and local_step :: "'local \<Rightarrow> 'shared \<Rightarrow> 'local \<Rightarrow> 'shared \<Rightarrow> bool"
    and rely :: "'local \<Rightarrow> 'shared \<Rightarrow> 'shared \<Rightarrow> bool"
begin

text \<open>
  A composite step is a local step, or an environment step that satisfies the rely and leaves the
  local state unchanged.
\<close>

definition composite_step :: "'local \<times> 'shared \<Rightarrow> 'local \<times> 'shared \<Rightarrow> bool"
  where "composite_step composite composite' \<longleftrightarrow>
    (case composite of (local, shared) \<Rightarrow>
      case composite' of (local', shared') \<Rightarrow>
        local_step local shared local' shared'
                         \<or> (local' = local \<and> rely local shared shared'))"

sublocale system: transition_system "\<lambda>composite. case composite of (local, shared) \<Rightarrow> initial local shared"
  composite_step .

abbreviation reachable_state :: "'local \<Rightarrow> 'shared \<Rightarrow> bool"
  where "reachable_state local shared \<equiv> system.reachable (local, shared)"

lemma local_step_composite:
  "local_step local shared local' shared' \<Longrightarrow> composite_step (local, shared) (local', shared')"
  by (simp add: composite_step_def)

text \<open>An environment step satisfying the rely is a composite step that keeps the local state.\<close>

lemma environment_step_composite:
  "rely local shared shared' \<Longrightarrow> composite_step (local, shared) (local, shared')"
  by (simp add: composite_step_def)

lemma composite_step_cases:
  assumes "composite_step (local, shared) (local', shared')"
  obtains "local_step local shared local' shared'" | "local' = local" "rely local shared shared'"
  using assms by (auto simp: composite_step_def)

subsection \<open>The three obligations\<close>

definition guarantee_initial :: "('local \<Rightarrow> 'shared \<Rightarrow> bool) \<Rightarrow> bool"
  where "guarantee_initial guarantee \<longleftrightarrow> (\<forall>local shared. initial local shared \<longrightarrow> guarantee local shared)"

definition guarantee_local_step :: "('local \<Rightarrow> 'shared \<Rightarrow> bool) \<Rightarrow> bool"
  where "guarantee_local_step guarantee \<longleftrightarrow>
    (\<forall>local shared local' shared'. reachable_state local shared \<longrightarrow> guarantee local shared \<longrightarrow>
      local_step local shared local' shared' \<longrightarrow> guarantee local' shared')"

definition guarantee_environment_step :: "('local \<Rightarrow> 'shared \<Rightarrow> bool) \<Rightarrow> bool"
  where "guarantee_environment_step guarantee \<longleftrightarrow>
    (\<forall>local shared shared'. reachable_state local shared \<longrightarrow> guarantee local shared \<longrightarrow>
      rely local shared shared' \<longrightarrow> guarantee local shared')"

text \<open>The induction principle: the three obligations give the guarantee in every reachable state.\<close>

theorem guarantee_holds:
  assumes "guarantee_initial guarantee" and "guarantee_local_step guarantee"
    and "guarantee_environment_step guarantee"
  shows "reachable_state local shared \<Longrightarrow> guarantee local shared"
proof (induction "(local, shared)" arbitrary: local shared rule: system.reachable.induct)
  case reachable_initial
  with assms(1) show ?case by (simp add: guarantee_initial_def)
next
  case (reachable_step previous)
  obtain local_before shared_before where previous_def: "previous = (local_before, shared_before)"
    by (cases previous)
  with reachable_step have reachable: "reachable_state local_before shared_before"
    and holds: "guarantee local_before shared_before"
    and step: "composite_step (local_before, shared_before) (local, shared)"
    by auto
  from step show ?case
  proof (cases rule: composite_step_cases)
    case 1
    with assms(2) reachable holds show ?thesis by (simp add: guarantee_local_step_def)
  next
    case 2
    with assms(3) reachable holds show ?thesis by (auto simp: guarantee_environment_step_def)
  qed
qed

subsection \<open>Local parts and shared parts\<close>

text \<open>
  A guarantee is often a conjunction of a part about the local state, a part about the shared
  state, and parts that mention both. An environment step cannot change the local state, so any
  part that mentions only the local state is preserved by it without the rely. A part that mentions
  only the shared state is preserved when the rely preserves it for every local state
  (@{text rely_preserves}). A part that
  mentions both must be proved directly.
\<close>

definition rely_preserves :: "('shared \<Rightarrow> bool) \<Rightarrow> bool"
  where "rely_preserves shared_part \<longleftrightarrow>
    (\<forall>local shared shared'. shared_part shared \<longrightarrow> rely local shared shared' \<longrightarrow> shared_part shared')"

lemma environment_step_local_only:
  "guarantee_environment_step (\<lambda>local _. local_part local)"
  by (simp add: guarantee_environment_step_def)

lemma environment_step_shared_only:
  assumes "rely_preserves shared_part"
  shows "guarantee_environment_step (\<lambda>_ shared. shared_part shared)"
  using assms by (auto simp: guarantee_environment_step_def rely_preserves_def)

lemma environment_step_local_and_shared:
  assumes "rely_preserves shared_part"
  shows "guarantee_environment_step (\<lambda>local shared. local_part local \<and> shared_part shared)"
  using assms by (auto simp: guarantee_environment_step_def rely_preserves_def)

text \<open>
  For a guarantee with a part that mentions both states, the environment obligation reduces to the
  one clause: given the guarantee, the rely step keeps @{text mixed_part}.
\<close>

lemma environment_step_with_mixed_part:
  assumes "rely_preserves shared_part"
    and "\<And>local shared shared'. reachable_state local shared \<Longrightarrow> local_part local \<Longrightarrow> shared_part shared \<Longrightarrow>
      mixed_part local shared \<Longrightarrow> rely local shared shared' \<Longrightarrow> mixed_part local shared'"
  shows "guarantee_environment_step
    (\<lambda>local shared. local_part local \<and> shared_part shared \<and> mixed_part local shared)"
  using assms by (auto simp: guarantee_environment_step_def rely_preserves_def)

end

end
