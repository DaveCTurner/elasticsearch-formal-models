theory System_Invariant
  imports Generation_Preservation Protection_Invariants Restore_Step Repository_Data_Consistency
    Shard_Generation_Preservation Snapshot_Immutability
begin

section \<open>The system invariant\<close>

text \<open>The conjunction of the invariant families, and its preservation by every step.\<close>

definition system_invariant :: "system_state \<Rightarrow> bool"
  where "system_invariant state =
    (generation_invariant state
     \<and> integrity_invariant state
     \<and> protection_invariant state
     \<and> restore_invariant state
     \<and> data_consistency_invariant state
     \<and> shard_generation_invariant state
     \<and> finalized_snapshots_immutable state)"

lemma system_invariant_initial: "initial_state state \<Longrightarrow> system_invariant state"
  by (simp add: system_invariant_def generation_invariant_initial integrity_invariant_initial
      protection_invariant_initial restore_invariant_initial data_consistency_invariant_initial
      shard_generation_invariant_initial finalized_snapshots_immutable_initial)

lemma system_invariant_preserved:
  assumes "system_invariant state"
    and "system_step state state'"
  shows "system_invariant state'"
proof -
  from assms(1) have base: "base_invariant state" and shard: "shard_generation_invariant state"
    and immutable: "finalized_snapshots_immutable state"
    by (simp_all add: system_invariant_def base_invariant_def)
  from system_step_preserves_base_invariant[OF base assms(2)]
    system_step_preserves_shard_generation_invariant[OF base shard assms(2)]
    system_step_preserves_finalized_snapshots_immutable[OF base immutable assms(2)]
  show ?thesis by (simp add: system_invariant_def base_invariant_def)
qed

theorem reachable_system_invariant: "system.reachable state \<Longrightarrow> system_invariant state"
  by (rule system.invariant_rule[OF system_invariant_initial system_invariant_preserved])

end
