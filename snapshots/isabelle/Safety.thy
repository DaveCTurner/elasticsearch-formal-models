theory Safety
  imports System_Invariant
begin

section \<open>Safety theorems\<close>

text \<open>
  The generations a reader may use: the safe generation. A written but uncommitted pending
  generation is not yet readable by the elected master, which reads only the safe one.
\<close>

definition readable_generations :: "system_state \<Rightarrow> generation set"
  where "readable_generations state = {generation (repository_metadata state)}"

text \<open>Every generation a reader may use is intact.\<close>

theorem repository_never_corrupted:
  assumes "system.reachable state"
  shows "\<forall>readable_generation \<in> readable_generations state.
           intact (blob_store state) readable_generation"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def integrity_invariant_def safe_generation_intact_def
      readable_generations_def)

text \<open>The corruption detector never fires: the safe generation is never the corrupted sentinel.\<close>

theorem repository_never_marked_corrupted:
  assumes "system.reachable state"
  shows "generation (repository_metadata state) \<noteq> corrupted_repo_gen"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def integrity_invariant_def generation_not_corrupted_def)

text \<open>No create-if-absent write of an existing root blob is ever attempted.\<close>

theorem index_blobs_write_once:
  assumes "system.reachable state"
  shows "\<not> index_blob_written_twice state"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def generation_invariant_def no_index_blob_overwrite_def)

text \<open>
  No blob is ever replaced: every write of a data node or of the master that may overwrite finds
  its target absent, so a blob that a readable generation references keeps the content it was written
  with. The one blob overwritten in place, @{text "index.latest"}, is never referenced.
\<close>

theorem blobs_never_overwritten:
  assumes "system.reachable state"
  shows "\<not> blob_overwritten state"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def integrity_invariant_def no_blob_overwrite_def)

text \<open>The pending generation never falls below the safe one.\<close>

theorem pending_generation_at_least_generation:
  assumes "system.reachable state"
  shows "generation (repository_metadata state) \<le> pending_generation (repository_metadata state)"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def generation_invariant_def generation_at_most_pending_def)

end
