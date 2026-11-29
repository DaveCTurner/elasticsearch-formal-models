theory System_Create_Safety
  imports System_Unconditional
begin

section \<open>The use-case theorems of the create use case, at the system layer\<close>

text \<open>
  Each theorem is about every reachable state of the system (@{const system_reachable}), and is
  proved from the guarantees of the components and the links of the live set
  (@{thm system_guarantee_and_live_set}), not from the internals of a component.
\<close>

text \<open>
  The data at the safe generation, the one a reader or a restore would use, is intact: its root
  blob is present and everything it references is (RP-G5 for the register's generation, which is
  the master's safe generation in every state: @{const link_register_safe}). The monolith's
  @{text repository_never_corrupted} says the same of the register's generation.
\<close>

theorem repository_never_corrupted:
  assumes "system_reachable sys"
  shows "intact (system_store (system_common sys)) (safe_generation (system_sip sys))"
proof -
  from system_guarantee_and_live_set[OF assms] have guarantee: "system_guarantee sys" and live: "live_set sys" by blast+
  from live have register: "link_register_safe sys"
    by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
  from guarantee have "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  then have "intact (system_store (system_common sys)) (generation (system_metadata (system_common sys)))"
    by (simp add: root_guarantee_def root_safe_generation_intact_def root_view_def)
  with register show ?thesis by (simp add: link_register_safe_def)
qed

text \<open>
  No create-if-absent write of a root blob ever finds the blob present (the monolith's
  @{text index_blobs_write_once}).
\<close>

theorem index_blobs_write_once:
  assumes "system_reachable sys"
  shows "\<not> root_index_blob_written_twice (system_root sys)"
proof -
  from system_guarantee_and_live_set[OF assms] have "system_guarantee sys" by blast
  then show ?thesis by (simp add: system_guarantee_def root_guarantee_def)
qed

text \<open>No write of a data node, the master or the finalizer replaced a blob (the monolith's @{text blobs_never_overwritten}).\<close>

theorem blobs_never_overwritten:
  assumes "system_reachable sys"
  shows "\<not> overwrote_blob (system_common sys)"
proof -
  from system_guarantee_and_live_set[OF assms] have "system_guarantee sys" by blast
  then show ?thesis by (simp add: system_guarantee_def finalizer_guarantee_def finalize_view_def)
qed

text \<open>
  The safe generation of the master never decreases in a step of the system (the monolith's
  @{text generation_monotonic}, without the reset step the model does not have; the register's
  generation is the safe generation, @{const link_register_safe}).
\<close>

theorem generation_monotonic:
  assumes "system_reachable sys" and "system_step participants sys sys'"
  shows "safe_generation (system_sip sys) \<le> safe_generation (system_sip sys')"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have "system_guarantee sys" by blast
  from system_step_safe_generation[OF this assms(2)]
  show ?thesis .
qed

text \<open>
  A blob that is present keeps the content it was written with, until a removal deletes it: no
  step replaces a blob. This covers the immutability of the root @{text "snap-"} and
  @{text "meta-"} blobs and of the shard @{text "snap-"} blobs of a snapshot (the monolith's
  @{text finalized_snapshot_blobs_never_change}, for every blob).
\<close>

theorem blobs_immutable:
  assumes "system_reachable sys" and "system_step participants sys sys'"
    and "system_store (system_common sys) blob_name = Some content"
  shows "system_store (system_common sys') blob_name = Some content
         \<or> system_store (system_common sys') blob_name = None"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have "system_guarantee sys" by blast
  from system_step_store(1)[OF this assms(2)] assms(3)
  show ?thesis by auto
qed

end
