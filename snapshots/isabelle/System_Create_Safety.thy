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

section \<open>The start guards of a finalize that the system implies\<close>

text \<open>
  The guards of @{const finalize_start} that are facts about the state, not about the finalizer: the
  expected generation is the safe generation of the master and is intact, and the results the master
  sends are complete in the store and covered (@{const finalize_results_ok}, @{const finalize_results_covered}).
  Every request the master can send in a reachable state satisfies them, so the guards exclude no
  execution of the system (D70, D73). They stay in the start rule only because the position invariants of
  the finalizer are stated from them. The absence of the root blobs of the snapshot is not covered here.
\<close>

theorem finalize_start_guards_implied:
  assumes reachable: "system_reachable sys"
    and "sip_step
             (system_sip sys)
             (Some (Send_finalize_request (Finalize_start snapshot_id expected request_results)))
             sip_after"
  shows "expected = safe_generation (system_sip sys)
         \<and> intact (system_store (system_common sys)) expected
         \<and> finalize_results_ok (system_store (system_common sys)) snapshot_id request_results
         \<and> finalize_results_covered (system_store (system_common sys)) snapshot_id request_results"
proof -
  from system_guarantee_and_live_set[OF reachable]
  have live: "live_set sys" by blast
  from live have chain: "link_shard_chain sys" and blobs: "link_success_blobs sys" and held_ok: "link_held_ok sys"
    by (simp_all add: live_set_def live_set_held_def)
  from assms(2) have expected: "expected = safe_generation (system_sip sys)"
    by (cases rule: sip_step.cases) auto
  from sip_step_send_finalize_entry[OF assms(2)] obtain entry where member: "entry \<in> set (entries (system_sip sys))"
    and named: "snapshot entry = snapshot_id" and results: "request_results = entry_shard_results entry" by blast
  from chain_results_ok[OF chain held_ok blobs member] chain_covered[OF chain held_ok member] named results
  show ?thesis using expected repository_never_corrupted[OF reachable] by simp
qed

end
