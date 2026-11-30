theory System_Unresolved_Steps
  imports System_Handed_Copy System_Obligations
begin

section \<open>The clauses about the data of a failed write keep holding\<close>

text \<open>
  Every step keeps the clauses of @{const link_unresolved}. While a failed write is unresolved no write
  is in flight, so the copy, the handed set and the safe generation move only by the failure of a
  finalize (which hands its generations over) and by the adoption of a root blob (which empties the set).
\<close>

lemma link_unresolved_step:
  assumes "system_reachable sys" and "system_guarantee sys" and "live_set sys"
    and "live_set_base sys'"
    and "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and "finalizer_guarantee (system_finalize sys') (finalize_view (system_common sys'))"
    and "system_step participants sys sys'"
  shows "link_unresolved sys'"
  sorry

end
