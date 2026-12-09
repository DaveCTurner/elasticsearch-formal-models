theory Doc_Id_Lock
  imports Identifiers
begin

section \<open>Document-id exclusion (scheduling skeleton)\<close>

text \<open>
  On the primary, mutations for the same \<open>document_id\<close> are serialized under the
  engine uid lock (assumption A5). This theory states that exclusion as a
  predicate on sets of in-flight ids. System (M27) wires acquire/release and
  locked primary-write steps.
\<close>

definition doc_id_locks_disjoint :: "document_id set \<Rightarrow> document_id set \<Rightarrow> bool" where
  "doc_id_locks_disjoint held_a held_b \<longleftrightarrow> held_a \<inter> held_b = {}"

definition holds_doc_id_lock :: "document_id set \<Rightarrow> document_id \<Rightarrow> bool" where
  "holds_doc_id_lock held document_id \<longleftrightarrow> document_id \<in> held"

lemma holds_implies_not_in_other:
  assumes "doc_id_locks_disjoint held_a held_b"
    and "holds_doc_id_lock held_a document_id"
  shows "\<not> holds_doc_id_lock held_b document_id"
  using assms by (auto simp: doc_id_locks_disjoint_def holds_doc_id_lock_def)

lemma disjoint_commute:
  "doc_id_locks_disjoint held_a held_b \<longleftrightarrow> doc_id_locks_disjoint held_b held_a"
  by (auto simp: doc_id_locks_disjoint_def)

end
