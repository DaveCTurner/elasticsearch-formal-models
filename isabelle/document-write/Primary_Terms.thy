theory Primary_Terms
  imports Identifiers
begin

section \<open>Dual primary terms (M66)\<close>

text \<open>
  Abstract \<^verbatim>\<open>IndexShard.pendingPrimaryTerm\<close> vs
  \<^verbatim>\<open>ReplicationTracker.operationPrimaryTerm\<close>:
  term bump sets pending first, then after blocking in-flight operations sets
  the operation term. Concurrent ops observe \<open>pending ≥ operation\<close>. Replica
  permits reject when \<open>op_term < operation\<close>.
\<close>

datatype term_bump_phase =
    Term_idle
  | Term_blocking
  | Term_applying

record primary_terms_state =
  pts_pending :: primary_term
  pts_operation :: primary_term
  pts_phase :: term_bump_phase

definition primary_terms_initial :: "primary_term \<Rightarrow> primary_terms_state" where
  "primary_terms_initial term =
     \<lparr>pts_pending = term, pts_operation = term, pts_phase = Term_idle\<rparr>"

definition primary_terms_well_formed :: "primary_terms_state \<Rightarrow> bool" where
  "primary_terms_well_formed st \<longleftrightarrow>
     pts_operation st \<le> pts_pending st
     \<and> (pts_phase st = Term_idle \<longrightarrow> pts_operation st = pts_pending st)
     \<and> (pts_phase st = Term_blocking \<longrightarrow> pts_operation st < pts_pending st
                                        \<or> pts_operation st = pts_pending st)
     \<and> (pts_phase st = Term_applying \<longrightarrow> pts_operation st \<le> pts_pending st)"

definition begin_primary_term_bump ::
  "primary_term \<Rightarrow> primary_terms_state \<Rightarrow> primary_terms_state option"
  where
  "begin_primary_term_bump new_term st =
     (if pts_phase st \<noteq> Term_idle \<or> \<not> (new_term > pts_pending st) then None
      else Some (st\<lparr>pts_pending := new_term, pts_phase := Term_blocking\<rparr>))"

definition apply_operation_primary_term ::
  "primary_terms_state \<Rightarrow> primary_terms_state option"
  where
  "apply_operation_primary_term st =
     (if pts_phase st \<noteq> Term_blocking then None
      else if pts_operation st < pts_pending st then
        Some (st\<lparr>pts_operation := pts_pending st, pts_phase := Term_idle\<rparr>)
      else Some (st\<lparr>pts_phase := Term_idle\<rparr>))"

definition replica_op_term_acceptable ::
  "primary_term \<Rightarrow> primary_terms_state \<Rightarrow> bool"
  where
  "replica_op_term_acceptable op_term st \<longleftrightarrow>
     op_term \<ge> pts_operation st"

lemma initial_well_formed:
  "primary_terms_well_formed (primary_terms_initial term)"
  by (simp add: primary_terms_well_formed_def primary_terms_initial_def)

lemma begin_bump_raises_pending:
  assumes "begin_primary_term_bump new_term st = Some st'"
  shows "pts_pending st' = new_term"
    and "pts_phase st' = Term_blocking"
    and "pts_operation st' = pts_operation st"
  using assms
  by (auto simp: begin_primary_term_bump_def split: if_splits)

lemma begin_bump_preserves_operation_le_pending:
  assumes "primary_terms_well_formed st"
    and "begin_primary_term_bump new_term st = Some st'"
  shows "pts_operation st' \<le> pts_pending st'"
  using assms
  by (auto simp: primary_terms_well_formed_def begin_primary_term_bump_def
          split: if_splits)

lemma begin_bump_requires_idle_and_greater:
  assumes "pts_phase st \<noteq> Term_idle \<or> \<not> (new_term > pts_pending st)"
  shows "begin_primary_term_bump new_term st = None"
  using assms by (simp add: begin_primary_term_bump_def)

lemma apply_sets_operation_to_pending:
  assumes "pts_phase st = Term_blocking"
    and "pts_operation st < pts_pending st"
  shows "\<exists>st'.
           apply_operation_primary_term st = Some st'
           \<and> pts_operation st' = pts_pending st
           \<and> pts_phase st' = Term_idle
           \<and> pts_pending st' = pts_pending st"
  using assms by (simp add: apply_operation_primary_term_def)

lemma pending_ge_operation_after_begin:
  assumes "primary_terms_well_formed st"
    and "begin_primary_term_bump new_term st = Some st'"
  shows "pts_operation st' \<le> pts_pending st'"
  using assms
  by (auto simp: primary_terms_well_formed_def begin_primary_term_bump_def
          split: if_splits)

lemma replica_rejects_stale_op_term:
  assumes "op_term < pts_operation st"
  shows "\<not> replica_op_term_acceptable op_term st"
  using assms by (simp add: replica_op_term_acceptable_def)

lemma replica_accepts_current_or_newer:
  assumes "op_term \<ge> pts_operation st"
  shows "replica_op_term_acceptable op_term st"
  using assms by (simp add: replica_op_term_acceptable_def)

lemma apply_operation_term_monotone:
  assumes "apply_operation_primary_term st = Some st'"
  shows "pts_operation st \<le> pts_operation st'"
  using assms by (auto simp: apply_operation_primary_term_def split: if_splits)

lemma begin_bump_keeps_operation_term:
  assumes "begin_primary_term_bump new_term st = Some st'"
  shows "pts_operation st' = pts_operation st"
  using assms by (auto simp: begin_primary_term_bump_def split: if_splits)

lemma bump_then_apply_aligns_terms:
  assumes "pts_phase st = Term_idle"
    and "pts_operation st = pts_pending st"
    and "new_term > pts_pending st"
  shows "\<exists>st1 st2.
           begin_primary_term_bump new_term st = Some st1
           \<and> apply_operation_primary_term st1 = Some st2
           \<and> pts_pending st2 = new_term
           \<and> pts_operation st2 = new_term
           \<and> pts_phase st2 = Term_idle"
  using assms
  by (auto simp: begin_primary_term_bump_def apply_operation_primary_term_def)

end
