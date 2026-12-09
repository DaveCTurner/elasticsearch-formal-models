theory Safe_Commit
  imports Identifiers
begin

section \<open>Safe Lucene commits (M48)\<close>

text \<open>
  Faithful fragment of \<^verbatim>\<open>CombinedDeletionPolicy.findSafeCommitPoint\<close> /
  \<^verbatim>\<open>SafeCommitInfo\<close>: commits are ordered oldest-first; a commit is safe for
  a global checkpoint when its stored \<open>max_seq_no\<close> ≤ GCP. Selection walks
  from newest to oldest and returns the newest safe commit, or the oldest
  commit if none is safe. \<^verbatim>\<open>SafeCommitInfo\<close> exposes the safe commit’s
  local checkpoint (and a doc count) for recovery decisions (M50).
\<close>

record index_commit_info =
  ic_max_seq_no :: seq_no
  ic_local_checkpoint :: seq_no
  ic_doc_count :: nat
  ic_translog_uuid :: nat

type_synonym index_commit_list = "index_commit_info list"

record safe_commit_info =
  sci_local_checkpoint :: seq_no
  sci_doc_count :: nat

definition safe_commit_info_empty :: safe_commit_info where
  "safe_commit_info_empty =
     \<lparr>sci_local_checkpoint = no_ops_performed, sci_doc_count = 0\<rparr>"

definition commit_is_safe_for_gcp ::
  "index_commit_info \<Rightarrow> seq_no \<Rightarrow> bool"
  where
  "commit_is_safe_for_gcp c gcp \<longleftrightarrow> ic_max_seq_no c \<le> gcp"

fun find_safe_commit_from_newest ::
  "index_commit_list \<Rightarrow> seq_no \<Rightarrow> nat \<Rightarrow> index_commit_info option"
  where
  "find_safe_commit_from_newest [] gcp expected_uuid = None"
| "find_safe_commit_from_newest (c # cs) gcp expected_uuid =
     (if ic_translog_uuid c \<noteq> expected_uuid then
        find_safe_commit_from_newest cs gcp expected_uuid
      else if commit_is_safe_for_gcp c gcp then Some c
      else find_safe_commit_from_newest cs gcp expected_uuid)"

definition find_safe_commit_point ::
  "index_commit_list \<Rightarrow> seq_no \<Rightarrow> index_commit_info option"
  where
  "find_safe_commit_point commits gcp =
     (case commits of
        [] \<Rightarrow> None
      | _ \<Rightarrow>
          (let newest = last commits;
               expected_uuid = ic_translog_uuid newest;
               from_newest = rev commits
           in (case find_safe_commit_from_newest from_newest gcp expected_uuid of
                 Some c \<Rightarrow> Some c
               | None \<Rightarrow> Some (hd commits))))"

definition safe_commit_info_of :: "index_commit_info \<Rightarrow> safe_commit_info" where
  "safe_commit_info_of c =
     \<lparr>sci_local_checkpoint = ic_local_checkpoint c,
      sci_doc_count = ic_doc_count c\<rparr>"

definition recovery_starting_seq_no :: "safe_commit_info \<Rightarrow> seq_no" where
  "recovery_starting_seq_no sci = sci_local_checkpoint sci + 1"

lemma empty_commits_no_safe_point:
  "find_safe_commit_point [] gcp = None"
  by (simp add: find_safe_commit_point_def)

lemma singleton_safe_when_max_le_gcp:
  assumes "ic_max_seq_no c \<le> gcp"
  shows "find_safe_commit_point [c] gcp = Some c"
  using assms
  by (simp add: find_safe_commit_point_def commit_is_safe_for_gcp_def)

lemma singleton_fallback_when_unsafe:
  assumes "\<not> (ic_max_seq_no c \<le> gcp)"
  shows "find_safe_commit_point [c] gcp = Some c"
  using assms
  by (simp add: find_safe_commit_point_def commit_is_safe_for_gcp_def)

lemma found_safe_commit_has_max_le_gcp:
  assumes "find_safe_commit_from_newest cs gcp expected_uuid = Some c"
  shows "ic_max_seq_no c \<le> gcp"
    and "ic_translog_uuid c = expected_uuid"
  using assms
  by (induction cs) (auto split: if_splits simp: commit_is_safe_for_gcp_def)

lemma safe_commit_info_projects_lcp:
  "sci_local_checkpoint (safe_commit_info_of c) = ic_local_checkpoint c"
    and "sci_doc_count (safe_commit_info_of c) = ic_doc_count c"
  by (simp_all add: safe_commit_info_of_def)

lemma recovery_starting_seq_no_is_succ_lcp:
  "recovery_starting_seq_no sci = sci_local_checkpoint sci + 1"
  by (simp add: recovery_starting_seq_no_def)

lemma newest_preferred_when_both_safe:
  assumes "ic_translog_uuid older = ic_translog_uuid newer"
    and "ic_max_seq_no older \<le> gcp"
    and "ic_max_seq_no newer \<le> gcp"
  shows "find_safe_commit_point [older, newer] gcp = Some newer"
  using assms
  by (simp add: find_safe_commit_point_def commit_is_safe_for_gcp_def)

end
