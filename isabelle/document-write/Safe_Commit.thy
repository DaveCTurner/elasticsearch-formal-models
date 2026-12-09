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
     \<lparr>sci_local_checkpoint = ic_local_checkpoint c, sci_doc_count = ic_doc_count c\<rparr>"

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

subsection \<open>trimUnsafeCommits (M49)\<close>

text \<open>
  Java \<^verbatim>\<open>Store.trimUnsafeCommits\<close>: find the safe commit for the last synced
  GCP; if it is not already the newest commit, commit a new tip based on that
  safe point so Lucene drops later (unsafe) commits. We model the resulting
  commit list as the oldest-to-safe prefix (head remains a safe tip for GCP).
\<close>

fun prefix_through_commit ::
  "index_commit_list \<Rightarrow> index_commit_info \<Rightarrow> index_commit_list"
  where
  "prefix_through_commit [] safe = []"
| "prefix_through_commit (c # cs) safe =
     (if c = safe then [c] else c # prefix_through_commit cs safe)"

definition trim_unsafe_commits ::
  "index_commit_list \<Rightarrow> seq_no \<Rightarrow> index_commit_list"
  where
  "trim_unsafe_commits commits gcp =
     (case find_safe_commit_point commits gcp of
        None \<Rightarrow> commits
      | Some safe \<Rightarrow>
          (if commits \<noteq> [] \<and> last commits = safe then commits
           else prefix_through_commit commits safe))"

definition find_safe_index_commit ::
  "index_commit_list \<Rightarrow> seq_no \<Rightarrow> index_commit_info option"
  where
  "find_safe_index_commit commits gcp =
     (case find_safe_commit_point commits gcp of
        None \<Rightarrow> None
      | Some c \<Rightarrow>
          (if ic_max_seq_no c \<le> gcp then Some c else None))"

lemma trim_empty_noop:
  "trim_unsafe_commits [] gcp = []"
  by (simp add: trim_unsafe_commits_def find_safe_commit_point_def)

lemma trim_when_tip_already_safe:
  assumes "commits \<noteq> []"
    and "find_safe_commit_point commits gcp = Some (last commits)"
  shows "trim_unsafe_commits commits gcp = commits"
  using assms by (simp add: trim_unsafe_commits_def)

lemma prefix_through_last_is_safe:
  assumes "safe \<in> set commits"
  shows "prefix_through_commit commits safe \<noteq> []"
    and "last (prefix_through_commit commits safe) = safe"
  using assms by (induction commits) auto

lemma trim_prefix_ends_at_safe:
  assumes "find_safe_commit_point commits gcp = Some safe"
    and "commits \<noteq> []"
    and "last commits \<noteq> safe"
    and "safe \<in> set commits"
  shows "last (trim_unsafe_commits commits gcp) = safe"
  using assms prefix_through_last_is_safe
  by (simp add: trim_unsafe_commits_def)

lemma find_safe_index_commit_implies_max_le_gcp:
  assumes "find_safe_index_commit commits gcp = Some c"
  shows "ic_max_seq_no c \<le> gcp"
proof -
  from assms obtain a where
    "find_safe_commit_point commits gcp = Some a"
    and "ic_max_seq_no a \<le> gcp"
    and "c = a"
    by (auto simp: find_safe_index_commit_def split: option.splits if_splits)
  then show ?thesis by simp
qed

lemma find_safe_index_commit_none_when_fallback_unsafe:
  assumes "find_safe_commit_point commits gcp = Some c"
    and "\<not> (ic_max_seq_no c \<le> gcp)"
  shows "find_safe_index_commit commits gcp = None"
  using assms by (simp add: find_safe_index_commit_def)

subsection \<open>Peer-recovery starting seqno (M55)\<close>

text \<open>
  Java \<^verbatim>\<open>IndexShard.doLocalRecovery\<close> / peer recovery start: starting seqno is
  \<open>safeCommit.localCheckpoint + 1\<close>, except when the safe commit is already at
  GCP (local up-to-date skip) the start is \<open>GCP + 1\<close>. Missing safe commit ⇒
  \<^const>\<open>unassigned_seq_no\<close> (ops-based start deferred).
\<close>

definition peer_recovery_starting_seq_no ::
  "index_commit_info option \<Rightarrow> seq_no \<Rightarrow> seq_no"
  where
  "peer_recovery_starting_seq_no safe_opt gcp =
     (case safe_opt of
        None \<Rightarrow> unassigned_seq_no
      | Some c \<Rightarrow>
          (if ic_local_checkpoint c = gcp then gcp + 1
           else recovery_starting_seq_no (safe_commit_info_of c)))"

definition peer_recovery_starting_from_commits ::
  "index_commit_list \<Rightarrow> seq_no \<Rightarrow> seq_no"
  where
  "peer_recovery_starting_from_commits commits gcp =
     peer_recovery_starting_seq_no (find_safe_index_commit commits gcp) gcp"

lemma peer_recovery_start_unassigned_without_safe:
  "peer_recovery_starting_seq_no None gcp = unassigned_seq_no"
  by (simp add: peer_recovery_starting_seq_no_def)

lemma peer_recovery_start_succ_lcp_when_behind:
  assumes "ic_local_checkpoint c \<noteq> gcp"
  shows "peer_recovery_starting_seq_no (Some c) gcp =
           ic_local_checkpoint c + 1"
  using assms
  by (simp add: peer_recovery_starting_seq_no_def recovery_starting_seq_no_def
                safe_commit_info_of_def)

lemma peer_recovery_start_gcp_succ_when_up_to_date:
  assumes "ic_local_checkpoint c = gcp"
  shows "peer_recovery_starting_seq_no (Some c) gcp = gcp + 1"
  using assms by (simp add: peer_recovery_starting_seq_no_def)

lemma peer_recovery_from_commits_uses_safe_index:
  "peer_recovery_starting_from_commits commits gcp =
     peer_recovery_starting_seq_no (find_safe_index_commit commits gcp) gcp"
  by (simp add: peer_recovery_starting_from_commits_def)

end
