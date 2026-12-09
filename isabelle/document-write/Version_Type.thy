theory Version_Type
  imports Identifiers
begin

section \<open>VersionType / MATCH_* (M58)\<close>

text \<open>
  Abstract \<^verbatim>\<open>org.elasticsearch.index.VersionType\<close> and
  \<^verbatim>\<open>org.elasticsearch.common.lucene.uid.Versions\<close> sentinels used by
  primary OCC (\<^verbatim>\<open>isVersionConflictForWrites\<close> / \<^verbatim>\<open>updateVersion\<close>).
  Document versions are \<open>int\<close> so MATCH_ANY / MATCH_DELETED / NOT_FOUND fit.
\<close>

type_synonym doc_version = int

definition versions_not_found :: doc_version where
  "versions_not_found = -1"

definition versions_match_any :: doc_version where
  "versions_match_any = -3"

definition versions_match_deleted :: doc_version where
  "versions_match_deleted = -4"

datatype version_type =
    Version_internal
  | Version_external
  | Version_external_gte

definition is_version_conflict_for_writes ::
  "version_type \<Rightarrow> doc_version \<Rightarrow> doc_version \<Rightarrow> bool \<Rightarrow> bool"
  where
  "is_version_conflict_for_writes vt current expected deleted =
     (case vt of
        Version_internal \<Rightarrow>
          (if expected = versions_match_any then False
           else if expected = versions_match_deleted then \<not> deleted
           else current \<noteq> expected)
      | Version_external \<Rightarrow>
          (if current = versions_not_found then False
           else if expected = versions_match_any then True
           else current \<ge> expected)
      | Version_external_gte \<Rightarrow>
          (if current = versions_not_found then False
           else if expected = versions_match_any then True
           else current > expected))"

definition update_version ::
  "version_type \<Rightarrow> doc_version \<Rightarrow> doc_version \<Rightarrow> doc_version"
  where
  "update_version vt current expected =
     (case vt of
        Version_internal \<Rightarrow>
          (if current = versions_not_found then 1 else current + 1)
      | Version_external \<Rightarrow> expected
      | Version_external_gte \<Rightarrow> expected)"

definition validate_version_for_writes ::
  "version_type \<Rightarrow> doc_version \<Rightarrow> bool"
  where
  "validate_version_for_writes vt version =
     (case vt of
        Version_internal \<Rightarrow>
          version > 0
          \<or> version = versions_match_any
          \<or> version = versions_match_deleted
      | Version_external \<Rightarrow> version \<ge> 0
      | Version_external_gte \<Rightarrow> version \<ge> 0)"

lemma internal_match_any_never_conflicts:
  "\<not> is_version_conflict_for_writes Version_internal current
        versions_match_any deleted"
  by (simp add: is_version_conflict_for_writes_def versions_match_any_def)

lemma internal_match_deleted_conflicts_iff_exists:
  "is_version_conflict_for_writes Version_internal current
     versions_match_deleted deleted \<longleftrightarrow> \<not> deleted"
  by (simp add: is_version_conflict_for_writes_def versions_match_deleted_def
                versions_match_any_def)

lemma internal_exact_conflicts_iff_mismatch:
  assumes "expected \<noteq> versions_match_any"
    and "expected \<noteq> versions_match_deleted"
  shows "is_version_conflict_for_writes Version_internal current expected deleted
         \<longleftrightarrow> current \<noteq> expected"
  using assms
  by (simp add: is_version_conflict_for_writes_def)

lemma external_not_found_never_conflicts:
  "\<not> is_version_conflict_for_writes Version_external versions_not_found
        expected deleted"
  by (simp add: is_version_conflict_for_writes_def versions_not_found_def)

lemma external_match_any_conflicts_when_found:
  assumes "current \<noteq> versions_not_found"
  shows "is_version_conflict_for_writes Version_external current
           versions_match_any deleted"
  using assms
  by (simp add: is_version_conflict_for_writes_def versions_not_found_def
                versions_match_any_def)

lemma external_conflicts_when_current_ge_expected:
  assumes "current \<noteq> versions_not_found"
    and "expected \<noteq> versions_match_any"
  shows "is_version_conflict_for_writes Version_external current expected deleted
         \<longleftrightarrow> current \<ge> expected"
  using assms
  by (simp add: is_version_conflict_for_writes_def versions_not_found_def
                versions_match_any_def)

lemma external_gte_not_found_never_conflicts:
  "\<not> is_version_conflict_for_writes Version_external_gte versions_not_found
        expected deleted"
  by (simp add: is_version_conflict_for_writes_def versions_not_found_def)

lemma external_gte_conflicts_when_current_gt_expected:
  assumes "current \<noteq> versions_not_found"
    and "expected \<noteq> versions_match_any"
  shows "is_version_conflict_for_writes Version_external_gte current expected deleted
         \<longleftrightarrow> current > expected"
  using assms
  by (simp add: is_version_conflict_for_writes_def versions_not_found_def
                versions_match_any_def)

lemma update_version_internal_from_not_found:
  "update_version Version_internal versions_not_found expected = 1"
  by (simp add: update_version_def versions_not_found_def)

lemma update_version_internal_increments:
  assumes "current \<noteq> versions_not_found"
  shows "update_version Version_internal current expected = current + 1"
  using assms by (simp add: update_version_def versions_not_found_def)

lemma update_version_external_uses_expected:
  "update_version Version_external current expected = expected"
  "update_version Version_external_gte current expected = expected"
  by (simp_all add: update_version_def)

lemma validate_internal_match_sentinels:
  "validate_version_for_writes Version_internal versions_match_any"
  "validate_version_for_writes Version_internal versions_match_deleted"
  by (simp_all add: validate_version_for_writes_def versions_match_any_def
                    versions_match_deleted_def)

end
