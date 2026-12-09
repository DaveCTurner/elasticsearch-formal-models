theory Operation_Origin
  imports Identifiers
begin

section \<open>Engine operation origin (M53)\<close>

text \<open>
  Abstract \<^verbatim>\<open>Engine.Operation.Origin\<close>: primary vs replica vs recovery vs
  local reset / translog recovery. Characterizes
  \<^verbatim>\<open>isRecovery\<close> / \<^verbatim>\<open>isFromTranslog\<close> and
  \<^verbatim>\<open>InternalEngine.treatDocumentFailureAsTragicError\<close> (document failure
  fails the engine for REPLICA, PEER_RECOVERY, LOCAL_RESET; primary and
  LOCAL_TRANSLOG_RECOVERY return a per-document failure instead).
\<close>

datatype operation_origin =
    Origin_primary
  | Origin_replica
  | Origin_peer_recovery
  | Origin_local_translog_recovery
  | Origin_local_reset

definition origin_is_recovery :: "operation_origin \<Rightarrow> bool" where
  "origin_is_recovery origin \<longleftrightarrow>
     origin = Origin_peer_recovery
     \<or> origin = Origin_local_translog_recovery"

definition origin_is_from_translog :: "operation_origin \<Rightarrow> bool" where
  "origin_is_from_translog origin \<longleftrightarrow>
     origin = Origin_local_translog_recovery
     \<or> origin = Origin_local_reset"

definition treat_document_failure_as_tragic :: "operation_origin \<Rightarrow> bool" where
  "treat_document_failure_as_tragic origin \<longleftrightarrow>
     origin = Origin_replica
     \<or> origin = Origin_peer_recovery
     \<or> origin = Origin_local_reset"

text \<open>
  Non-primary planning (replica apply / recovery ops) uses the same
  \<^verbatim>\<open>plan*AsNonPrimary\<close> path; origin distinguishes tragic failure and
  recovery throttling, not the OpVsLucene / MSU strategy itself.
\<close>

definition origin_uses_non_primary_plan :: "operation_origin \<Rightarrow> bool" where
  "origin_uses_non_primary_plan origin \<longleftrightarrow> origin \<noteq> Origin_primary"

definition origin_may_throttle :: "operation_origin \<Rightarrow> bool" where
  "origin_may_throttle origin \<longleftrightarrow> \<not> origin_is_recovery origin"

lemma origin_is_recovery_peer_or_local_translog:
  "origin_is_recovery origin \<longleftrightarrow>
     origin = Origin_peer_recovery \<or> origin = Origin_local_translog_recovery"
  by (simp add: origin_is_recovery_def)

lemma origin_is_from_translog_local:
  "origin_is_from_translog origin \<longleftrightarrow>
     origin = Origin_local_translog_recovery \<or> origin = Origin_local_reset"
  by (simp add: origin_is_from_translog_def)

lemma tragic_replica_peer_reset:
  "treat_document_failure_as_tragic Origin_replica"
  "treat_document_failure_as_tragic Origin_peer_recovery"
  "treat_document_failure_as_tragic Origin_local_reset"
  by (simp_all add: treat_document_failure_as_tragic_def)

lemma not_tragic_primary_or_local_translog:
  "\<not> treat_document_failure_as_tragic Origin_primary"
  "\<not> treat_document_failure_as_tragic Origin_local_translog_recovery"
  by (simp_all add: treat_document_failure_as_tragic_def)

lemma local_translog_recovery_is_recovery_not_tragic:
  "origin_is_recovery Origin_local_translog_recovery"
  "\<not> treat_document_failure_as_tragic Origin_local_translog_recovery"
  by (simp_all add: origin_is_recovery_def treat_document_failure_as_tragic_def)

lemma peer_recovery_is_recovery_and_tragic:
  "origin_is_recovery Origin_peer_recovery"
  "treat_document_failure_as_tragic Origin_peer_recovery"
  by (simp_all add: origin_is_recovery_def treat_document_failure_as_tragic_def)

lemma primary_uses_primary_plan:
  "\<not> origin_uses_non_primary_plan Origin_primary"
  by (simp add: origin_uses_non_primary_plan_def)

lemma non_primary_origins_use_non_primary_plan:
  "origin \<noteq> Origin_primary \<Longrightarrow> origin_uses_non_primary_plan origin"
  by (simp add: origin_uses_non_primary_plan_def)

lemma recovery_origins_do_not_throttle:
  assumes "origin_is_recovery origin"
  shows "\<not> origin_may_throttle origin"
  using assms by (simp add: origin_may_throttle_def)

lemma primary_and_replica_may_throttle:
  "origin_may_throttle Origin_primary"
  "origin_may_throttle Origin_replica"
  "origin_may_throttle Origin_local_reset"
  by (simp_all add: origin_may_throttle_def origin_is_recovery_def)

end
