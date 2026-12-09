theory Replication_Operation
  imports Identifiers
begin

section \<open>Replication operation\<close>

text \<open>
  Abstract \<^verbatim>\<open>ReplicationOperation\<close> fan-out / wait-for-active-shards / ack
  (pin \<^verbatim>\<open>action/support/replication/ReplicationOperation.java\<close>). Client ack
  requires the primary apply to have succeeded (rely) and the required number of
  replica successes.
\<close>

typedecl replica_id

datatype replica_response =
    Replica_success
  | Replica_failure

record replication_operation =
  rop_primary_applied :: bool
  rop_required_replicas :: nat
  rop_replica_results :: "replica_id \<rightharpoonup> replica_response"

definition replication_operation_initial ::
  "nat \<Rightarrow> replication_operation"
  where
  "replication_operation_initial required =
     \<lparr>
       rop_primary_applied   = False,
       rop_required_replicas = required,
       rop_replica_results   = Map.empty
     \<rparr>"

definition mark_primary_applied :: "replication_operation \<Rightarrow> replication_operation" where
  "mark_primary_applied op = op\<lparr>rop_primary_applied := True\<rparr>"

definition record_replica_response ::
  "replica_id \<Rightarrow> replica_response \<Rightarrow> replication_operation \<Rightarrow> replication_operation"
  where
  "record_replica_response replica_id response op =
     op\<lparr>rop_replica_results := (rop_replica_results op)(replica_id \<mapsto> response)\<rparr>"

definition replica_success_count :: "replication_operation \<Rightarrow> nat" where
  "replica_success_count op =
     card {replica_id. rop_replica_results op replica_id = Some Replica_success}"

definition replication_may_ack :: "replication_operation \<Rightarrow> bool" where
  "replication_may_ack op \<longleftrightarrow>
     rop_primary_applied op
     \<and> replica_success_count op \<ge> rop_required_replicas op"

lemma ack_requires_primary_applied:
  assumes "replication_may_ack op"
  shows "rop_primary_applied op"
  using assms by (simp add: replication_may_ack_def)

lemma ack_requires_enough_replica_successes:
  assumes "replication_may_ack op"
  shows "replica_success_count op \<ge> rop_required_replicas op"
  using assms by (simp add: replication_may_ack_def)

lemma no_ack_without_primary:
  assumes "\<not> rop_primary_applied op"
  shows "\<not> replication_may_ack op"
  using assms by (simp add: replication_may_ack_def)

lemma record_success_mem:
  "rop_replica_results
     (record_replica_response replica_id Replica_success op) replica_id =
   Some Replica_success"
  by (simp add: record_replica_response_def)

lemma ack_after_primary_and_enough_successes:
  assumes "rop_primary_applied op"
    and "replica_success_count op \<ge> rop_required_replicas op"
  shows "replication_may_ack op"
  using assms by (simp add: replication_may_ack_def)

end
