theory Replication_Operation
  imports Identifiers
begin

section \<open>Replication operation\<close>

text \<open>
  Abstract \<^verbatim>\<open>ReplicationOperation\<close> fan-out / ack
  (pin \<^verbatim>\<open>action/support/replication/ReplicationOperation.java\<close>). Client ack
  requires the primary apply to have succeeded and pendingActions to finish
  without \<^verbatim>\<open>onNoLongerPrimary\<close> failure. There is \<^emph>\<open>no\<close> “N replica successes”
  rule (FIDELITY_GAPS A3 / M83); \<^verbatim>\<open>wait_for_active_shards\<close> is checked up front
  only. \<^verbatim>\<open>rop_required_replicas\<close> is retained as historical/up-front metadata.
  M68: \<^verbatim>\<open>RefCountingListener\<close> pendingActions — primary apply ‖ replica fan-out ‖
  markStale ‖ failShard share one completion gate; finish (and thus ack
  eligibility) only when pending reaches zero.
\<close>

typedecl replica_id

datatype replica_response =
    Replica_success
  | Replica_failure

datatype pending_action_kind =
    Pending_primary
  | Pending_replica replica_id
  | Pending_mark_stale replica_id
  | Pending_fail_shard replica_id

record replication_operation =
  rop_primary_applied :: bool
  rop_required_replicas :: nat
  rop_replica_results :: "replica_id \<rightharpoonup> replica_response"
  rop_pending_actions :: nat
  rop_finished :: bool
  rop_failed :: bool

definition replication_operation_initial ::
  "nat \<Rightarrow> replication_operation"
  where
  "replication_operation_initial required =
     \<lparr>
       rop_primary_applied   = False,
       rop_required_replicas = required,
       rop_replica_results   = Map.empty,
       rop_pending_actions   = 1,
       rop_finished          = False,
       rop_failed            = False
     \<rparr>"

definition acquire_pending_action ::
  "replication_operation \<Rightarrow> replication_operation"
  where
  "acquire_pending_action op =
     op\<lparr>rop_pending_actions := rop_pending_actions op + 1\<rparr>"

definition complete_pending_action ::
  "replication_operation \<Rightarrow> replication_operation"
  where
  "complete_pending_action op =
     (let pending' = rop_pending_actions op - 1
      in op\<lparr>
           rop_pending_actions := pending',
           rop_finished := (pending' = 0 \<and> \<not> rop_failed op)
         \<rparr>)"

definition fail_pending_action :: "replication_operation \<Rightarrow> replication_operation" where
  "fail_pending_action op =
     (let pending' = rop_pending_actions op - 1
      in op\<lparr>
           rop_pending_actions := pending',
           rop_failed := True,
           rop_finished := False
         \<rparr>)"

definition mark_primary_applied :: "replication_operation \<Rightarrow> replication_operation" where
  "mark_primary_applied op =
     complete_pending_action (op\<lparr>rop_primary_applied := True\<rparr>)"

definition start_replica_fanout ::
  "replica_id \<Rightarrow> replication_operation \<Rightarrow> replication_operation"
  where
  "start_replica_fanout replica_id op = acquire_pending_action op"

definition start_mark_stale ::
  "replica_id \<Rightarrow> replication_operation \<Rightarrow> replication_operation"
  where
  "start_mark_stale replica_id op = acquire_pending_action op"

definition start_fail_shard ::
  "replica_id \<Rightarrow> replication_operation \<Rightarrow> replication_operation"
  where
  "start_fail_shard replica_id op = acquire_pending_action op"

definition record_replica_response ::
  "replica_id \<Rightarrow> replica_response \<Rightarrow> replication_operation \<Rightarrow> replication_operation"
  where
  "record_replica_response replica_id response op =
     complete_pending_action
       (op\<lparr>rop_replica_results := (rop_replica_results op)(replica_id \<mapsto> response)\<rparr>)"

definition complete_mark_stale ::
  "replica_id \<Rightarrow> replication_operation \<Rightarrow> replication_operation"
  where
  "complete_mark_stale replica_id op = complete_pending_action op"

definition complete_fail_shard ::
  "replica_id \<Rightarrow> replication_operation \<Rightarrow> replication_operation"
  where
  "complete_fail_shard replica_id op = complete_pending_action op"

definition replica_success_count :: "replication_operation \<Rightarrow> nat" where
  "replica_success_count op =
     card {replica_id. rop_replica_results op replica_id = Some Replica_success}"

definition replication_may_ack :: "replication_operation \<Rightarrow> bool" where
  "replication_may_ack op \<longleftrightarrow>
     rop_finished op
     \<and> \<not> rop_failed op
     \<and> rop_primary_applied op"

lemma ack_requires_primary_applied:
  assumes "replication_may_ack op"
  shows "rop_primary_applied op"
  using assms by (simp add: replication_may_ack_def)

lemma ack_requires_finished_pending:
  assumes "replication_may_ack op"
  shows "rop_finished op"
    and "\<not> rop_failed op"
  using assms by (simp_all add: replication_may_ack_def)

lemma no_ack_without_primary:
  assumes "\<not> rop_primary_applied op"
  shows "\<not> replication_may_ack op"
  using assms by (simp add: replication_may_ack_def)

lemma no_ack_while_pending:
  assumes "\<not> rop_finished op"
  shows "\<not> replication_may_ack op"
  using assms by (simp add: replication_may_ack_def)

lemma no_ack_when_failed:
  assumes "rop_failed op"
  shows "\<not> replication_may_ack op"
  using assms by (simp add: replication_may_ack_def)

lemma record_success_mem:
  "rop_replica_results
     (record_replica_response replica_id Replica_success
        (acquire_pending_action op)) replica_id =
   Some Replica_success"
  by (simp add: record_replica_response_def complete_pending_action_def
                acquire_pending_action_def Let_def)

lemma acquire_increments_pending:
  "rop_pending_actions (acquire_pending_action op) =
     rop_pending_actions op + 1"
  by (simp add: acquire_pending_action_def)

lemma complete_decrements_pending:
  assumes "rop_pending_actions op > 0"
  shows "rop_pending_actions (complete_pending_action op) =
           rop_pending_actions op - 1"
  using assms by (simp add: complete_pending_action_def Let_def)

lemma complete_last_pending_finishes_when_ok:
  assumes "rop_pending_actions op = 1"
    and "\<not> rop_failed op"
  shows "rop_finished (complete_pending_action op)"
    and "rop_pending_actions (complete_pending_action op) = 0"
  using assms by (simp_all add: complete_pending_action_def Let_def)

lemma fail_pending_blocks_finish:
  assumes "rop_pending_actions op > 0"
  shows "\<not> rop_finished (fail_pending_action op)"
    and "rop_failed (fail_pending_action op)"
  using assms by (simp_all add: fail_pending_action_def Let_def)

lemma ack_after_primary_finished:
  assumes "rop_primary_applied op"
    and "rop_finished op"
    and "\<not> rop_failed op"
  shows "replication_may_ack op"
  using assms by (simp add: replication_may_ack_def)

lemma primary_only_finish_acks:
  assumes "rop_pending_actions op = 1"
    and "\<not> rop_failed op"
    and "rop_primary_applied op = False"
  shows "replication_may_ack (mark_primary_applied op)"
  using assms
  by (simp add: mark_primary_applied_def complete_pending_action_def
                replication_may_ack_def Let_def)

lemma mark_stale_complete_does_not_fail:
  "\<not> rop_failed (complete_mark_stale replica_id op) \<longleftrightarrow> \<not> rop_failed op"
  by (simp add: complete_mark_stale_def complete_pending_action_def Let_def)

lemma fail_shard_complete_does_not_fail:
  "\<not> rop_failed (complete_fail_shard replica_id op) \<longleftrightarrow> \<not> rop_failed op"
  by (simp add: complete_fail_shard_def complete_pending_action_def Let_def)

end
