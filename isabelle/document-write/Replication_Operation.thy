theory Replication_Operation
  imports Identifiers
begin

section \<open>Replication operation\<close>

text \<open>
  \<^verbatim>\<open>ReplicationOperation\<close> (pin
  \<^verbatim>\<open>action/support/replication/ReplicationOperation.java\<close>), one per request.
  A \<^verbatim>\<open>RefCountingListener\<close> holds a ref for coordinating the operation. When
  the primary op completes, \<^verbatim>\<open>handlePrimaryResult\<close> samples the replication
  group and, while the coordination ref is still held, acquires one ref per
  unavailable in-sync copy (\<^verbatim>\<open>markShardCopyAsStaleIfNeeded\<close>) and one per
  replication target other than the primary (\<^verbatim>\<open>performOnReplica\<close>), so the
  count cannot reach zero before every sampled copy holds a ref. A replica's
  ref is released on its response; on failure it is handed to
  \<^verbatim>\<open>failShardIfNeeded\<close> and released once the master has failed the copy.
  A master refusal of either request (\<^verbatim>\<open>onNoLongerPrimary\<close>) fails the
  operation. There is no ``N replica successes'' rule;
  \<^verbatim>\<open>wait_for_active_shards\<close> is checked up front only.

  \<open>rop_copies\<close> records the ref of each sampled copy. The coordination ref is
  released when the primary result is handled: the post-replication actions it
  also waits for in Java (\<^verbatim>\<open>runPostReplicationActions\<close>) are the after-write
  gate of the System ack.   A primary op that fails never reaches
  \<^verbatim>\<open>handlePrimaryResult\<close>, so no group is sampled for it.

  M109: \<open>rop_msu\<close> is the primary's max seqno of updates and deletes, which
  \<^verbatim>\<open>handlePrimaryResult\<close> samples after the primary op
  (\<^verbatim>\<open>ReplicationOperation.java:187\<close>) and sends with every replica request
  (\<^verbatim>\<open>:359\<close>).
\<close>

datatype replica_response =
    Replica_success
  | Replica_failure

datatype copy_action =
    Copy_replica_pending
  | Copy_fail_shard_pending
  | Copy_mark_stale_pending
  | Copy_replicated
  | Copy_removed
  | Copy_no_longer_primary

definition copy_action_pending :: "copy_action \<Rightarrow> bool" where
  "copy_action_pending action \<longleftrightarrow>
     action \<in> {Copy_replica_pending, Copy_fail_shard_pending, Copy_mark_stale_pending}"

record replication_operation =
  rop_primary_applied :: bool
  rop_targets :: "allocation_id set"
  rop_unavailable :: "allocation_id set"
  rop_copies :: "allocation_id \<rightharpoonup> copy_action"
  rop_failed :: bool
  rop_msu :: seq_no

definition replication_operation_initial :: replication_operation where
  "replication_operation_initial =
     \<lparr>
       rop_primary_applied = False,
       rop_targets         = {},
       rop_unavailable     = {},
       rop_copies          = Map.empty,
       rop_failed          = False,
       rop_msu             = no_ops_performed
     \<rparr>"

definition sampled_replication_operation :: "seq_no \<Rightarrow> replication_operation" where
  "sampled_replication_operation msu = replication_operation_initial\<lparr>rop_msu := msu\<rparr>"

definition rop_pending_copies :: "replication_operation \<Rightarrow> allocation_id set" where
  "rop_pending_copies op =
     {aid. \<exists>action. rop_copies op aid = Some action \<and> copy_action_pending action}"

definition rop_finished :: "replication_operation \<Rightarrow> bool" where
  "rop_finished op \<longleftrightarrow> rop_primary_applied op \<and> rop_pending_copies op = {}"

definition replication_may_ack :: "replication_operation \<Rightarrow> bool" where
  "replication_may_ack op \<longleftrightarrow> rop_finished op \<and> \<not> rop_failed op"

text \<open>
  \<^verbatim>\<open>handlePrimaryResult\<close>: \<open>targets\<close> are the sampled replication targets other
  than the primary, \<open>unavailable\<close> the sampled in-sync copies with no routing
  entry. A copy in both is a target.
\<close>

definition mark_primary_applied ::
  "allocation_id set \<Rightarrow> allocation_id set \<Rightarrow> replication_operation \<Rightarrow>
     replication_operation"
  where
  "mark_primary_applied targets unavailable op =
     op\<lparr>
       rop_primary_applied := True,
       rop_targets         := targets,
       rop_unavailable     := unavailable - targets,
       rop_copies          :=
         (\<lambda>aid. if aid \<in> targets then Some Copy_replica_pending
                else if aid \<in> unavailable then Some Copy_mark_stale_pending
                else None)
     \<rparr>"

definition advance_copy ::
  "allocation_id \<Rightarrow> copy_action \<Rightarrow> copy_action \<Rightarrow> replication_operation \<Rightarrow>
     replication_operation option"
  where
  "advance_copy aid from to op =
     (if rop_copies op aid = Some from
      then Some (op\<lparr>rop_copies := (rop_copies op)(aid \<mapsto> to)\<rparr>)
      else None)"

definition record_replica_response ::
  "allocation_id \<Rightarrow> replica_response \<Rightarrow> replication_operation \<Rightarrow>
     replication_operation option"
  where
  "record_replica_response aid response op =
     advance_copy aid Copy_replica_pending
       (case response of
          Replica_success \<Rightarrow> Copy_replicated
        | Replica_failure \<Rightarrow> Copy_fail_shard_pending)
       op"

definition complete_fail_shard ::
  "allocation_id \<Rightarrow> replication_operation \<Rightarrow> replication_operation option"
  where
  "complete_fail_shard aid op = advance_copy aid Copy_fail_shard_pending Copy_removed op"

definition complete_mark_stale ::
  "allocation_id \<Rightarrow> replication_operation \<Rightarrow> replication_operation option"
  where
  "complete_mark_stale aid op = advance_copy aid Copy_mark_stale_pending Copy_removed op"

definition fail_no_longer_primary ::
  "allocation_id \<Rightarrow> replication_operation \<Rightarrow> replication_operation option"
  where
  "fail_no_longer_primary aid op =
     (if rop_copies op aid = Some Copy_fail_shard_pending
         \<or> rop_copies op aid = Some Copy_mark_stale_pending
      then Some (op\<lparr>
                   rop_copies := (rop_copies op)(aid \<mapsto> Copy_no_longer_primary),
                   rop_failed := True
                 \<rparr>)
      else None)"

definition replication_operation_well_formed :: "replication_operation \<Rightarrow> bool" where
  "replication_operation_well_formed op \<longleftrightarrow>
     dom (rop_copies op) = rop_targets op \<union> rop_unavailable op
     \<and> rop_targets op \<inter> rop_unavailable op = {}
     \<and> (\<forall>aid \<in> rop_unavailable op.
          rop_copies op aid = Some Copy_mark_stale_pending
          \<or> rop_copies op aid = Some Copy_removed
          \<or> rop_copies op aid = Some Copy_no_longer_primary)
     \<and> (\<forall>aid \<in> rop_targets op. rop_copies op aid \<noteq> Some Copy_mark_stale_pending)
     \<and> ((\<exists>aid. rop_copies op aid = Some Copy_no_longer_primary) \<longrightarrow> rop_failed op)
     \<and> (\<not> rop_primary_applied op \<longrightarrow> rop_copies op = Map.empty)"

subsection \<open>Ack eligibility\<close>

lemma replication_may_ack_iff:
  "replication_may_ack op \<longleftrightarrow>
     rop_primary_applied op \<and> \<not> rop_failed op
     \<and> (\<forall>aid action. rop_copies op aid = Some action \<longrightarrow> \<not> copy_action_pending action)"
  by (auto simp: replication_may_ack_def rop_finished_def rop_pending_copies_def)

lemma no_ack_without_primary:
  assumes "\<not> rop_primary_applied op"
  shows "\<not> replication_may_ack op"
  using assms by (simp add: replication_may_ack_iff)

lemma no_ack_when_failed:
  assumes "rop_failed op"
  shows "\<not> replication_may_ack op"
  using assms by (simp add: replication_may_ack_iff)

lemma no_ack_while_copy_pending:
  assumes "rop_copies op aid = Some action"
    and "copy_action_pending action"
  shows "\<not> replication_may_ack op"
  using assms by (auto simp: replication_may_ack_iff)

lemma replication_operation_initial_well_formed:
  "replication_operation_well_formed replication_operation_initial"
  by (simp add: replication_operation_well_formed_def replication_operation_initial_def)

lemma sampled_replication_operation_simps [simp]:
  "rop_primary_applied (sampled_replication_operation msu) = False"
  "rop_targets (sampled_replication_operation msu) = {}"
  "rop_unavailable (sampled_replication_operation msu) = {}"
  "rop_copies (sampled_replication_operation msu) = Map.empty"
  "rop_failed (sampled_replication_operation msu) = False"
  "rop_msu (sampled_replication_operation msu) = msu"
  by (simp_all add: sampled_replication_operation_def replication_operation_initial_def)

lemma replication_operation_initial_no_ack:
  "\<not> replication_may_ack replication_operation_initial"
  by (simp add: replication_may_ack_iff replication_operation_initial_def)

text \<open>
  An ack-eligible operation has resolved every sampled copy: each target was
  replicated or removed from in-sync by the master, and each unavailable copy
  was removed.
\<close>

lemma replication_may_ack_resolved:
  assumes "replication_may_ack op"
    and "replication_operation_well_formed op"
  shows "\<forall>aid \<in> rop_targets op.
           rop_copies op aid = Some Copy_replicated
           \<or> rop_copies op aid = Some Copy_removed"
    and "\<forall>aid \<in> rop_unavailable op. rop_copies op aid = Some Copy_removed"
proof -
  have ok: "rop_primary_applied op" "\<not> rop_failed op"
    and settled: "\<And>aid action. rop_copies op aid = Some action \<Longrightarrow>
                    \<not> copy_action_pending action"
    using assms(1) by (auto simp: replication_may_ack_iff)
  have wf: "dom (rop_copies op) = rop_targets op \<union> rop_unavailable op"
    "\<forall>aid \<in> rop_unavailable op.
       rop_copies op aid = Some Copy_mark_stale_pending
       \<or> rop_copies op aid = Some Copy_removed
       \<or> rop_copies op aid = Some Copy_no_longer_primary"
    "(\<exists>aid. rop_copies op aid = Some Copy_no_longer_primary) \<longrightarrow> rop_failed op"
    using assms(2) by (simp_all add: replication_operation_well_formed_def)
  have no_nlp: "rop_copies op aid \<noteq> Some Copy_no_longer_primary" for aid
    using wf(3) ok(2) by blast
  show "\<forall>aid \<in> rop_targets op.
          rop_copies op aid = Some Copy_replicated
          \<or> rop_copies op aid = Some Copy_removed"
  proof
    fix aid
    assume "aid \<in> rop_targets op"
    with wf(1) obtain action where action: "rop_copies op aid = Some action"
      by blast
    with settled have "\<not> copy_action_pending action" .
    with action no_nlp[of aid] show
      "rop_copies op aid = Some Copy_replicated \<or> rop_copies op aid = Some Copy_removed"
      by (cases action) (simp_all add: copy_action_pending_def)
  qed
  show "\<forall>aid \<in> rop_unavailable op. rop_copies op aid = Some Copy_removed"
  proof
    fix aid
    assume "aid \<in> rop_unavailable op"
    with wf(2) no_nlp[of aid] settled[of aid Copy_mark_stale_pending]
    show "rop_copies op aid = Some Copy_removed"
      by (auto simp: copy_action_pending_def)
  qed
qed

subsection \<open>Primary result: sampling the group\<close>

lemma mark_primary_applied_well_formed:
  "replication_operation_well_formed (mark_primary_applied targets unavailable op)"
  by (auto simp: replication_operation_well_formed_def mark_primary_applied_def
           split: if_splits)

lemma mark_primary_applied_fields:
  "rop_primary_applied (mark_primary_applied targets unavailable op)"
  "rop_targets (mark_primary_applied targets unavailable op) = targets"
  "rop_unavailable (mark_primary_applied targets unavailable op) = unavailable - targets"
  "rop_failed (mark_primary_applied targets unavailable op) = rop_failed op"
  "rop_msu (mark_primary_applied targets unavailable op) = rop_msu op"
  "rop_copies (mark_primary_applied targets unavailable op) aid =
     (if aid \<in> targets then Some Copy_replica_pending
      else if aid \<in> unavailable then Some Copy_mark_stale_pending
      else None)"
  by (simp_all add: mark_primary_applied_def)

lemma mark_primary_applied_group:
  "rop_targets (mark_primary_applied targets unavailable op)
     \<union> rop_unavailable (mark_primary_applied targets unavailable op) =
   targets \<union> unavailable"
  by (auto simp: mark_primary_applied_def)

text \<open>
  Right after the primary result is handled, the operation may ack exactly
  when no copy was sampled: every sampled copy holds a pending ref.
\<close>

lemma mark_primary_applied_may_ack_iff:
  "replication_may_ack (mark_primary_applied targets unavailable op) \<longleftrightarrow>
     targets \<union> unavailable = {} \<and> \<not> rop_failed op"
proof
  assume ack: "replication_may_ack (mark_primary_applied targets unavailable op)"
  have none: "targets \<union> unavailable = {}"
  proof (rule ccontr)
    assume "targets \<union> unavailable \<noteq> {}"
    then obtain aid where "aid \<in> targets \<union> unavailable" by blast
    then have "\<exists>action. rop_copies (mark_primary_applied targets unavailable op) aid =
                          Some action \<and> copy_action_pending action"
      by (auto simp: mark_primary_applied_def copy_action_pending_def)
    with ack show False
      by (auto simp: replication_may_ack_iff)
  qed
  moreover have "\<not> rop_failed op"
    using ack by (simp add: replication_may_ack_iff mark_primary_applied_def)
  ultimately show "targets \<union> unavailable = {} \<and> \<not> rop_failed op" by simp
next
  assume "targets \<union> unavailable = {} \<and> \<not> rop_failed op"
  then show "replication_may_ack (mark_primary_applied targets unavailable op)"
    by (simp add: replication_may_ack_iff mark_primary_applied_def)
qed

corollary mark_primary_no_ack_with_copies:
  assumes "targets \<union> unavailable \<noteq> {}"
  shows "\<not> replication_may_ack (mark_primary_applied targets unavailable op)"
proof
  assume "replication_may_ack (mark_primary_applied targets unavailable op)"
  then have "targets \<union> unavailable = {}"
    by (simp only: mark_primary_applied_may_ack_iff)
  with assms show False by blast
qed

subsection \<open>Copy refs\<close>

lemma advance_copy_Some:
  "advance_copy aid from to op = Some op' \<longleftrightarrow>
     rop_copies op aid = Some from
     \<and> op' = op\<lparr>rop_copies := (rop_copies op)(aid \<mapsto> to)\<rparr>"
  by (auto simp: advance_copy_def)

lemma record_replica_response_Some:
  "record_replica_response aid response op = Some op' \<longleftrightarrow>
     rop_copies op aid = Some Copy_replica_pending
     \<and> op' = op\<lparr>rop_copies := (rop_copies op)(aid \<mapsto>
                 (case response of
                    Replica_success \<Rightarrow> Copy_replicated
                  | Replica_failure \<Rightarrow> Copy_fail_shard_pending))\<rparr>"
  by (simp add: record_replica_response_def advance_copy_Some)

lemma complete_fail_shard_Some:
  "complete_fail_shard aid op = Some op' \<longleftrightarrow>
     rop_copies op aid = Some Copy_fail_shard_pending
     \<and> op' = op\<lparr>rop_copies := (rop_copies op)(aid \<mapsto> Copy_removed)\<rparr>"
  by (simp add: complete_fail_shard_def advance_copy_Some)

lemma complete_mark_stale_Some:
  "complete_mark_stale aid op = Some op' \<longleftrightarrow>
     rop_copies op aid = Some Copy_mark_stale_pending
     \<and> op' = op\<lparr>rop_copies := (rop_copies op)(aid \<mapsto> Copy_removed)\<rparr>"
  by (simp add: complete_mark_stale_def advance_copy_Some)

lemma fail_no_longer_primary_Some:
  "fail_no_longer_primary aid op = Some op' \<longleftrightarrow>
     (rop_copies op aid = Some Copy_fail_shard_pending
      \<or> rop_copies op aid = Some Copy_mark_stale_pending)
     \<and> op' = op\<lparr>
              rop_copies := (rop_copies op)(aid \<mapsto> Copy_no_longer_primary),
              rop_failed := True
            \<rparr>"
  by (auto simp: fail_no_longer_primary_def)

text \<open>
  Every copy step needs that copy's ref to be pending, so an ack-eligible
  operation never changes again.
\<close>

lemma may_ack_blocks_copy_steps:
  assumes "replication_may_ack op"
  shows "record_replica_response aid response op = None"
    and "complete_fail_shard aid op = None"
    and "complete_mark_stale aid op = None"
    and "fail_no_longer_primary aid op = None"
proof -
  have settled: "\<And>action. rop_copies op aid = Some action \<Longrightarrow>
                   \<not> copy_action_pending action"
    using assms by (auto simp: replication_may_ack_iff)
  show "record_replica_response aid response op = None"
    using settled[of Copy_replica_pending]
    by (cases "record_replica_response aid response op")
       (auto simp: record_replica_response_Some copy_action_pending_def)
  show "complete_fail_shard aid op = None"
    using settled[of Copy_fail_shard_pending]
    by (cases "complete_fail_shard aid op")
       (auto simp: complete_fail_shard_Some copy_action_pending_def)
  show "complete_mark_stale aid op = None"
    using settled[of Copy_mark_stale_pending]
    by (cases "complete_mark_stale aid op")
       (auto simp: complete_mark_stale_Some copy_action_pending_def)
  show "fail_no_longer_primary aid op = None"
    using settled[of Copy_fail_shard_pending] settled[of Copy_mark_stale_pending]
    by (cases "fail_no_longer_primary aid op")
       (auto simp: fail_no_longer_primary_Some copy_action_pending_def)
qed

lemma copy_steps_keep_group:
  assumes "record_replica_response aid response op = Some op'
           \<or> complete_fail_shard aid op = Some op'
           \<or> complete_mark_stale aid op = Some op'
           \<or> fail_no_longer_primary aid op = Some op'"
  shows "rop_primary_applied op' = rop_primary_applied op"
    and "rop_targets op' = rop_targets op"
    and "rop_unavailable op' = rop_unavailable op"
    and "\<forall>aid'. aid' \<noteq> aid \<longrightarrow> rop_copies op' aid' = rop_copies op aid'"
    and "rop_msu op' = rop_msu op"
  using assms
  by (auto simp: record_replica_response_Some complete_fail_shard_Some
                 complete_mark_stale_Some fail_no_longer_primary_Some)

lemma copy_steps_preserve_well_formed:
  assumes "replication_operation_well_formed op"
    and "record_replica_response aid response op = Some op'
         \<or> complete_fail_shard aid op = Some op'
         \<or> complete_mark_stale aid op = Some op'
         \<or> fail_no_longer_primary aid op = Some op'"
  shows "replication_operation_well_formed op'"
proof -
  have wf: "dom (rop_copies op) = rop_targets op \<union> rop_unavailable op"
    "rop_targets op \<inter> rop_unavailable op = {}"
    "\<forall>aid \<in> rop_unavailable op.
       rop_copies op aid = Some Copy_mark_stale_pending
       \<or> rop_copies op aid = Some Copy_removed
       \<or> rop_copies op aid = Some Copy_no_longer_primary"
    "\<forall>aid \<in> rop_targets op. rop_copies op aid \<noteq> Some Copy_mark_stale_pending"
    "(\<exists>aid. rop_copies op aid = Some Copy_no_longer_primary) \<longrightarrow> rop_failed op"
    "\<not> rop_primary_applied op \<longrightarrow> rop_copies op = Map.empty"
    using assms(1) by (simp_all add: replication_operation_well_formed_def)
  from assms(2) show ?thesis
  proof (elim disjE)
    assume step: "record_replica_response aid response op = Some op'"
    then have old: "rop_copies op aid = Some Copy_replica_pending"
      by (simp add: record_replica_response_Some)
    then have "aid \<notin> rop_unavailable op" using wf(3) by auto
    moreover have "aid \<in> rop_targets op" using old wf(1) calculation by blast
    ultimately show ?thesis
      using step wf old
      by (cases response)
         (auto simp: replication_operation_well_formed_def record_replica_response_Some
               split: if_splits)
  next
    assume step: "complete_fail_shard aid op = Some op'"
    then have old: "rop_copies op aid = Some Copy_fail_shard_pending"
      by (simp add: complete_fail_shard_Some)
    then have "aid \<notin> rop_unavailable op" using wf(3) by auto
    moreover have "aid \<in> rop_targets op" using old wf(1) calculation by blast
    ultimately show ?thesis
      using step wf old
      by (auto simp: replication_operation_well_formed_def complete_fail_shard_Some
               split: if_splits)
  next
    assume step: "complete_mark_stale aid op = Some op'"
    then have old: "rop_copies op aid = Some Copy_mark_stale_pending"
      by (simp add: complete_mark_stale_Some)
    then have "aid \<notin> rop_targets op" using wf(4) by auto
    moreover have "aid \<in> rop_unavailable op" using old wf(1) calculation by blast
    ultimately show ?thesis
      using step wf old
      by (auto simp: replication_operation_well_formed_def complete_mark_stale_Some
               split: if_splits)
  next
    assume step: "fail_no_longer_primary aid op = Some op'"
    then have old: "rop_copies op aid = Some Copy_fail_shard_pending
                    \<or> rop_copies op aid = Some Copy_mark_stale_pending"
      by (simp add: fail_no_longer_primary_Some)
    then have "aid \<in> rop_targets op \<union> rop_unavailable op" using wf(1) by blast
    then show ?thesis
      using step wf old
      by (auto simp: replication_operation_well_formed_def fail_no_longer_primary_Some
               split: if_splits)
  qed
qed

lemma record_success_replicated:
  assumes "record_replica_response aid Replica_success op = Some op'"
  shows "rop_copies op' aid = Some Copy_replicated"
  using assms by (simp add: record_replica_response_Some)

lemma copy_steps_new_states:
  shows "record_replica_response aid response op = Some op' \<Longrightarrow>
           rop_copies op' aid \<noteq> Some Copy_removed"
    and "record_replica_response aid Replica_failure op = Some op' \<Longrightarrow>
           rop_copies op' aid \<noteq> Some Copy_replicated"
    and "complete_fail_shard aid op = Some op' \<Longrightarrow>
           rop_copies op' aid = Some Copy_removed"
    and "complete_mark_stale aid op = Some op' \<Longrightarrow>
           rop_copies op' aid = Some Copy_removed"
    and "fail_no_longer_primary aid op = Some op' \<Longrightarrow>
           rop_copies op' aid = Some Copy_no_longer_primary \<and> rop_failed op'"
  by (cases response;
      auto simp: record_replica_response_Some complete_fail_shard_Some
                 complete_mark_stale_Some fail_no_longer_primary_Some)+

text \<open>
  A replica failure no longer fails the operation: the copy is failed at the
  master and the operation may still ack (\<open>replication_may_ack_resolved\<close>).
  Only \<open>fail_no_longer_primary\<close> sets \<open>rop_failed\<close>.
\<close>

lemma replica_failure_keeps_operation_alive:
  assumes "record_replica_response aid Replica_failure op = Some op'"
  shows "rop_failed op' = rop_failed op"
    and "rop_copies op' aid = Some Copy_fail_shard_pending"
  using assms by (simp_all add: record_replica_response_Some)

lemma removal_keeps_operation_alive:
  assumes "complete_fail_shard aid op = Some op' \<or> complete_mark_stale aid op = Some op'"
  shows "rop_failed op' = rop_failed op"
  using assms by (auto simp: complete_fail_shard_Some complete_mark_stale_Some)

end
