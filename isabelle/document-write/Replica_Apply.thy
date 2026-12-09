theory Replica_Apply
  imports Live_Version_Map Local_Checkpoint_Tracker
begin

section \<open>Replica / non-primary apply\<close>

text \<open>
  Abstract non-primary apply (pin \<^verbatim>\<open>plan*AsNonPrimary\<close>,
  \<^verbatim>\<open>hasBeenProcessedBefore\<close>): if the seqno was already processed, skip; no
  \<open>ifSeqNo\<close> OCC; marks advance the local checkpoint. Stale ops vs a newer live
  version leave the newer live entry in place.
\<close>

datatype replica_op_kind = Replica_index | Replica_delete

record replica_operation =
  ro_id :: document_id
  ro_kind :: replica_op_kind
  ro_seq_no :: seq_no
  ro_primary_term :: primary_term

datatype replica_apply_outcome =
    Replica_skip_processed
  | Replica_stale
  | Replica_apply

definition has_been_processed_before ::
  "local_checkpoint_tracker \<Rightarrow> seq_no \<Rightarrow> bool"
  where
  "has_been_processed_before tracker seq_no \<longleftrightarrow>
     seq_no \<le> lcp_processed_checkpoint tracker"

definition live_is_newer :: "live_version_map \<Rightarrow> replica_operation \<Rightarrow> bool" where
  "live_is_newer m op \<longleftrightarrow>
     (case lvm_get m (ro_id op) of
        None \<Rightarrow> False
      | Some v \<Rightarrow> lvv_seq_no v > ro_seq_no op)"

definition plan_as_non_primary ::
  "local_checkpoint_tracker \<Rightarrow> live_version_map \<Rightarrow> replica_operation \<Rightarrow>
     replica_apply_outcome"
  where
  "plan_as_non_primary tracker m op =
     (if has_been_processed_before tracker (ro_seq_no op)
      then Replica_skip_processed
      else if live_is_newer m op then Replica_stale
      else Replica_apply)"

record replica_engine_state =
  res_version_map :: live_version_map
  res_lcp :: local_checkpoint_tracker

definition replica_engine_initial :: replica_engine_state where
  "replica_engine_initial =
     \<lparr>res_version_map = lvm_initial, res_lcp = lcp_initial\<rparr>"

definition apply_replica_op ::
  "replica_operation \<Rightarrow> replica_engine_state \<Rightarrow> replica_engine_state"
  where
  "apply_replica_op op st =
     (let version = (case ro_kind op of
                       Replica_index \<Rightarrow> Index_version (ro_seq_no op) (ro_primary_term op)
                     | Replica_delete \<Rightarrow> Delete_version (ro_seq_no op) (ro_primary_term op));
          m' = (case ro_kind op of
                  Replica_index \<Rightarrow> lvm_put_index (ro_id op) version (res_version_map st)
                | Replica_delete \<Rightarrow> lvm_put_delete (ro_id op) version (res_version_map st));
          lcp' = (let advanced = res_lcp st\<lparr>lcp_max_seq_no :=
                                    max (lcp_max_seq_no (res_lcp st)) (ro_seq_no op)\<rparr>
                  in lcp_mark_processed (ro_seq_no op) advanced)
      in \<lparr>res_version_map = m', res_lcp = lcp'\<rparr>)"

definition replica_apply_step ::
  "replica_operation \<Rightarrow> replica_engine_state \<Rightarrow>
     replica_apply_outcome \<times> replica_engine_state"
  where
  "replica_apply_step op st =
     (case plan_as_non_primary (res_lcp st) (res_version_map st) op of
        Replica_skip_processed \<Rightarrow> (Replica_skip_processed, st)
      | Replica_stale \<Rightarrow>
          (Replica_stale,
           st\<lparr>res_lcp :=
                (let advanced = res_lcp st\<lparr>lcp_max_seq_no :=
                                   max (lcp_max_seq_no (res_lcp st)) (ro_seq_no op)\<rparr>
                 in lcp_mark_processed (ro_seq_no op) advanced)\<rparr>)
      | Replica_apply \<Rightarrow> (Replica_apply, apply_replica_op op st))"

text \<open>
  Replica operations carry an assigned \<open>ro_seq_no\<close> / \<open>ro_primary_term\<close> only —
  there are no \<open>ifSeqNo\<close> / \<open>ifPrimaryTerm\<close> fields on this record (assumption A6).
\<close>

lemma replica_skip_if_processed:
  assumes "has_been_processed_before (res_lcp st) (ro_seq_no op)"
  shows "fst (replica_apply_step op st) = Replica_skip_processed"
    and "snd (replica_apply_step op st) = st"
  using assms by (simp_all add: replica_apply_step_def plan_as_non_primary_def)

lemma replica_skip_preserves_version_map:
  assumes "has_been_processed_before (res_lcp st) (ro_seq_no op)"
  shows "res_version_map (snd (replica_apply_step op st)) = res_version_map st"
  using assms by (simp add: replica_skip_if_processed)

lemma replica_stale_preserves_newer_live:
  assumes "\<not> has_been_processed_before (res_lcp st) (ro_seq_no op)"
    and "live_is_newer (res_version_map st) op"
    and "lvm_get (res_version_map st) (ro_id op) = Some v"
  shows "lvm_get (res_version_map (snd (replica_apply_step op st))) (ro_id op) = Some v"
  using assms
  by (simp add: replica_apply_step_def plan_as_non_primary_def)

lemma replica_apply_updates_live:
  assumes "\<not> has_been_processed_before (res_lcp st) (ro_seq_no op)"
    and "\<not> live_is_newer (res_version_map st) op"
    and "ro_kind op = Replica_index"
  shows "lvm_get (res_version_map (snd (replica_apply_step op st))) (ro_id op) =
           Some (Index_version (ro_seq_no op) (ro_primary_term op))"
  using assms
  by (simp add: replica_apply_step_def plan_as_non_primary_def apply_replica_op_def
                lvm_put_index_def lvm_get_def Let_def)

end
