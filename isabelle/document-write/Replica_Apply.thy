theory Replica_Apply
  imports Live_Version_Map Local_Checkpoint_Tracker Max_Seq_No_Of_Updates
    Operation_Origin Lucene
begin

section \<open>Replica / non-primary apply\<close>

text \<open>
  Non-primary apply faithful to \<^verbatim>\<open>planIndexingAsNonPrimary\<close> /
  \<^verbatim>\<open>planDeletionAsNonPrimary\<close> (M51): \<^verbatim>\<open>hasBeenProcessedBefore\<close> ⇒
  skip Lucene; else if \<open>MSU ≤ processed\<close> ⇒ optimized append-only; else
  compare op to version map / Lucene on seqno ⇒ stale soft-delete vs
  process normally. No \<open>ifSeqNo\<close> OCC (A6). Lucene seqno load is abstracted
  via the live version map (same compare as \<^verbatim>\<open>compareOpToVersionMapOnSeqNo\<close>).
  M53: ops carry \<^verbatim>\<open>Operation.Origin\<close> (REPLICA / PEER_RECOVERY /
  LOCAL_TRANSLOG_RECOVERY / LOCAL_RESET); strategy ignores origin, tragic
  failure and throttle do not. M94: an op carries the document source and an
  applied op writes the replica's Lucene store (index or delete); stale ops
  are soft-deleted in Java, so they are not visible and leave the store alone.
\<close>

datatype replica_op_kind = Replica_index | Replica_delete

record replica_operation =
  ro_id :: document_id
  ro_kind :: replica_op_kind
  ro_seq_no :: seq_no
  ro_primary_term :: primary_term
  ro_origin :: operation_origin
  ro_doc_version :: doc_version
  ro_content :: document_content

datatype op_vs_lucene_doc_status =
    Op_newer
  | Op_stale_or_equal
  | Lucene_doc_not_found

datatype replica_indexing_strategy =
    RIS_skip_lucene
  | RIS_append_only
  | RIS_stale_op
  | RIS_process_normally

datatype replica_apply_outcome =
    Replica_skip_processed
  | Replica_stale
  | Replica_apply

definition has_been_processed_before ::
  "local_checkpoint_tracker \<Rightarrow> seq_no \<Rightarrow> bool"
  where
  "has_been_processed_before tracker seq_no \<longleftrightarrow>
     lcp_has_processed tracker seq_no"

definition live_is_newer :: "live_version_map \<Rightarrow> replica_operation \<Rightarrow> bool" where
  "live_is_newer m op \<longleftrightarrow>
     (case lvm_get m (ro_id op) of
        None \<Rightarrow> False
      | Some v \<Rightarrow> lvv_seq_no v > ro_seq_no op)"

definition compare_op_to_version_map_on_seq_no ::
  "live_version_map \<Rightarrow> replica_operation \<Rightarrow> op_vs_lucene_doc_status"
  where
  "compare_op_to_version_map_on_seq_no m op =
     (case lvm_get m (ro_id op) of
        None \<Rightarrow> Lucene_doc_not_found
      | Some v \<Rightarrow>
          if ro_seq_no op > lvv_seq_no v then Op_newer
          else Op_stale_or_equal)"

definition plan_indexing_as_non_primary ::
  "max_seq_no_of_updates \<Rightarrow> local_checkpoint_tracker \<Rightarrow> live_version_map \<Rightarrow>
     replica_operation \<Rightarrow> replica_indexing_strategy"
  where
  "plan_indexing_as_non_primary msu tracker m op =
     (if has_been_processed_before tracker (ro_seq_no op) then
        RIS_skip_lucene
      else if msu_allows_append_only msu tracker then
        RIS_append_only
      else
        (case compare_op_to_version_map_on_seq_no m op of
           Op_stale_or_equal \<Rightarrow> RIS_stale_op
         | _ \<Rightarrow> RIS_process_normally))"

text \<open>
  Java \<^verbatim>\<open>planDeletionAsNonPrimary\<close> (~2587–2607): no MSU append-only branch
  (FIDELITY_GAPS B19). Processed ⇒ skip Lucene; else OpVsLucene stale vs normal.
\<close>

definition plan_deletion_as_non_primary ::
  "local_checkpoint_tracker \<Rightarrow> live_version_map \<Rightarrow> replica_operation \<Rightarrow>
     replica_indexing_strategy"
  where
  "plan_deletion_as_non_primary tracker m op =
     (if has_been_processed_before tracker (ro_seq_no op) then
        RIS_skip_lucene
      else
        (case compare_op_to_version_map_on_seq_no m op of
           Op_stale_or_equal \<Rightarrow> RIS_stale_op
         | _ \<Rightarrow> RIS_process_normally))"

text \<open>
  Coarse three-way outcome kept for existing System/Recovery wiring: skip /
  stale / apply. Append-only and process-normally both apply to the live map.
\<close>

definition plan_as_non_primary ::
  "max_seq_no_of_updates \<Rightarrow> local_checkpoint_tracker \<Rightarrow> live_version_map \<Rightarrow>
     replica_operation \<Rightarrow> replica_apply_outcome"
  where
  "plan_as_non_primary msu tracker m op =
     (case (case ro_kind op of
              Replica_index \<Rightarrow> plan_indexing_as_non_primary msu tracker m op
            | Replica_delete \<Rightarrow> plan_deletion_as_non_primary tracker m op) of
        RIS_skip_lucene \<Rightarrow> Replica_skip_processed
      | RIS_stale_op \<Rightarrow> Replica_stale
      | RIS_append_only \<Rightarrow> Replica_apply
      | RIS_process_normally \<Rightarrow> Replica_apply)"

record replica_engine_state =
  res_version_map :: live_version_map
  res_lcp :: local_checkpoint_tracker
  res_msu :: max_seq_no_of_updates
  res_global_checkpoint :: seq_no
  res_lucene :: lucene_store

definition replica_engine_initial :: replica_engine_state where
  "replica_engine_initial =
     \<lparr>
       res_version_map       = lvm_initial,
       res_lcp               = lcp_initial,
       res_msu               = msu_initial,
       res_global_checkpoint = -1,
       res_lucene            = lucene_initial
     \<rparr>"

definition mark_replica_seq_processed ::
  "seq_no \<Rightarrow> replica_engine_state \<Rightarrow> replica_engine_state"
  where
  "mark_replica_seq_processed seq_no st =
     st\<lparr>res_lcp :=
          (let advanced = res_lcp st\<lparr>lcp_max_seq_no :=
                             max (lcp_max_seq_no (res_lcp st)) seq_no\<rparr>
           in lcp_mark_processed seq_no advanced)\<rparr>"

definition apply_replica_op ::
  "replica_operation \<Rightarrow> replica_engine_state \<Rightarrow> replica_engine_state"
  where
  "apply_replica_op op st =
     (let version = (case ro_kind op of
                       Replica_index \<Rightarrow>
                         Index_version (ro_seq_no op) (ro_primary_term op)
                           (ro_doc_version op)
                     | Replica_delete \<Rightarrow>
                         Delete_version (ro_seq_no op) (ro_primary_term op)
                           (ro_doc_version op));
          m' = (case ro_kind op of
                  Replica_index \<Rightarrow> lvm_put_index (ro_id op) version (res_version_map st)
                | Replica_delete \<Rightarrow> lvm_put_delete (ro_id op) version (res_version_map st));
          lucene' = (case ro_kind op of
                       Replica_index \<Rightarrow>
                         lucene_index_doc (ro_id op) (ro_content op)
                           \<lparr>ldm_seq_no = ro_seq_no op,
                            ldm_primary_term = ro_primary_term op,
                            ldm_version = ro_doc_version op\<rparr>
                           (res_lucene st)
                     | Replica_delete \<Rightarrow> lucene_delete (ro_id op) (res_lucene st))
      in mark_replica_seq_processed (ro_seq_no op)
           (st\<lparr>res_version_map := m', res_lucene := lucene'\<rparr>))"

definition replica_apply_step ::
  "replica_operation \<Rightarrow> replica_engine_state \<Rightarrow>
     replica_apply_outcome \<times> replica_engine_state"
  where
  "replica_apply_step op st =
     (case plan_as_non_primary (res_msu st) (res_lcp st) (res_version_map st) op of
        Replica_skip_processed \<Rightarrow> (Replica_skip_processed, st)
      | Replica_stale \<Rightarrow>
          (Replica_stale, mark_replica_seq_processed (ro_seq_no op) st)
      | Replica_apply \<Rightarrow> (Replica_apply, apply_replica_op op st))"

text \<open>
  Replica operations carry an assigned \<open>ro_seq_no\<close> / \<open>ro_primary_term\<close> /
  \<open>ro_origin\<close> — there are no \<open>ifSeqNo\<close> / \<open>ifPrimaryTerm\<close> fields on this
  record (assumption A6).
\<close>

definition replica_document_failure_is_tragic :: "replica_operation \<Rightarrow> bool" where
  "replica_document_failure_is_tragic op \<longleftrightarrow>
     treat_document_failure_as_tragic (ro_origin op)"


lemma replica_tragic_follows_origin:
  "replica_document_failure_is_tragic op =
     treat_document_failure_as_tragic (ro_origin op)"
  by (simp add: replica_document_failure_is_tragic_def)

lemma replica_skip_if_processed:
  assumes "has_been_processed_before (res_lcp st) (ro_seq_no op)"
  shows "fst (replica_apply_step op st) = Replica_skip_processed"
    and "snd (replica_apply_step op st) = st"
  using assms
  by (simp_all add: replica_apply_step_def plan_as_non_primary_def
                    plan_indexing_as_non_primary_def
                    plan_deletion_as_non_primary_def split: replica_op_kind.splits)

lemma replica_skip_preserves_version_map:
  assumes "has_been_processed_before (res_lcp st) (ro_seq_no op)"
  shows "res_version_map (snd (replica_apply_step op st)) = res_version_map st"
  using assms by (simp add: replica_skip_if_processed)

lemma plan_append_only_when_msu_allows:
  assumes "¬ has_been_processed_before tracker (ro_seq_no op)"
    and "msu_allows_append_only msu tracker"
  shows "plan_indexing_as_non_primary msu tracker m op = RIS_append_only"
  using assms by (simp add: plan_indexing_as_non_primary_def)

lemma plan_stale_when_op_stale_or_equal:
  assumes "¬ has_been_processed_before tracker (ro_seq_no op)"
    and "¬ msu_allows_append_only msu tracker"
    and "compare_op_to_version_map_on_seq_no m op = Op_stale_or_equal"
  shows "plan_indexing_as_non_primary msu tracker m op = RIS_stale_op"
  using assms by (simp add: plan_indexing_as_non_primary_def)

lemma plan_normally_when_op_newer_or_missing:
  assumes "¬ has_been_processed_before tracker (ro_seq_no op)"
    and "¬ msu_allows_append_only msu tracker"
    and "compare_op_to_version_map_on_seq_no m op ≠ Op_stale_or_equal"
  shows "plan_indexing_as_non_primary msu tracker m op = RIS_process_normally"
  using assms
  by (cases "compare_op_to_version_map_on_seq_no m op")
     (simp_all add: plan_indexing_as_non_primary_def)

lemma replica_stale_preserves_newer_live:
  assumes "¬ has_been_processed_before (res_lcp st) (ro_seq_no op)"
    and "¬ msu_allows_append_only (res_msu st) (res_lcp st)"
    and "compare_op_to_version_map_on_seq_no (res_version_map st) op =
           Op_stale_or_equal"
    and "lvm_get (res_version_map st) (ro_id op) = Some v"
  shows "lvm_get (res_version_map (snd (replica_apply_step op st))) (ro_id op) =
           Some v"
  using assms
  by (simp add: replica_apply_step_def plan_as_non_primary_def
                plan_indexing_as_non_primary_def plan_deletion_as_non_primary_def
                mark_replica_seq_processed_def split: replica_op_kind.splits)

lemma plan_deletion_never_append_only:
  "plan_deletion_as_non_primary tracker m op \<noteq> RIS_append_only"
  by (simp add: plan_deletion_as_non_primary_def split: op_vs_lucene_doc_status.splits)

lemma replica_apply_updates_live:
  assumes "¬ has_been_processed_before (res_lcp st) (ro_seq_no op)"
    and "msu_allows_append_only (res_msu st) (res_lcp st)
         ∨ compare_op_to_version_map_on_seq_no (res_version_map st) op
             ≠ Op_stale_or_equal"
    and "ro_kind op = Replica_index"
  shows "lvm_get (res_version_map (snd (replica_apply_step op st))) (ro_id op) =
           Some (Index_version (ro_seq_no op) (ro_primary_term op)
             (ro_doc_version op))"
  using assms
  by (auto simp: replica_apply_step_def plan_as_non_primary_def
                 plan_indexing_as_non_primary_def apply_replica_op_def
                 mark_replica_seq_processed_def lvm_put_index_def lvm_get_def
                 lvm_get_for_write_def Let_def
           split: op_vs_lucene_doc_status.splits)

lemma compare_missing_is_not_found:
  assumes "lvm_get m (ro_id op) = None"
  shows "compare_op_to_version_map_on_seq_no m op = Lucene_doc_not_found"
  using assms by (simp add: compare_op_to_version_map_on_seq_no_def)

lemma compare_newer_when_seq_gt:
  assumes "lvm_get m (ro_id op) = Some v"
    and "ro_seq_no op > lvv_seq_no v"
  shows "compare_op_to_version_map_on_seq_no m op = Op_newer"
  using assms by (simp add: compare_op_to_version_map_on_seq_no_def)

lemma compare_stale_when_seq_le:
  assumes "lvm_get m (ro_id op) = Some v"
    and "ro_seq_no op ≤ lvv_seq_no v"
  shows "compare_op_to_version_map_on_seq_no m op = Op_stale_or_equal"
  using assms by (simp add: compare_op_to_version_map_on_seq_no_def)

lemma apply_replica_op_lcp:
  "res_lcp (apply_replica_op op st) =
     res_lcp (mark_replica_seq_processed (ro_seq_no op) st)"
  by (simp add: apply_replica_op_def mark_replica_seq_processed_def Let_def)

lemma mark_replica_seq_processed_keeps_processed:
  assumes "lcp_has_processed (res_lcp st) s"
  shows "lcp_has_processed (res_lcp (mark_replica_seq_processed n st)) s"
  using assms lcp_mark_processed_keeps_processed
  by (simp add: mark_replica_seq_processed_def Let_def)

lemma mark_replica_seq_processed_records:
  "lcp_has_processed (res_lcp (mark_replica_seq_processed n st)) n"
  by (simp add: mark_replica_seq_processed_def Let_def lcp_mark_processed_records_or_below)

lemma plan_skip_implies_processed:
  assumes "plan_as_non_primary msu tracker m op = Replica_skip_processed"
  shows "lcp_has_processed tracker (ro_seq_no op)"
  using assms
  by (auto simp: plan_as_non_primary_def plan_indexing_as_non_primary_def
                 plan_deletion_as_non_primary_def has_been_processed_before_def
           split: replica_op_kind.splits if_splits op_vs_lucene_doc_status.splits
                  replica_indexing_strategy.splits)

text \<open>
  A replica engine never forgets a processed seqno, and after applying an op
  it has processed that op's seqno, whether it indexed, recorded a stale op or
  skipped an already-processed one.
\<close>

lemma replica_apply_step_keeps_processed:
  assumes "lcp_has_processed (res_lcp st) s"
  shows "lcp_has_processed (res_lcp (snd (replica_apply_step op st))) s"
  using assms mark_replica_seq_processed_keeps_processed[OF assms]
  by (simp add: replica_apply_step_def apply_replica_op_lcp
           split: replica_apply_outcome.splits)

lemma replica_apply_step_processes_op:
  "lcp_has_processed (res_lcp (snd (replica_apply_step op st))) (ro_seq_no op)"
  using plan_skip_implies_processed[of "res_msu st" "res_lcp st" "res_version_map st" op]
    mark_replica_seq_processed_records[of "ro_seq_no op" st]
  by (auto simp: replica_apply_step_def apply_replica_op_lcp
           split: replica_apply_outcome.splits)

end
