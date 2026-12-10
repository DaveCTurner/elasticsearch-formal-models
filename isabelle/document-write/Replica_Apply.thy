theory Replica_Apply
  imports Live_Version_Map Local_Checkpoint_Tracker Max_Seq_No_Of_Updates
    Operation_Origin Lucene Translog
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
  M100: the engine has its own translog. Every op whose origin is not from
  the translog is appended to it, whether applied, stale or already processed
  (\<^verbatim>\<open>InternalEngine.java:1410-1413\<close>, \<^verbatim>\<open>:2513-2514\<close>). An op from the translog is
  not appended and is marked persisted after processed (\<^verbatim>\<open>:1448-1451\<close>,
  \<^verbatim>\<open>:2518-2521\<close>).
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

text \<open>
  M109: \<^verbatim>\<open>compareOpToLuceneDocBasedOnSeqNo\<close> (\<^verbatim>\<open>InternalEngine.java:1119-1154\<close>)
  compares the op with the version map entry, else with the \<^verbatim>\<open>_seq_no\<close> of
  the Lucene document (\<^verbatim>\<open>loadDocIdAndSeqNo\<close>). A deleted document has no live
  doc, so only its tombstone answers.
\<close>

definition compare_op_to_lucene_doc_on_seq_no ::
  "live_version_map \<Rightarrow> lucene_store \<Rightarrow> replica_operation \<Rightarrow> op_vs_lucene_doc_status"
  where
  "compare_op_to_lucene_doc_on_seq_no m lu op =
     (case lvm_get m (ro_id op) of
        Some v \<Rightarrow>
          if ro_seq_no op > lvv_seq_no v then Op_newer
          else Op_stale_or_equal
      | None \<Rightarrow>
          (case lucene_meta lu (ro_id op) of
             None \<Rightarrow> Lucene_doc_not_found
           | Some dm \<Rightarrow>
               if ro_seq_no op > ldm_seq_no dm then Op_newer
               else Op_stale_or_equal))"

definition plan_indexing_as_non_primary ::
  "max_seq_no_of_updates \<Rightarrow> local_checkpoint_tracker \<Rightarrow> live_version_map \<Rightarrow>
     lucene_store \<Rightarrow> replica_operation \<Rightarrow> replica_indexing_strategy"
  where
  "plan_indexing_as_non_primary msu tracker m lu op =
     (if has_been_processed_before tracker (ro_seq_no op) then
        RIS_skip_lucene
      else if msu_allows_append_only msu tracker then
        RIS_append_only
      else
        (case compare_op_to_lucene_doc_on_seq_no m lu op of
           Op_stale_or_equal \<Rightarrow> RIS_stale_op
         | _ \<Rightarrow> RIS_process_normally))"

text \<open>
  Java \<^verbatim>\<open>planDeletionAsNonPrimary\<close> (~2587–2607): no MSU append-only branch
  (FIDELITY_GAPS B19). Processed ⇒ skip Lucene; else OpVsLucene stale vs normal.
\<close>

definition plan_deletion_as_non_primary ::
  "local_checkpoint_tracker \<Rightarrow> live_version_map \<Rightarrow> lucene_store \<Rightarrow> replica_operation \<Rightarrow>
     replica_indexing_strategy"
  where
  "plan_deletion_as_non_primary tracker m lu op =
     (if has_been_processed_before tracker (ro_seq_no op) then
        RIS_skip_lucene
      else
        (case compare_op_to_lucene_doc_on_seq_no m lu op of
           Op_stale_or_equal \<Rightarrow> RIS_stale_op
         | _ \<Rightarrow> RIS_process_normally))"

text \<open>
  Coarse three-way outcome kept for existing System/Recovery wiring: skip /
  stale / apply. Append-only and process-normally both apply to the live map.
\<close>

definition plan_as_non_primary ::
  "max_seq_no_of_updates \<Rightarrow> local_checkpoint_tracker \<Rightarrow> live_version_map \<Rightarrow>
     lucene_store \<Rightarrow> replica_operation \<Rightarrow> replica_apply_outcome"
  where
  "plan_as_non_primary msu tracker m lu op =
     (case (case ro_kind op of
              Replica_index \<Rightarrow> plan_indexing_as_non_primary msu tracker m lu op
            | Replica_delete \<Rightarrow> plan_deletion_as_non_primary tracker m lu op) of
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
  res_translog :: translog

definition replica_engine_initial :: replica_engine_state where
  "replica_engine_initial =
     \<lparr>
       res_version_map       = lvm_initial,
       res_lcp               = lcp_initial,
       res_msu               = msu_initial,
       res_global_checkpoint = -1,
       res_lucene            = lucene_initial,
       res_translog          = translog_initial
     \<rparr>"

definition mark_replica_seq_processed ::
  "seq_no \<Rightarrow> replica_engine_state \<Rightarrow> replica_engine_state"
  where
  "mark_replica_seq_processed seq_no st =
     st\<lparr>res_lcp :=
          (let advanced = res_lcp st\<lparr>lcp_max_seq_no :=
                             max (lcp_max_seq_no (res_lcp st)) seq_no\<rparr>
           in lcp_mark_processed seq_no advanced)\<rparr>"

text \<open>
  The translog entry of a replica op, as \<^verbatim>\<open>new Translog.Index(index, result)\<close> and
  \<^verbatim>\<open>new Translog.Delete(delete, result)\<close> build it: the op's id, seqno, term and
  version, and for an index its source.
\<close>

definition translog_op_of_replica_op :: "replica_operation \<Rightarrow> translog_operation" where
  "translog_op_of_replica_op op =
     (case ro_kind op of
        Replica_index \<Rightarrow>
          Translog_index (ro_id op) (ro_seq_no op) (ro_primary_term op) (ro_doc_version op)
            (ro_content op)
      | Replica_delete \<Rightarrow>
          Translog_delete (ro_id op) (ro_seq_no op) (ro_primary_term op) (ro_doc_version op))"

definition replica_translog_location ::
  "replica_operation \<Rightarrow> replica_engine_state \<Rightarrow> translog_location option"
  where
  "replica_translog_location op st =
     (if origin_is_from_translog (ro_origin op) then None
      else Some (fst (translog_append (translog_op_of_replica_op op) 1 (res_translog st))))"

definition replica_add_to_translog ::
  "replica_operation \<Rightarrow> replica_engine_state \<Rightarrow> replica_engine_state"
  where
  "replica_add_to_translog op st =
     (if origin_is_from_translog (ro_origin op) then st
      else st\<lparr>res_translog :=
                snd (translog_append (translog_op_of_replica_op op) 1 (res_translog st))\<rparr>)"

definition replica_mark_persisted_from_translog ::
  "replica_operation \<Rightarrow> replica_engine_state \<Rightarrow> replica_engine_state"
  where
  "replica_mark_persisted_from_translog op st =
     (if origin_is_from_translog (ro_origin op)
      then st\<lparr>res_lcp := lcp_mark_persisted (ro_seq_no op) (res_lcp st)\<rparr>
      else st)"

text \<open>
  An applied op in \<^verbatim>\<open>InternalEngine.index\<close>'s order: Lucene, translog, version
  map, processed, then persisted for an op from the translog
  (\<^verbatim>\<open>InternalEngine.java:1398-1452\<close>). \<^verbatim>\<open>InternalEngine.delete\<close> puts the version
  map before the translog (\<^verbatim>\<open>:2500-2514\<close>); the two touch different parts of
  the engine, so within this one step the order makes no difference.
\<close>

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
          lucene' = (case ro_kind op of
                       Replica_index \<Rightarrow>
                         lucene_index_doc (ro_id op) (ro_content op)
                           \<lparr>ldm_seq_no = ro_seq_no op,
                            ldm_primary_term = ro_primary_term op,
                            ldm_version = ro_doc_version op\<rparr>
                           (res_lucene st)
                     | Replica_delete \<Rightarrow> lucene_delete (ro_id op) (res_lucene st));
          st1 = replica_add_to_translog op (st\<lparr>res_lucene := lucene'\<rparr>);
          m' = (case ro_kind op of
                  Replica_index \<Rightarrow> lvm_put_index (ro_id op) version (res_version_map st)
                | Replica_delete \<Rightarrow> lvm_put_delete (ro_id op) version (res_version_map st))
      in replica_mark_persisted_from_translog op
           (mark_replica_seq_processed (ro_seq_no op) (st1\<lparr>res_version_map := m'\<rparr>)))"

definition replica_apply_step ::
  "replica_operation \<Rightarrow> replica_engine_state \<Rightarrow>
     replica_apply_outcome \<times> replica_engine_state"
  where
  "replica_apply_step op st =
     (case plan_as_non_primary (res_msu st) (res_lcp st) (res_version_map st) (res_lucene st) op of
        Replica_skip_processed \<Rightarrow>
          (Replica_skip_processed,
           replica_mark_persisted_from_translog op (replica_add_to_translog op st))
      | Replica_stale \<Rightarrow>
          (Replica_stale,
           replica_mark_persisted_from_translog op
             (mark_replica_seq_processed (ro_seq_no op) (replica_add_to_translog op st)))
      | Replica_apply \<Rightarrow> (Replica_apply, apply_replica_op op st))"

text \<open>
  M109: once the replica holds the operation permit, it advances its max
  seqno of updates and deletes to the one the request carries, before the
  operation runs (\<^verbatim>\<open>IndexShard.java:4575-4576\<close>).
\<close>

definition replica_advance_msu ::
  "max_seq_no_of_updates \<Rightarrow> replica_engine_state \<Rightarrow> replica_engine_state"
  where
  "replica_advance_msu msu st =
     st\<lparr>res_msu := advance_max_seq_no_of_updates msu (res_msu st)\<rparr>"

lemma replica_advance_msu_fields [simp]:
  "res_version_map (replica_advance_msu msu st) = res_version_map st"
  "res_lcp (replica_advance_msu msu st) = res_lcp st"
  "res_msu (replica_advance_msu msu st) = advance_max_seq_no_of_updates msu (res_msu st)"
  "res_global_checkpoint (replica_advance_msu msu st) = res_global_checkpoint st"
  "res_lucene (replica_advance_msu msu st) = res_lucene st"
  "res_translog (replica_advance_msu msu st) = res_translog st"
  by (simp_all add: replica_advance_msu_def)

text \<open>
  A replica's after-write sync (\<^verbatim>\<open>IndexShard.syncAfterWrite\<close>) syncs the copy's
  translog up to the op's location. The sync marks the synced seqnos persisted
  (\<^verbatim>\<open>InternalEngine.translogPersistedSeqNosConsumer:395-403\<close>); as for the
  primary, the model marks persisted at the processed checkpoint (B19).
\<close>

definition replica_sync_translog ::
  "translog_location \<Rightarrow> replica_engine_state \<Rightarrow> replica_engine_state"
  where
  "replica_sync_translog loc st =
     st\<lparr>res_translog := translog_sync_up_to loc (res_translog st),
        res_lcp := lcp_mark_persisted (lcp_processed_checkpoint (res_lcp st)) (res_lcp st)\<rparr>"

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

lemma lcp_mark_persisted_processed_fields [simp]:
  "lcp_processed_checkpoint (lcp_mark_persisted n tracker) = lcp_processed_checkpoint tracker"
  "lcp_processed_pending (lcp_mark_persisted n tracker) = lcp_processed_pending tracker"
  by (simp_all add: lcp_mark_persisted_def)

lemma lcp_mark_persisted_has_processed [simp]:
  "lcp_has_processed (lcp_mark_persisted n tracker) s = lcp_has_processed tracker s"
  by (simp add: lcp_has_processed_def)

lemma replica_add_to_translog_fields [simp]:
  "res_version_map (replica_add_to_translog op st) = res_version_map st"
  "res_lcp (replica_add_to_translog op st) = res_lcp st"
  "res_msu (replica_add_to_translog op st) = res_msu st"
  "res_global_checkpoint (replica_add_to_translog op st) = res_global_checkpoint st"
  "res_lucene (replica_add_to_translog op st) = res_lucene st"
  by (simp_all add: replica_add_to_translog_def)

lemma replica_mark_persisted_from_translog_fields [simp]:
  "res_version_map (replica_mark_persisted_from_translog op st) = res_version_map st"
  "res_msu (replica_mark_persisted_from_translog op st) = res_msu st"
  "res_global_checkpoint (replica_mark_persisted_from_translog op st) =
     res_global_checkpoint st"
  "res_lucene (replica_mark_persisted_from_translog op st) = res_lucene st"
  "res_translog (replica_mark_persisted_from_translog op st) = res_translog st"
  "lcp_has_processed (res_lcp (replica_mark_persisted_from_translog op st)) s =
     lcp_has_processed (res_lcp st) s"
  by (simp_all add: replica_mark_persisted_from_translog_def)

lemma mark_replica_seq_processed_fields [simp]:
  "res_version_map (mark_replica_seq_processed n st) = res_version_map st"
  "res_msu (mark_replica_seq_processed n st) = res_msu st"
  "res_global_checkpoint (mark_replica_seq_processed n st) = res_global_checkpoint st"
  "res_lucene (mark_replica_seq_processed n st) = res_lucene st"
  "res_translog (mark_replica_seq_processed n st) = res_translog st"
  by (simp_all add: mark_replica_seq_processed_def)

lemma replica_sync_translog_fields [simp]:
  "res_version_map (replica_sync_translog loc st) = res_version_map st"
  "res_msu (replica_sync_translog loc st) = res_msu st"
  "res_global_checkpoint (replica_sync_translog loc st) = res_global_checkpoint st"
  "res_lucene (replica_sync_translog loc st) = res_lucene st"
  "res_translog (replica_sync_translog loc st) = translog_sync_up_to loc (res_translog st)"
  "lcp_has_processed (res_lcp (replica_sync_translog loc st)) s =
     lcp_has_processed (res_lcp st) s"
  by (simp_all add: replica_sync_translog_def)

lemma replica_skip_if_processed:
  assumes "has_been_processed_before (res_lcp st) (ro_seq_no op)"
  shows "fst (replica_apply_step op st) = Replica_skip_processed"
    and "snd (replica_apply_step op st) =
           replica_mark_persisted_from_translog op (replica_add_to_translog op st)"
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
  shows "plan_indexing_as_non_primary msu tracker m lu op = RIS_append_only"
  using assms by (simp add: plan_indexing_as_non_primary_def)

lemma plan_stale_when_op_stale_or_equal:
  assumes "¬ has_been_processed_before tracker (ro_seq_no op)"
    and "¬ msu_allows_append_only msu tracker"
    and "compare_op_to_lucene_doc_on_seq_no m lu op = Op_stale_or_equal"
  shows "plan_indexing_as_non_primary msu tracker m lu op = RIS_stale_op"
  using assms by (simp add: plan_indexing_as_non_primary_def)

lemma plan_normally_when_op_newer_or_missing:
  assumes "¬ has_been_processed_before tracker (ro_seq_no op)"
    and "¬ msu_allows_append_only msu tracker"
    and "compare_op_to_lucene_doc_on_seq_no m lu op ≠ Op_stale_or_equal"
  shows "plan_indexing_as_non_primary msu tracker m lu op = RIS_process_normally"
  using assms
  by (cases "compare_op_to_lucene_doc_on_seq_no m lu op")
     (simp_all add: plan_indexing_as_non_primary_def)

lemma replica_stale_preserves_newer_live:
  assumes "¬ has_been_processed_before (res_lcp st) (ro_seq_no op)"
    and "¬ msu_allows_append_only (res_msu st) (res_lcp st)"
    and "compare_op_to_lucene_doc_on_seq_no (res_version_map st) (res_lucene st) op =
           Op_stale_or_equal"
    and "lvm_get (res_version_map st) (ro_id op) = Some v"
  shows "lvm_get (res_version_map (snd (replica_apply_step op st))) (ro_id op) =
           Some v"
  using assms
  by (simp add: replica_apply_step_def plan_as_non_primary_def
                plan_indexing_as_non_primary_def plan_deletion_as_non_primary_def
                mark_replica_seq_processed_def split: replica_op_kind.splits)

lemma plan_deletion_never_append_only:
  "plan_deletion_as_non_primary tracker m lu op \<noteq> RIS_append_only"
  by (simp add: plan_deletion_as_non_primary_def split: op_vs_lucene_doc_status.splits)

lemma replica_apply_updates_live:
  assumes "¬ has_been_processed_before (res_lcp st) (ro_seq_no op)"
    and "msu_allows_append_only (res_msu st) (res_lcp st)
         ∨ compare_op_to_lucene_doc_on_seq_no (res_version_map st) (res_lucene st) op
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
    and "lucene_meta lu (ro_id op) = None"
  shows "compare_op_to_lucene_doc_on_seq_no m lu op = Lucene_doc_not_found"
  using assms by (simp add: compare_op_to_lucene_doc_on_seq_no_def)

lemma compare_newer_when_seq_gt:
  assumes "lvm_get m (ro_id op) = Some v"
    and "ro_seq_no op > lvv_seq_no v"
  shows "compare_op_to_lucene_doc_on_seq_no m lu op = Op_newer"
  using assms by (simp add: compare_op_to_lucene_doc_on_seq_no_def)

lemma compare_stale_when_seq_le:
  assumes "lvm_get m (ro_id op) = Some v"
    and "ro_seq_no op ≤ lvv_seq_no v"
  shows "compare_op_to_lucene_doc_on_seq_no m lu op = Op_stale_or_equal"
  using assms by (simp add: compare_op_to_lucene_doc_on_seq_no_def)

lemma apply_replica_op_lcp:
  "res_lcp (apply_replica_op op st) =
     res_lcp (replica_mark_persisted_from_translog op
                (mark_replica_seq_processed (ro_seq_no op) st))"
  by (simp add: apply_replica_op_def mark_replica_seq_processed_def
                replica_mark_persisted_from_translog_def Let_def)

lemma mark_replica_seq_processed_keeps_processed:
  assumes "lcp_has_processed (res_lcp st) s"
  shows "lcp_has_processed (res_lcp (mark_replica_seq_processed n st)) s"
  using assms lcp_mark_processed_keeps_processed
  by (simp add: mark_replica_seq_processed_def Let_def)

lemma mark_replica_seq_processed_records:
  "lcp_has_processed (res_lcp (mark_replica_seq_processed n st)) n"
  by (simp add: mark_replica_seq_processed_def Let_def lcp_mark_processed_records_or_below)

lemma plan_skip_implies_processed:
  assumes "plan_as_non_primary msu tracker m lu op = Replica_skip_processed"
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
proof -
  have "lcp_has_processed (res_lcp (mark_replica_seq_processed n st')) s"
    if "res_lcp st' = res_lcp st" for n st'
    using mark_replica_seq_processed_keeps_processed[of st' s n] assms that by simp
  then show ?thesis
    using assms
    by (simp add: replica_apply_step_def apply_replica_op_lcp
             split: replica_apply_outcome.splits)
qed

lemma replica_apply_step_processes_op:
  "lcp_has_processed (res_lcp (snd (replica_apply_step op st))) (ro_seq_no op)"
proof -
  have "lcp_has_processed (res_lcp (mark_replica_seq_processed (ro_seq_no op) st'))
          (ro_seq_no op)" for st'
    by (rule mark_replica_seq_processed_records)
  then show ?thesis
    using plan_skip_implies_processed[of "res_msu st" "res_lcp st" "res_version_map st"
                                         "res_lucene st" op]
    by (auto simp: replica_apply_step_def apply_replica_op_lcp
             split: replica_apply_outcome.splits)
qed

subsection \<open>The replica's translog (M100)\<close>

text \<open>
  Every outcome appends the op, so the step changes the translog exactly as
  appending the op's entry does, and the op sits at the location
  \<open>replica_translog_location\<close> names.
\<close>

lemma replica_apply_step_translog:
  "res_translog (snd (replica_apply_step op st)) = res_translog (replica_add_to_translog op st)"
  by (simp add: replica_apply_step_def apply_replica_op_def replica_add_to_translog_def Let_def
           split: replica_apply_outcome.splits)

lemma replica_translog_location_Some:
  assumes "\<not> origin_is_from_translog (ro_origin op)"
  shows "replica_translog_location op st =
           Some (Translog_location (tl_generation (res_translog st))
                   (tl_next_offset (res_translog st)) 1)"
  using assms by (simp add: replica_translog_location_def translog_append_def Let_def)

lemma replica_apply_step_translog_fields:
  assumes "\<not> origin_is_from_translog (ro_origin op)"
  shows "tl_ops (res_translog (snd (replica_apply_step op st))) =
           (tl_ops (res_translog st))(Translog_location (tl_generation (res_translog st))
                                         (tl_next_offset (res_translog st)) 1
                                       \<mapsto> translog_op_of_replica_op op)"
    and "tl_next_offset (res_translog (snd (replica_apply_step op st))) =
           tl_next_offset (res_translog st) + 1"
    and "tl_generation (res_translog (snd (replica_apply_step op st))) =
           tl_generation (res_translog st)"
    and "tl_synced (res_translog (snd (replica_apply_step op st))) =
           tl_synced (res_translog st)"
  using assms
  by (simp_all add: replica_apply_step_translog replica_add_to_translog_def
                    translog_append_fields)

end
