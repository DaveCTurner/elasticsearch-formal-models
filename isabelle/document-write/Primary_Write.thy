theory Primary_Write
  imports Live_Version_Map Local_Checkpoint_Tracker Auto_Id Operation_Origin
    Lucene Translog Max_Seq_No_Of_Updates Refresh_Listeners
begin

section \<open>Primary write path\<close>

text \<open>
  Abstract primary index/delete planning (pin \<^verbatim>\<open>InternalEngine.planIndexingAsPrimary\<close>
  / \<^verbatim>\<open>planDeletionAsPrimary\<close>): OCC against the current version runs
  \<^emph>\<open>before\<close> seqno assignment. Accept ⇒ generate seqno and update the map;
  reject ⇒ no seqno and live content unchanged. M46 adds auto-ID timestamp /
  isRetry fields and advances \<^verbatim>\<open>Auto_Id\<close> clocks on accept for index ops.
  M53: requests carry \<^verbatim>\<open>Operation.Origin\<close>; primary planning expects
  \<open>Origin_primary\<close> (document failure on primary is not tragic).
  M58: \<^verbatim>\<open>VersionType\<close> / MATCH_* OCC after ifSeqNo/ifPrimaryTerm, matching
  \<^verbatim>\<open>planIndexingAsPrimaryWithVersion\<close>; accept stores \<open>updateVersion\<close>.
  M107: requests carry their refresh policy (\<^verbatim>\<open>WriteRequest.getRefreshPolicy\<close>).
  The engine ignores it; the write's after-write actions read it.
\<close>

datatype primary_write_kind = Primary_index | Primary_delete

record primary_write_request =
  pwr_id :: document_id
  pwr_kind :: primary_write_kind
  pwr_if_seq_no :: "seq_no option"
  pwr_if_primary_term :: "primary_term option"
  pwr_auto_id_timestamp :: auto_id_timestamp
  pwr_is_retry :: bool
  pwr_origin :: operation_origin
  pwr_version_type :: version_type
  pwr_version :: doc_version
  pwr_content :: document_content
  pwr_refresh_policy :: refresh_policy

datatype primary_plan_outcome =
    Primary_accept
  | Primary_reject_occ

text \<open>
  M92 (FIDELITY_GAPS A2): planning sees the resolved current version
  (\<^verbatim>\<open>InternalEngine.resolveDocVersion\<close> ~1158–1187): the version map
  (\<^verbatim>\<open>getVersionForWrite\<close>), else the doc's seqno, term and version in the
  INTERNAL reader (\<^verbatim>\<open>loadDocIdAndVersion\<close>), else not found.
  \<^verbatim>\<open>planIndexingAsPrimaryWithVersion\<close> then decides on that value alone.
\<close>

definition lucene_version_of :: "lucene_store \<Rightarrow> document_id \<Rightarrow> live_version_value option"
  where
  "lucene_version_of store document_id =
     (case lucene_meta store document_id of
        None \<Rightarrow> None
      | Some m \<Rightarrow> Some (Index_version (ldm_seq_no m) (ldm_primary_term m) (ldm_version m)))"

definition resolve_doc_version ::
  "live_version_map \<Rightarrow> lucene_store \<Rightarrow> document_id \<Rightarrow> live_version_value option"
  where
  "resolve_doc_version m store document_id =
     (case lvm_get m document_id of
        Some v \<Rightarrow> Some v
      | None \<Rightarrow> lucene_version_of store document_id)"

definition current_seq_no :: "live_version_value option \<Rightarrow> seq_no option" where
  "current_seq_no cur = map_option lvv_seq_no cur"

definition current_primary_term :: "live_version_value option \<Rightarrow> primary_term option" where
  "current_primary_term cur = map_option lvv_primary_term cur"

definition current_doc_version :: "live_version_value option \<Rightarrow> doc_version" where
  "current_doc_version cur =
     (case cur of
        None \<Rightarrow> versions_not_found
      | Some v \<Rightarrow> lvv_doc_version v)"

definition current_not_found_or_deleted :: "live_version_value option \<Rightarrow> bool" where
  "current_not_found_or_deleted cur \<longleftrightarrow>
     (case cur of
        None \<Rightarrow> True
      | Some v \<Rightarrow> is_delete_version v)"

text \<open>
  Java \<^verbatim>\<open>planIndexingAsPrimaryWithVersion\<close> / \<^verbatim>\<open>planDeletionAsPrimary\<close>
  (\<^verbatim>\<open>InternalEngine\<close> ~2125–2147, ~2630–2639): if \<open>ifSeqNo\<close> is assigned and
  the current version is missing or a delete, the plan is a version conflict —
  even when a tombstone happens to carry the same seqno/term (FIDELITY_GAPS B1).
\<close>

definition primary_if_seq_ok ::
  "live_version_value option \<Rightarrow> primary_write_request \<Rightarrow> bool"
  where
  "primary_if_seq_ok cur req \<longleftrightarrow>
     (case (pwr_if_seq_no req, pwr_if_primary_term req) of
        (None, None) \<Rightarrow> True
      | (Some if_seq_no, Some if_primary_term) \<Rightarrow>
          \<not> current_not_found_or_deleted cur
        \<and> current_seq_no cur = Some if_seq_no
        \<and> current_primary_term cur = Some if_primary_term
      | _ \<Rightarrow> False)"

definition primary_version_ok ::
  "live_version_value option \<Rightarrow> primary_write_request \<Rightarrow> bool"
  where
  "primary_version_ok cur req \<longleftrightarrow>
     \<not> is_version_conflict_for_writes
          (pwr_version_type req)
          (current_doc_version cur)
          (pwr_version req)
          (current_not_found_or_deleted cur)"

definition primary_occ_ok :: "live_version_value option \<Rightarrow> primary_write_request \<Rightarrow> bool"
  where
  "primary_occ_ok cur req \<longleftrightarrow>
     primary_if_seq_ok cur req \<and> primary_version_ok cur req"

definition plan_as_primary ::
  "live_version_value option \<Rightarrow> primary_write_request \<Rightarrow> primary_plan_outcome"
  where
  "plan_as_primary cur req =
     (if primary_occ_ok cur req then Primary_accept else Primary_reject_occ)"

record primary_engine_state =
  pes_version_map :: live_version_map
  pes_lcp :: local_checkpoint_tracker
  pes_auto_id :: auto_id_state
  pes_lucene :: lucene_store
  pes_translog :: translog
  pes_msu :: max_seq_no_of_updates
  pes_last_translog_loc :: "translog_location option"

definition primary_engine_initial :: primary_engine_state where
  "primary_engine_initial =
     \<lparr>
       pes_version_map       = lvm_initial,
       pes_lcp               = lcp_initial,
       pes_auto_id           = auto_id_initial,
       pes_lucene            = lucene_initial,
       pes_translog          = translog_initial,
       pes_msu               = msu_initial,
       pes_last_translog_loc = None
     \<rparr>"

definition primary_current_version ::
  "primary_engine_state \<Rightarrow> document_id \<Rightarrow> live_version_value option"
  where
  "primary_current_version pes =
     resolve_doc_version (pes_version_map pes) (pes_lucene pes)"

definition primary_write_ok :: "primary_engine_state \<Rightarrow> primary_write_request \<Rightarrow> bool"
  where
  "primary_write_ok pes req \<longleftrightarrow>
     primary_occ_ok (primary_current_version pes (pwr_id req)) req"

definition primary_assigned_version ::
  "primary_write_request \<Rightarrow> primary_engine_state \<Rightarrow> doc_version"
  where
  "primary_assigned_version req pes =
     update_version (pwr_version_type req)
       (current_doc_version (primary_current_version pes (pwr_id req)))
       (pwr_version req)"

definition primary_auto_id_step ::
  "primary_write_request \<Rightarrow> auto_id_state \<Rightarrow>
     lucene_index_mode option \<times> auto_id_state"
  where
  "primary_auto_id_step req st =
     (if pwr_kind req = Primary_index then
        plan_auto_id_index_mode (pwr_auto_id_timestamp req) (pwr_is_retry req) st
      else (None, st))"

text \<open>
  Java advances MSU on primary when the op is not appended to Lucene
  (\<^verbatim>\<open>toAppend\<close>, \<^verbatim>\<open>InternalEngine.java:1388-1391\<close>, \<^verbatim>\<open>:2482\<close>): every delete,
  and an index that updates a live document. An append-only create
  (\<^verbatim>\<open>optimizedAppendOnly\<close>, \<^verbatim>\<open>:2363-2365\<close>) is appended, and so is an index
  whose document is not found or deleted: \<^verbatim>\<open>processNormally\<close> uses
  \<^verbatim>\<open>updateDocument\<close> only for a live document (\<^verbatim>\<open>:2377-2393\<close>,
  \<^verbatim>\<open>:2122-2123\<close>) (FIDELITY_GAPS B3).
\<close>

definition version_is_live :: "live_version_value option \<Rightarrow> bool" where
  "version_is_live vo \<longleftrightarrow>
     (case vo of None \<Rightarrow> False | Some v \<Rightarrow> \<not> is_delete_version v)"

definition primary_advances_msu ::
  "primary_write_request \<Rightarrow> lucene_index_mode option \<Rightarrow> primary_engine_state \<Rightarrow> bool"
  where
  "primary_advances_msu req mode pes \<longleftrightarrow>
     pwr_kind req = Primary_delete
     \<or> (mode \<noteq> Some Lucene_add_document
        \<and> version_is_live (primary_current_version pes (pwr_id req)))"

definition apply_primary_accept ::
  "primary_write_request \<Rightarrow> primary_term \<Rightarrow> primary_engine_state \<Rightarrow>
     seq_no \<times> primary_engine_state"
  where
  "apply_primary_accept req primary_term st =
     (let (seq_no, lcp') = lcp_generate_seq_no (pes_lcp st);
          (mode, aid') = primary_auto_id_step req (pes_auto_id st);
          doc_ver = primary_assigned_version req st;
          lucene' =
            (case pwr_kind req of
               Primary_index \<Rightarrow>
                 lucene_index_doc (pwr_id req) (pwr_content req)
                   \<lparr>ldm_seq_no = seq_no, ldm_primary_term = primary_term,
                    ldm_version = doc_ver\<rparr>
                   (pes_lucene st)
             | Primary_delete \<Rightarrow>
                 lucene_delete (pwr_id req) (pes_lucene st));
          (loc, tr') =
             translog_append
               (case pwr_kind req of
                  Primary_index \<Rightarrow>
                    Translog_index (pwr_id req) seq_no primary_term doc_ver (pwr_content req)
                | Primary_delete \<Rightarrow> Translog_delete (pwr_id req) seq_no primary_term doc_ver)
               1 (pes_translog st);
          version = (case pwr_kind req of
                       Primary_index \<Rightarrow>
                         Index_version seq_no primary_term doc_ver
                     | Primary_delete \<Rightarrow>
                         Delete_version seq_no primary_term doc_ver);
          m' = (case pwr_kind req of
                  Primary_index \<Rightarrow>
                    (if mode = Some Lucene_add_document
                     then lvm_maybe_put_index (pwr_id req) version (pes_version_map st)
                     else lvm_put_index (pwr_id req) version (pes_version_map st))
                | Primary_delete \<Rightarrow> lvm_put_delete (pwr_id req) version (pes_version_map st));
          lcp'' = lcp_mark_processed seq_no lcp';
          msu' = (if primary_advances_msu req mode st
                  then advance_msu_on_update_or_delete seq_no (pes_msu st)
                  else pes_msu st)
      in (seq_no, \<lparr>
        pes_version_map       = m',
        pes_lcp               = lcp'',
        pes_auto_id           = aid',
        pes_lucene            = lucene',
        pes_translog          = tr',
        pes_msu               = msu',
        pes_last_translog_loc = Some loc
      \<rparr>))"

definition primary_write_step ::
  "primary_write_request \<Rightarrow> primary_term \<Rightarrow> primary_engine_state \<Rightarrow>
     primary_plan_outcome \<times> seq_no option \<times> primary_engine_state"
  where
  "primary_write_step req primary_term st =
     (case plan_as_primary (primary_current_version st (pwr_id req)) req of
        Primary_reject_occ \<Rightarrow> (Primary_reject_occ, None, st)
      | Primary_accept \<Rightarrow>
          (let (seq_no, st') = apply_primary_accept req primary_term st
           in (Primary_accept, Some seq_no, st')))"

lemma plan_reject_when_occ_fails:
  assumes "\<not> primary_occ_ok cur req"
  shows "plan_as_primary cur req = Primary_reject_occ"
  using assms by (simp add: plan_as_primary_def)

lemma plan_accept_when_occ_ok:
  assumes "primary_occ_ok cur req"
  shows "plan_as_primary cur req = Primary_accept"
  using assms by (simp add: plan_as_primary_def)

lemma primary_write_step_outcome:
  "fst (primary_write_step req primary_term st) = Primary_accept
     \<longleftrightarrow> primary_write_ok st req"
  by (simp add: primary_write_step_def plan_as_primary_def primary_write_ok_def
           split: prod.splits)

lemma primary_reject_no_seq_no:
  assumes "\<not> primary_write_ok st req"
  shows "fst (snd (primary_write_step req primary_term st)) = None"
    and "snd (snd (primary_write_step req primary_term st)) = st"
  using assms
  by (simp_all add: primary_write_step_def plan_as_primary_def primary_write_ok_def)

lemma primary_accept_step:
  assumes "primary_write_ok st req"
  shows "primary_write_step req primary_term st =
           (Primary_accept, Some (fst (apply_primary_accept req primary_term st)),
            snd (apply_primary_accept req primary_term st))"
  using assms
  by (simp add: primary_write_step_def plan_as_primary_def primary_write_ok_def
           split: prod.splits)

lemma apply_primary_accept_seq_no:
  "fst (apply_primary_accept req primary_term st) = lcp_max_seq_no (pes_lcp st) + 1"
  by (simp add: apply_primary_accept_def lcp_generate_seq_no_def Let_def
           split: prod.splits)

lemma primary_accept_assigns_seq_no:
  assumes "primary_write_ok st req"
  shows "fst (snd (primary_write_step req primary_term st)) =
           Some (lcp_max_seq_no (pes_lcp st) + 1)"
  using primary_accept_step[OF assms] apply_primary_accept_seq_no by simp

lemma primary_accept_updates_live_version:
  assumes "primary_write_ok st req"
    and "pwr_kind req = Primary_index"
    and "fst (primary_auto_id_step req (pes_auto_id st)) \<noteq> Some Lucene_add_document"
  shows "lvm_get (pes_version_map (snd (snd (primary_write_step req primary_term st))))
           (pwr_id req)
         = Some (Index_version (lcp_max_seq_no (pes_lcp st) + 1) primary_term
             (primary_assigned_version req st))"
proof -
  obtain mode aid' where
    step: "primary_auto_id_step req (pes_auto_id st) = (mode, aid')"
    by (cases "primary_auto_id_step req (pes_auto_id st)") auto
  from assms(3) step have "mode \<noteq> Some Lucene_add_document" by simp
  with assms(2) step show ?thesis
    using primary_accept_step[OF assms(1)]
    by (simp add: apply_primary_accept_def lcp_generate_seq_no_def lvm_put_index_def
                  lvm_get_def lvm_get_for_write_def Let_def split: prod.splits)
qed

lemma primary_append_only_maybe_puts:
  assumes "primary_write_ok st req"
    and "pwr_kind req = Primary_index"
    and mode: "fst (primary_auto_id_step req (pes_auto_id st)) = Some Lucene_add_document"
    and "\<not> lvm_is_safe_access_mode (pes_version_map st)"
  shows "lvm_tombstones
           (pes_version_map (snd (snd (primary_write_step req primary_term st))))
           (pwr_id req) = None"
    and "lvm_unsafe
           (pes_version_map (snd (snd (primary_write_step req primary_term st))))"
proof -
  obtain aid' where aid: "primary_auto_id_step req (pes_auto_id st) =
                            (Some Lucene_add_document, aid')"
    using mode by (cases "primary_auto_id_step req (pes_auto_id st)") auto
  from assms(2,4) aid show
    "lvm_tombstones
       (pes_version_map (snd (snd (primary_write_step req primary_term st))))
       (pwr_id req) = None"
    using primary_accept_step[OF assms(1)]
    by (simp add: apply_primary_accept_def lvm_maybe_put_index_def lvm_unsafe_def
                  Let_def split: prod.splits)
  from assms(2,4) aid show
    "lvm_unsafe
       (pes_version_map (snd (snd (primary_write_step req primary_term st))))"
    using primary_accept_step[OF assms(1)]
    by (simp add: apply_primary_accept_def lvm_maybe_put_index_def lvm_unsafe_def
                  Let_def split: prod.splits)
qed

text \<open>
  After an accept the id resolves to the new operation: through the version map
  for deletes, updates and safe-access appends, and through the Lucene doc
  values for an append the unsafe map skips. An append-only id has no map entry
  (unique auto-generated ids).
\<close>

lemma primary_accept_current_version:
  assumes fresh: "fst (primary_auto_id_step req (pes_auto_id st)) = Some Lucene_add_document
                    \<longrightarrow> lvm_get (pes_version_map st) (pwr_id req) = None"
  shows "primary_current_version (snd (apply_primary_accept req primary_term st)) (pwr_id req) =
           Some (case pwr_kind req of
                   Primary_index \<Rightarrow>
                     Index_version (lcp_max_seq_no (pes_lcp st) + 1) primary_term
                       (primary_assigned_version req st)
                 | Primary_delete \<Rightarrow>
                     Delete_version (lcp_max_seq_no (pes_lcp st) + 1) primary_term
                       (primary_assigned_version req st))"
proof (cases "pwr_kind req")
  case Primary_delete
  then show ?thesis
    by (simp add: apply_primary_accept_def primary_current_version_def
                  resolve_doc_version_def lcp_generate_seq_no_def lvm_put_delete_def
                  lvm_get_def lvm_get_for_write_def Let_def split: prod.splits)
next
  case Primary_index
  obtain mode aid' where step: "primary_auto_id_step req (pes_auto_id st) = (mode, aid')"
    by (cases "primary_auto_id_step req (pes_auto_id st)") auto
  show ?thesis
  proof (cases "mode = Some Lucene_add_document")
    case True
    with fresh step have none: "lvm_get (pes_version_map st) (pwr_id req) = None"
      by simp
    then have cur: "vl_map (lvm_current (pes_version_map st)) (pwr_id req) = None"
      and old: "vl_map (lvm_old (pes_version_map st)) (pwr_id req) = None"
      by (simp_all add: lvm_get_def lvm_get_for_write_def split: option.splits)
    from True Primary_index step cur old show ?thesis
      by (simp add: apply_primary_accept_def primary_current_version_def
                    resolve_doc_version_def lucene_version_of_def lucene_index_doc_def
                    lcp_generate_seq_no_def lvm_maybe_put_index_def lvm_put_index_def
                    lvm_get_def lvm_get_for_write_def Let_def split: prod.splits)
  next
    case False
    with Primary_index step show ?thesis
      by (simp add: apply_primary_accept_def primary_current_version_def
                    resolve_doc_version_def lcp_generate_seq_no_def lvm_put_index_def
                    lvm_get_def lvm_get_for_write_def Let_def split: prod.splits)
  qed
qed

lemma primary_accept_current_version_other:
  assumes "document_id \<noteq> pwr_id req"
  shows "primary_current_version (snd (apply_primary_accept req primary_term st)) document_id =
           primary_current_version st document_id"
  using assms
  by (simp add: apply_primary_accept_def primary_current_version_def
                resolve_doc_version_def lucene_version_of_def lucene_index_doc_def
                lucene_index_def lucene_delete_def lvm_put_index_def lvm_put_delete_def
                lvm_maybe_put_index_def lvm_get_def lvm_get_for_write_def Let_def
           split: prod.splits primary_write_kind.splits option.splits)

lemma primary_retry_auto_id_forces_update_mode:
  assumes "pwr_kind req = Primary_index"
    and "has_auto_generated_id (pwr_auto_id_timestamp req)"
    and "pwr_is_retry req"
  shows "fst (primary_auto_id_step req (pes_auto_id st)) =
           Some Lucene_update_document"
  using assms
  by (simp add: primary_auto_id_step_def retry_forces_update_document)

lemma primary_if_seq_match_shape:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows "primary_if_seq_ok cur req \<longleftrightarrow>
           \<not> current_not_found_or_deleted cur
           \<and> current_seq_no cur = Some if_seq_no
           \<and> current_primary_term cur = Some if_primary_term"
  using assms by (simp add: primary_if_seq_ok_def)

lemma primary_if_seq_rejects_not_found_or_deleted:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
    and "current_not_found_or_deleted cur"
  shows "\<not> primary_if_seq_ok cur req"
  using assms by (simp add: primary_if_seq_ok_def)

lemma primary_occ_match_shape:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows "primary_occ_ok cur req \<longleftrightarrow>
           \<not> current_not_found_or_deleted cur
           \<and> current_seq_no cur = Some if_seq_no
           \<and> current_primary_term cur = Some if_primary_term
           \<and> primary_version_ok cur req"
  using assms by (simp add: primary_occ_ok_def primary_if_seq_ok_def)

lemma primary_internal_match_any_reduces_to_if_seq:
  assumes "pwr_version_type req = Version_internal"
    and "pwr_version req = versions_match_any"
  shows "primary_occ_ok cur req \<longleftrightarrow> primary_if_seq_ok cur req"
  using assms
  by (simp add: primary_occ_ok_def primary_version_ok_def
                internal_match_any_never_conflicts)

text \<open>
  A compare-and-set request (\<open>ifSeqNo\<close>, \<open>ifPrimaryTerm\<close>, internal versioning,
  \<open>MATCH_ANY\<close>: the only form \<^verbatim>\<open>DocWriteRequest.validateSeqNoBasedCASParams\<close>
  ~315–347 allows) is accepted exactly when the current version is a live doc
  with that seqno and term.
\<close>

lemma primary_cas_ok_iff:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
    and "pwr_version_type req = Version_internal"
    and "pwr_version req = versions_match_any"
  shows "primary_occ_ok cur req \<longleftrightarrow>
           (\<exists>v. cur = Some v \<and> \<not> is_delete_version v
                \<and> lvv_seq_no v = if_seq_no \<and> lvv_primary_term v = if_primary_term)"
  using assms
  by (auto simp: primary_internal_match_any_reduces_to_if_seq primary_if_seq_ok_def
                 current_not_found_or_deleted_def current_seq_no_def
                 current_primary_term_def
           split: option.splits)

lemma primary_match_deleted_rejects_existing_index:
  assumes "pwr_version_type req = Version_internal"
    and "pwr_version req = versions_match_deleted"
    and "primary_if_seq_ok cur req"
    and "cur = Some v"
    and "\<not> is_delete_version v"
  shows "\<not> primary_occ_ok cur req"
  using assms
  by (simp add: primary_occ_ok_def primary_version_ok_def
                current_doc_version_def current_not_found_or_deleted_def
                internal_match_deleted_conflicts_iff_exists)

lemma primary_origin_document_failure_not_tragic:
  assumes "pwr_origin req = Origin_primary"
  shows "\<not> treat_document_failure_as_tragic (pwr_origin req)"
  using assms by (simp add: treat_document_failure_as_tragic_def)

lemma primary_accept_records_translog_location:
  assumes "primary_write_ok st req"
  shows "pes_last_translog_loc
           (snd (snd (primary_write_step req primary_term st))) \<noteq> None"
  using primary_accept_step[OF assms]
  by (simp add: apply_primary_accept_def translog_append_def Let_def split: prod.splits)

lemma apply_primary_accept_translog:
  "pes_translog (snd (apply_primary_accept req primary_term st)) =
     snd (translog_append
            (case pwr_kind req of
               Primary_index \<Rightarrow>
                 Translog_index (pwr_id req) (lcp_max_seq_no (pes_lcp st) + 1) primary_term
                   (primary_assigned_version req st) (pwr_content req)
             | Primary_delete \<Rightarrow>
                 Translog_delete (pwr_id req) (lcp_max_seq_no (pes_lcp st) + 1) primary_term
                   (primary_assigned_version req st))
            1 (pes_translog st))"
  by (simp add: apply_primary_accept_def lcp_generate_seq_no_def Let_def split: prod.splits)

lemma primary_delete_advances_msu:
  assumes "primary_write_ok st req"
    and "pwr_kind req = Primary_delete"
  shows "pes_msu (snd (snd (primary_write_step req primary_term st))) =
           advance_msu_on_update_or_delete
             (lcp_max_seq_no (pes_lcp st) + 1) (pes_msu st)"
  using primary_accept_step[OF assms(1)] assms(2)
  by (simp add: apply_primary_accept_def primary_advances_msu_def primary_auto_id_step_def
                lcp_generate_seq_no_def Let_def split: prod.splits)

lemma primary_append_only_preserves_msu:
  assumes "primary_write_ok st req"
    and "pwr_kind req = Primary_index"
    and mode: "fst (primary_auto_id_step req (pes_auto_id st)) = Some Lucene_add_document"
  shows "pes_msu (snd (snd (primary_write_step req primary_term st))) = pes_msu st"
proof -
  obtain aid' where aid: "primary_auto_id_step req (pes_auto_id st) =
                            (Some Lucene_add_document, aid')"
    using mode by (cases "primary_auto_id_step req (pes_auto_id st)") auto
  from assms(2) aid show ?thesis
    using primary_accept_step[OF assms(1)]
    by (simp add: apply_primary_accept_def primary_advances_msu_def Let_def
             split: prod.splits)
qed

lemma apply_primary_accept_msu:
  "pes_msu (snd (apply_primary_accept req pt st)) =
     (if primary_advances_msu req (fst (primary_auto_id_step req (pes_auto_id st))) st
      then advance_msu_on_update_or_delete (lcp_max_seq_no (pes_lcp st) + 1) (pes_msu st)
      else pes_msu st)"
proof -
  obtain mode aid' where m: "primary_auto_id_step req (pes_auto_id st) = (mode, aid')"
    by (cases "primary_auto_id_step req (pes_auto_id st)") auto
  then show ?thesis
    by (simp add: apply_primary_accept_def lcp_generate_seq_no_def Let_def split: prod.splits)
qed

end
