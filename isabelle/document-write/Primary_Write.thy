theory Primary_Write
  imports Live_Version_Map Local_Checkpoint_Tracker Auto_Id Operation_Origin
    Lucene Translog Max_Seq_No_Of_Updates
begin

section \<open>Primary write path\<close>

text \<open>
  Abstract primary index/delete planning (pin \<^verbatim>\<open>InternalEngine.planIndexingAsPrimary\<close>
  / \<^verbatim>\<open>planDeletionAsPrimary\<close>): OCC against the live version map runs
  \<^emph>\<open>before\<close> seqno assignment. Accept ⇒ generate seqno and update the map;
  reject ⇒ no seqno and live content unchanged. M46 adds auto-ID timestamp /
  isRetry fields and advances \<^verbatim>\<open>Auto_Id\<close> clocks on accept for index ops.
  M53: requests carry \<^verbatim>\<open>Operation.Origin\<close>; primary planning expects
  \<open>Origin_primary\<close> (document failure on primary is not tragic).
  M58: \<^verbatim>\<open>VersionType\<close> / MATCH_* OCC after ifSeqNo/ifPrimaryTerm, matching
  \<^verbatim>\<open>planIndexingAsPrimaryWithVersion\<close>; accept stores \<open>updateVersion\<close>.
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

datatype primary_plan_outcome =
    Primary_accept
  | Primary_reject_occ

definition live_seq_no_of :: "live_version_map \<Rightarrow> document_id \<Rightarrow> seq_no option" where
  "live_seq_no_of m document_id =
     (case lvm_get m document_id of
        None \<Rightarrow> None
      | Some v \<Rightarrow> Some (lvv_seq_no v))"

definition live_primary_term_of :: "live_version_map \<Rightarrow> document_id \<Rightarrow> primary_term option"
  where
  "live_primary_term_of m document_id =
     (case lvm_get m document_id of
        None \<Rightarrow> None
      | Some v \<Rightarrow> Some (lvv_primary_term v))"

definition live_doc_version_of :: "live_version_map \<Rightarrow> document_id \<Rightarrow> doc_version" where
  "live_doc_version_of m document_id =
     (case lvm_get m document_id of
        None \<Rightarrow> versions_not_found
      | Some v \<Rightarrow> lvv_doc_version v)"

definition live_not_found_or_deleted :: "live_version_map \<Rightarrow> document_id \<Rightarrow> bool" where
  "live_not_found_or_deleted m document_id \<longleftrightarrow>
     (case lvm_get m document_id of
        None \<Rightarrow> True
      | Some v \<Rightarrow> is_delete_version v)"

text \<open>
  Java \<^verbatim>\<open>planIndexingAsPrimary\<close> / \<^verbatim>\<open>planDeletionAsPrimary\<close>
  (\<^verbatim>\<open>InternalEngine\<close> ~2125–2135, ~2630–2639): if \<open>ifSeqNo\<close> is assigned and
  the live version is missing or a delete, the plan is a version conflict —
  even when a tombstone happens to carry the same seqno/term (FIDELITY_GAPS B1).
\<close>

definition primary_if_seq_ok :: "live_version_map \<Rightarrow> primary_write_request \<Rightarrow> bool" where
  "primary_if_seq_ok m req \<longleftrightarrow>
     (case (pwr_if_seq_no req, pwr_if_primary_term req) of
        (None, None) \<Rightarrow> True
      | (Some if_seq_no, Some if_primary_term) \<Rightarrow>
          \<not> live_not_found_or_deleted m (pwr_id req)
        \<and> live_seq_no_of m (pwr_id req) = Some if_seq_no
        \<and> live_primary_term_of m (pwr_id req) = Some if_primary_term
      | _ \<Rightarrow> False)"

definition primary_version_ok :: "live_version_map \<Rightarrow> primary_write_request \<Rightarrow> bool" where
  "primary_version_ok m req \<longleftrightarrow>
     \<not> is_version_conflict_for_writes
          (pwr_version_type req)
          (live_doc_version_of m (pwr_id req))
          (pwr_version req)
          (live_not_found_or_deleted m (pwr_id req))"

definition primary_occ_ok :: "live_version_map \<Rightarrow> primary_write_request \<Rightarrow> bool" where
  "primary_occ_ok m req \<longleftrightarrow>
     primary_if_seq_ok m req \<and> primary_version_ok m req"

definition plan_as_primary ::
  "live_version_map \<Rightarrow> primary_write_request \<Rightarrow> primary_plan_outcome"
  where
  "plan_as_primary m req =
     (if primary_occ_ok m req then Primary_accept else Primary_reject_occ)"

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

definition primary_auto_id_step ::
  "primary_write_request \<Rightarrow> auto_id_state \<Rightarrow>
     lucene_index_mode option \<times> auto_id_state"
  where
  "primary_auto_id_step req st =
     (if pwr_kind req = Primary_index then
        plan_auto_id_index_mode (pwr_auto_id_timestamp req) (pwr_is_retry req) st
      else (None, st))"

text \<open>
  Java advances MSU on primary when the op is not a pure append
  (\<^verbatim>\<open>InternalEngine\<close> ~1388–1391): deletes and Lucene updates, not
  \<^verbatim>\<open>addDocument\<close> append-only creates (FIDELITY_GAPS B3).
\<close>

definition primary_advances_msu ::
  "primary_write_request \<Rightarrow> lucene_index_mode option \<Rightarrow> bool"
  where
  "primary_advances_msu req mode \<longleftrightarrow>
     pwr_kind req = Primary_delete
     \<or> mode \<noteq> Some Lucene_add_document"

definition apply_primary_accept ::
  "primary_write_request \<Rightarrow> primary_term \<Rightarrow> primary_engine_state \<Rightarrow>
     seq_no \<times> primary_engine_state"
  where
  "apply_primary_accept req primary_term st =
     (let (seq_no, lcp') = lcp_generate_seq_no (pes_lcp st);
          (mode, aid') = primary_auto_id_step req (pes_auto_id st);
          lucene' =
            (case pwr_kind req of
               Primary_index \<Rightarrow>
                 lucene_index (pwr_id req) (pwr_content req) (pes_lucene st)
             | Primary_delete \<Rightarrow>
                 lucene_delete (pwr_id req) (pes_lucene st));
          (loc, tr') =
             translog_append (undefined :: translog_operation) 1 (pes_translog st);
          doc_ver = update_version (pwr_version_type req)
                      (live_doc_version_of (pes_version_map st) (pwr_id req))
                      (pwr_version req);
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
          msu' = (if primary_advances_msu req mode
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
     (case plan_as_primary (pes_version_map st) req of
        Primary_reject_occ \<Rightarrow> (Primary_reject_occ, None, st)
      | Primary_accept \<Rightarrow>
          (let (seq_no, st') = apply_primary_accept req primary_term st
           in (Primary_accept, Some seq_no, st')))"

lemma plan_reject_when_occ_fails:
  assumes "\<not> primary_occ_ok m req"
  shows "plan_as_primary m req = Primary_reject_occ"
  using assms by (simp add: plan_as_primary_def)

lemma plan_accept_when_occ_ok:
  assumes "primary_occ_ok m req"
  shows "plan_as_primary m req = Primary_accept"
  using assms by (simp add: plan_as_primary_def)

lemma primary_reject_leaves_state:
  assumes "plan_as_primary (pes_version_map st) req = Primary_reject_occ"
  shows "primary_write_step req primary_term st = (Primary_reject_occ, None, st)"
  using assms by (simp add: primary_write_step_def)

lemma primary_reject_no_seq_no:
  assumes "¬ primary_occ_ok (pes_version_map st) req"
  shows "fst (snd (primary_write_step req primary_term st)) = None"
    and "snd (snd (primary_write_step req primary_term st)) = st"
  using assms
  by (simp_all add: primary_write_step_def plan_as_primary_def)

lemma primary_accept_outcome:
  assumes "primary_occ_ok (pes_version_map st) req"
  shows "fst (primary_write_step req primary_term st) = Primary_accept"
  using assms
  by (simp add: primary_write_step_def plan_as_primary_def split: prod.splits)

lemma primary_accept_assigns_seq_no:
  assumes "primary_occ_ok (pes_version_map st) req"
  shows "fst (snd (primary_write_step req primary_term st)) =
           Some (lcp_max_seq_no (pes_lcp st) + 1)"
  using assms
  by (simp add: primary_write_step_def plan_as_primary_def apply_primary_accept_def
                lcp_generate_seq_no_def Let_def split: prod.splits)

lemma primary_accept_updates_live_version:
  assumes "primary_occ_ok (pes_version_map st) req"
    and "pwr_kind req = Primary_index"
    and "fst (primary_auto_id_step req (pes_auto_id st)) \<noteq> Some Lucene_add_document"
  shows "lvm_get (pes_version_map (snd (snd (primary_write_step req primary_term st))))
           (pwr_id req)
         = Some (Index_version (lcp_max_seq_no (pes_lcp st) + 1) primary_term
             (update_version (pwr_version_type req)
                (live_doc_version_of (pes_version_map st) (pwr_id req))
                (pwr_version req)))"
proof -
  obtain mode aid' where
    step: "primary_auto_id_step req (pes_auto_id st) = (mode, aid')"
    by (cases "primary_auto_id_step req (pes_auto_id st)") auto
  from assms(3) step have "mode \<noteq> Some Lucene_add_document" by simp
  with assms(1,2) step show ?thesis
    by (simp add: primary_write_step_def plan_as_primary_def apply_primary_accept_def
                  lcp_generate_seq_no_def lvm_put_index_def lvm_get_def
                  lvm_get_for_write_def Let_def split: prod.splits)
qed

lemma primary_append_only_maybe_puts:
  assumes "primary_occ_ok (pes_version_map st) req"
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
  from assms(1,2,4) aid show
    "lvm_tombstones
       (pes_version_map (snd (snd (primary_write_step req primary_term st))))
       (pwr_id req) = None"
    by (simp add: primary_write_step_def plan_as_primary_def apply_primary_accept_def
                  lvm_maybe_put_index_def lvm_unsafe_def Let_def split: prod.splits)
  from assms(1,2,4) aid show
    "lvm_unsafe
       (pes_version_map (snd (snd (primary_write_step req primary_term st))))"
    by (simp add: primary_write_step_def plan_as_primary_def apply_primary_accept_def
                  lvm_maybe_put_index_def lvm_unsafe_def Let_def split: prod.splits)
qed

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
  shows "primary_if_seq_ok m req \<longleftrightarrow>
           \<not> live_not_found_or_deleted m (pwr_id req)
           \<and> live_seq_no_of m (pwr_id req) = Some if_seq_no
           \<and> live_primary_term_of m (pwr_id req) = Some if_primary_term"
  using assms by (simp add: primary_if_seq_ok_def)

lemma primary_if_seq_rejects_not_found_or_deleted:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
    and "live_not_found_or_deleted m (pwr_id req)"
  shows "\<not> primary_if_seq_ok m req"
  using assms by (simp add: primary_if_seq_ok_def)

lemma primary_occ_match_shape:
  assumes "pwr_if_seq_no req = Some if_seq_no"
    and "pwr_if_primary_term req = Some if_primary_term"
  shows "primary_occ_ok m req \<longleftrightarrow>
           \<not> live_not_found_or_deleted m (pwr_id req)
           \<and> live_seq_no_of m (pwr_id req) = Some if_seq_no
           \<and> live_primary_term_of m (pwr_id req) = Some if_primary_term
           \<and> primary_version_ok m req"
  using assms by (simp add: primary_occ_ok_def primary_if_seq_ok_def)

lemma primary_internal_match_any_reduces_to_if_seq:
  assumes "pwr_version_type req = Version_internal"
    and "pwr_version req = versions_match_any"
  shows "primary_occ_ok m req \<longleftrightarrow> primary_if_seq_ok m req"
  using assms
  by (simp add: primary_occ_ok_def primary_version_ok_def
                internal_match_any_never_conflicts)

lemma primary_match_deleted_rejects_existing_index:
  assumes "pwr_version_type req = Version_internal"
    and "pwr_version req = versions_match_deleted"
    and "primary_if_seq_ok m req"
    and "lvm_get m (pwr_id req) = Some v"
    and "\<not> is_delete_version v"
  shows "\<not> primary_occ_ok m req"
  using assms
  by (simp add: primary_occ_ok_def primary_version_ok_def
                live_doc_version_of_def live_not_found_or_deleted_def
                internal_match_deleted_conflicts_iff_exists)

lemma primary_origin_document_failure_not_tragic:
  assumes "pwr_origin req = Origin_primary"
  shows "\<not> treat_document_failure_as_tragic (pwr_origin req)"
  using assms by (simp add: treat_document_failure_as_tragic_def)

lemma primary_accept_records_translog_location:
  assumes "primary_occ_ok (pes_version_map st) req"
  shows "pes_last_translog_loc
           (snd (snd (primary_write_step req primary_term st))) \<noteq> None"
  using assms
  by (simp add: primary_write_step_def plan_as_primary_def apply_primary_accept_def
                translog_append_def Let_def split: prod.splits)

lemma primary_delete_advances_msu:
  assumes "primary_occ_ok (pes_version_map st) req"
    and "pwr_kind req = Primary_delete"
  shows "pes_msu (snd (snd (primary_write_step req primary_term st))) =
           advance_msu_on_update_or_delete
             (lcp_max_seq_no (pes_lcp st) + 1) (pes_msu st)"
  using assms
  by (simp add: primary_write_step_def plan_as_primary_def apply_primary_accept_def
                primary_advances_msu_def primary_auto_id_step_def
                lcp_generate_seq_no_def Let_def split: prod.splits)

lemma primary_append_only_preserves_msu:
  assumes "primary_occ_ok (pes_version_map st) req"
    and "pwr_kind req = Primary_index"
    and mode: "fst (primary_auto_id_step req (pes_auto_id st)) = Some Lucene_add_document"
  shows "pes_msu (snd (snd (primary_write_step req primary_term st))) = pes_msu st"
proof -
  obtain aid' where aid: "primary_auto_id_step req (pes_auto_id st) =
                            (Some Lucene_add_document, aid')"
    using mode by (cases "primary_auto_id_step req (pes_auto_id st)") auto
  from assms(1,2) aid show ?thesis
    by (simp add: primary_write_step_def plan_as_primary_def apply_primary_accept_def
                  primary_advances_msu_def Let_def split: prod.splits)
qed

end
