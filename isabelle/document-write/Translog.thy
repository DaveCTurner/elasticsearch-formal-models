theory Translog
  imports Predicates Version_Type
begin

section \<open>Translog\<close>

text \<open>
  Abstract \<^verbatim>\<open>Translog\<close> (pin \<^verbatim>\<open>index/translog/Translog.java\<close>): append assigns a
  location; read by location returns the appended operation when still present;
  sync advances the durable frontier; locations are ordered by generation then
  offset (see \<open>Identifiers.translog_location_le\<close>).

  M100: an operation carries what \<^verbatim>\<open>Translog.Index\<close>, \<^verbatim>\<open>Translog.Delete\<close> and
  \<^verbatim>\<open>Translog.NoOp\<close> carry in this model: id, seqno, primary term, version and
  source for an index, the same without the source for a delete, and seqno
  and term for a no-op (its reason is not modelled).
\<close>

datatype translog_operation =
    Translog_index document_id seq_no primary_term doc_version document_content
  | Translog_delete document_id seq_no primary_term doc_version
  | Translog_no_op seq_no primary_term

record translog =
  tl_generation :: nat
  tl_next_offset :: nat
  tl_ops :: "translog_location \<rightharpoonup> translog_operation"
  tl_synced :: "translog_location option"

definition translog_initial :: translog where
  "translog_initial =
     \<lparr>
       tl_generation  = 1,
       tl_next_offset = 0,
       tl_ops         = Map.empty,
       tl_synced      = None
     \<rparr>"

definition translog_append ::
  "translog_operation \<Rightarrow> nat \<Rightarrow> translog \<Rightarrow> translog_location \<times> translog"
  where
  "translog_append operation payload_size tr =
     (let loc = Translog_location (tl_generation tr) (tl_next_offset tr) payload_size
      in (loc,
          tr\<lparr>
            tl_ops         := (tl_ops tr)(loc \<mapsto> operation),
            tl_next_offset := tl_next_offset tr + payload_size
          \<rparr>))"

definition translog_read ::
  "translog \<Rightarrow> translog_location \<Rightarrow> translog_operation option"
  where
  "translog_read tr loc = tl_ops tr loc"

definition translog_sync_up_to :: "translog_location \<Rightarrow> translog \<Rightarrow> translog" where
  "translog_sync_up_to loc tr =
     (if \<exists>op. tl_ops tr loc = Some op
      then tr\<lparr>tl_synced :=
             (case tl_synced tr of
                None \<Rightarrow> Some loc
              | Some prev \<Rightarrow>
                  if prev \<le>\<^sub>t\<^sub>l loc then Some loc else Some prev)\<rparr>
      else tr)"

definition translog_synced_covers :: "translog \<Rightarrow> translog_location \<Rightarrow> bool" where
  "translog_synced_covers tr loc \<longleftrightarrow>
     (case tl_synced tr of
        None \<Rightarrow> False
      | Some synced \<Rightarrow> loc \<le>\<^sub>t\<^sub>l synced)"

lemma translog_append_assigns_location:
  shows "fst (translog_append operation payload_size tr)
         = Translog_location (tl_generation tr) (tl_next_offset tr) payload_size"
    and "translog_read (snd (translog_append operation payload_size tr))
           (fst (translog_append operation payload_size tr)) = Some operation"
  by (simp_all add: translog_append_def translog_read_def Let_def)

lemma translog_append_preserves_other_reads:
  assumes "loc \<noteq> fst (translog_append operation payload_size tr)"
  shows "translog_read (snd (translog_append operation payload_size tr)) loc =
           translog_read tr loc"
  using assms by (simp add: translog_append_def translog_read_def Let_def)

lemma translog_append_locations_ordered:
  assumes "payload_size > 0"
  shows "fst (translog_append operation payload_size tr)
           \<le>\<^sub>t\<^sub>l fst (translog_append
                          operation'
                          payload_size'
                          (snd (translog_append operation payload_size tr)))"
  using assms by (simp add: translog_append_def translog_location_le_def Let_def)

lemma translog_sync_covers_synced_location:
  assumes "translog_read tr loc = Some operation"
  shows "translog_synced_covers (translog_sync_up_to loc tr) loc"
proof -
  from assms have "tl_ops tr loc = Some operation"
    by (simp add: translog_read_def)
  then show ?thesis
  proof (cases "tl_synced tr")
    case None
    then show ?thesis
      using \<open>tl_ops tr loc = Some operation\<close>
      by (simp add: translog_sync_up_to_def translog_synced_covers_def
                    translog_location_le_refl)
  next
    case (Some prev)
    then show ?thesis
      using \<open>tl_ops tr loc = Some operation\<close> translog_location_le_total[of prev loc]
      by (auto simp: translog_sync_up_to_def translog_synced_covers_def
                     translog_location_le_refl)
  qed
qed

lemma translog_sync_monotone:
  assumes "translog_synced_covers tr loc"
    and "loc \<le>\<^sub>t\<^sub>l loc'"
    and "translog_read tr loc' = Some operation"
  shows "translog_synced_covers (translog_sync_up_to loc' tr) loc"
  using assms
  by (cases "tl_synced tr")
     (auto simp: translog_sync_up_to_def translog_synced_covers_def
                 translog_read_def intro: translog_location_le_trans)

lemma translog_append_fields:
  "tl_ops (snd (translog_append operation payload_size tr)) =
     (tl_ops tr)(Translog_location (tl_generation tr) (tl_next_offset tr) payload_size
                   \<mapsto> operation)"
  "tl_next_offset (snd (translog_append operation payload_size tr)) =
     tl_next_offset tr + payload_size"
  "tl_generation (snd (translog_append operation payload_size tr)) = tl_generation tr"
  "tl_synced (snd (translog_append operation payload_size tr)) = tl_synced tr"
  by (simp_all add: translog_append_def Let_def)

lemma translog_sync_up_to_fields [simp]:
  "tl_ops (translog_sync_up_to loc tr) = tl_ops tr"
  "tl_next_offset (translog_sync_up_to loc tr) = tl_next_offset tr"
  "tl_generation (translog_sync_up_to loc tr) = tl_generation tr"
  by (simp_all add: translog_sync_up_to_def)

text \<open>A sync never moves the synced frontier back.\<close>

lemma translog_sync_keeps_covers:
  assumes "translog_synced_covers tr loc"
  shows "translog_synced_covers (translog_sync_up_to loc' tr) loc"
  using assms
  by (cases "tl_synced tr")
     (auto simp: translog_sync_up_to_def translog_synced_covers_def
           intro: translog_location_le_trans)

lemma translog_sync_up_to_covers:
  assumes "tl_ops tr loc = Some operation"
  shows "translog_synced_covers (translog_sync_up_to loc tr) loc"
  using assms translog_sync_covers_synced_location[of tr loc operation]
  by (simp add: translog_read_def)

end
