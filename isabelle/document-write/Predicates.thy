theory Predicates
  imports Identifiers
begin

section \<open>Visibility and OCC predicates (shapes frozen at M1)\<close>

text \<open>
  These definitions fix the \<^emph>\<open>shapes\<close> used by headline sketches T1–T3 in
  README §4. M40 refines the opaque roles over \<^verbatim>\<open>system_state\<close> in
  \<^verbatim>\<open>Predicates_System\<close> (acked / refreshed_for / serving_* / visibility /
  OCC). This theory keeps \<^verbatim>\<open>document_content\<close> and the abstract carriers for
  early components (e.g. Lucene).
\<close>

subsection \<open>Document content\<close>

datatype document_content = Doc_bytes nat | Doc_deleted

subsection \<open>Abstract execution and shard view\<close>

text \<open>
  Opaque carriers for a full-system execution and a per-copy view. Later
  milestones replace the internals by refining how predicates are defined over
  concrete states; the predicate \<^emph>\<open>names\<close> stay.
\<close>

typedecl execution
typedecl shard_view
typedecl write_op
typedecl shard_copy

consts doc_id_of :: "write_op \<Rightarrow> document_id"
consts content_of_op :: "write_op \<Rightarrow> document_content"
consts state_of_copy :: "execution \<Rightarrow> shard_copy \<Rightarrow> shard_view"

subsection \<open>Ack, refresh, visibility, OCC\<close>

text \<open>\<open>acked exec op\<close>: client received success after modelled post-write obligations.\<close>

consts acked :: "execution \<Rightarrow> write_op \<Rightarrow> bool"

text \<open>\<open>refreshed_for exec op\<close>: WAIT_UNTIL/IMMEDIATE obligations completed before ack.\<close>

consts refreshed_for :: "execution \<Rightarrow> write_op \<Rightarrow> bool"

text \<open>Realtime get visibility (version map / translog / INTERNAL) — not EXTERNAL.\<close>

consts realtime_visible :: "shard_view \<Rightarrow> document_id \<Rightarrow> document_content \<Rightarrow> bool"

text \<open>EXTERNAL searcher presence for an id.\<close>

consts search_visible :: "shard_view \<Rightarrow> document_id \<Rightarrow> document_content \<Rightarrow> bool"

text \<open>Which copies may serve realtime get / search for an id.\<close>

consts serving_realtime :: "execution \<Rightarrow> shard_copy \<Rightarrow> document_id \<Rightarrow> bool"
consts serving_search :: "execution \<Rightarrow> shard_copy \<Rightarrow> document_id \<Rightarrow> bool"

text \<open>Live content used by OCC; \<open>occ_match\<close> requires both seqno and primary term.\<close>

consts live_content :: "shard_view \<Rightarrow> document_id \<Rightarrow> document_content option"
consts live_seq_no :: "shard_view \<Rightarrow> document_id \<Rightarrow> seq_no option"
consts live_primary_term :: "shard_view \<Rightarrow> document_id \<Rightarrow> primary_term option"

definition occ_match :: "shard_view \<Rightarrow> document_id \<Rightarrow> seq_no \<Rightarrow> primary_term \<Rightarrow> bool" where
  "occ_match shard_view document_id if_seq_no if_primary_term \<longleftrightarrow>
     live_seq_no shard_view document_id = Some if_seq_no
     \<and> live_primary_term shard_view document_id = Some if_primary_term"

text \<open>
  Headline theorem \<^emph>\<open>shapes\<close> are frozen in README §4 and quantify over the
  consts above. They are proved only at M18–M20 over the composed system.
\<close>

lemma occ_match_requires_seq_no:
  "occ_match shard_view document_id if_seq_no if_primary_term \<Longrightarrow>
     live_seq_no shard_view document_id = Some if_seq_no"
  by (simp add: occ_match_def)

lemma occ_match_requires_primary_term:
  "occ_match shard_view document_id if_seq_no if_primary_term \<Longrightarrow>
     live_primary_term shard_view document_id = Some if_primary_term"
  by (simp add: occ_match_def)

end
