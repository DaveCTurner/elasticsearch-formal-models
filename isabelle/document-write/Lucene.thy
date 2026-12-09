theory Lucene
  imports Predicates Version_Type
begin

section \<open>Abstract Lucene store\<close>

text \<open>
  Maximally abstract Lucene (DESIGN §2.2): only \<^emph>\<open>flush\<close>, \<^emph>\<open>refresh\<close>, and
  \<^emph>\<open>disk-to-disk copy\<close>. No segment layout or merges. Document contents use the
  shared \<open>document_content\<close> from \<open>Predicates\<close>.
  M92: a live doc written by the engine carries the \<^verbatim>\<open>_seq_no\<close>,
  \<^verbatim>\<open>_primary_term\<close> and \<^verbatim>\<open>_version\<close> doc values of its operation, which
  \<^verbatim>\<open>VersionsAndSeqNoResolver.loadDocIdAndVersion\<close> reads. A delete leaves no
  live doc (soft delete). Searcher copies index content only.
\<close>

type_synonym lucene_generation = nat

record lucene_doc_meta =
  ldm_seq_no :: seq_no
  ldm_primary_term :: primary_term
  ldm_version :: doc_version

record lucene_store =
  lucene_docs :: "document_id \<Rightarrow> document_content option"
  lucene_meta :: "document_id \<Rightarrow> lucene_doc_meta option"
  lucene_reader_generation :: lucene_generation
  lucene_flushed_generation :: lucene_generation

definition lucene_initial :: lucene_store where
  "lucene_initial =
     \<lparr>lucene_docs = Map.empty,
      lucene_meta = Map.empty,
      lucene_reader_generation = 0,
      lucene_flushed_generation = 0\<rparr>"

definition lucene_index :: "document_id \<Rightarrow> document_content \<Rightarrow> lucene_store \<Rightarrow> lucene_store" where
  "lucene_index document_id content store =
     store\<lparr>lucene_docs := (lucene_docs store)(document_id \<mapsto> content)\<rparr>"

definition lucene_index_doc ::
  "document_id \<Rightarrow> document_content \<Rightarrow> lucene_doc_meta \<Rightarrow> lucene_store \<Rightarrow> lucene_store"
  where
  "lucene_index_doc document_id content meta store =
     (lucene_index document_id content store)\<lparr>
       lucene_meta := (lucene_meta store)(document_id \<mapsto> meta)\<rparr>"

definition lucene_delete :: "document_id \<Rightarrow> lucene_store \<Rightarrow> lucene_store" where
  "lucene_delete document_id store =
     store\<lparr>lucene_docs := (lucene_docs store)(document_id := None),
           lucene_meta := (lucene_meta store)(document_id := None)\<rparr>"

definition lucene_refresh :: "lucene_store \<Rightarrow> lucene_store" where
  "lucene_refresh store =
     store\<lparr>lucene_reader_generation := Suc (lucene_reader_generation store)\<rparr>"

definition lucene_flush :: "lucene_store \<Rightarrow> lucene_store" where
  "lucene_flush store =
     store\<lparr>lucene_flushed_generation := lucene_reader_generation store\<rparr>"

text \<open>
  Disk-to-disk copy for recovery: the target receives the source’s flushed
  durable point (docs as of the source store — abstract snapshot of the map and
  flushed generation). Reader generation on the target starts at the flushed
  generation (no newer unflushed reader).
\<close>

definition lucene_disk_copy :: "lucene_store \<Rightarrow> lucene_store" where
  "lucene_disk_copy source =
     \<lparr>lucene_docs = lucene_docs source,
      lucene_meta = lucene_meta source,
      lucene_reader_generation = lucene_flushed_generation source,
      lucene_flushed_generation = lucene_flushed_generation source\<rparr>"

definition lucene_visible_at_reader :: "lucene_store \<Rightarrow> document_id \<Rightarrow> document_content option" where
  "lucene_visible_at_reader store document_id = lucene_docs store document_id"

lemma lucene_refresh_advances_reader:
  "lucene_reader_generation (lucene_refresh store) = Suc (lucene_reader_generation store)"
  by (simp add: lucene_refresh_def)

lemma lucene_flush_sets_flushed_to_reader:
  "lucene_flushed_generation (lucene_flush store) = lucene_reader_generation store"
  by (simp add: lucene_flush_def)

lemma lucene_flush_preserves_docs:
  "lucene_docs (lucene_flush store) = lucene_docs store"
  by (simp add: lucene_flush_def)

lemma lucene_disk_copy_matches_flushed_generation:
  "lucene_flushed_generation (lucene_disk_copy source) = lucene_flushed_generation source"
  and "lucene_reader_generation (lucene_disk_copy source) = lucene_flushed_generation source"
  and "lucene_docs (lucene_disk_copy source) = lucene_docs source"
  by (simp_all add: lucene_disk_copy_def)

lemma lucene_index_then_visible:
  "lucene_visible_at_reader (lucene_index document_id content store) document_id = Some content"
  by (simp add: lucene_index_def lucene_visible_at_reader_def)

end
