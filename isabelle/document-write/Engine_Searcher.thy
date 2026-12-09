theory Engine_Searcher
  imports Lucene
begin

section \<open>Engine searcher façade\<close>

text \<open>
  Façade over abstract Lucene for \<^verbatim>\<open>Engine.SearcherScope\<close> (pin
  \<^verbatim>\<open>index/engine/Engine.java\<close>): \<open>EXTERNAL\<close> vs \<open>INTERNAL\<close> advance separately.
  EXTERNAL visibility is only what was present at the last EXTERNAL refresh;
  INTERNAL may see a newer reader generation. This theory does not re-model
  Lucene segment layout — it tracks two generation cursors into one
  \<open>lucene_store\<close>.
\<close>

datatype searcher_scope = Searcher_external | Searcher_internal

record engine_searcher =
  es_store :: lucene_store
  es_external_generation :: lucene_generation
  es_internal_generation :: lucene_generation

definition engine_searcher_initial :: engine_searcher where
  "engine_searcher_initial =
     \<lparr>
       es_store               = lucene_initial,
       es_external_generation = 0,
       es_internal_generation = 0
     \<rparr>"

definition engine_searcher_well_formed :: "engine_searcher \<Rightarrow> bool" where
  "engine_searcher_well_formed es \<longleftrightarrow>
     es_external_generation es \<le> lucene_reader_generation (es_store es)
     \<and> es_internal_generation es \<le> lucene_reader_generation (es_store es)"

definition engine_index ::
  "document_id \<Rightarrow> document_content \<Rightarrow> engine_searcher \<Rightarrow> engine_searcher"
  where
  "engine_index document_id content es =
     es\<lparr>es_store := lucene_index document_id content (es_store es)\<rparr>"

definition engine_refresh_internal :: "engine_searcher \<Rightarrow> engine_searcher" where
  "engine_refresh_internal es =
     (let store' = lucene_refresh (es_store es)
      in es\<lparr>es_store := store', es_internal_generation := lucene_reader_generation store'\<rparr>)"

definition engine_refresh_external :: "engine_searcher \<Rightarrow> engine_searcher" where
  "engine_refresh_external es =
     (let store' = lucene_refresh (es_store es);
          gen = lucene_reader_generation store'
      in es\<lparr>
        es_store               := store',
        es_internal_generation := gen,
        es_external_generation := gen
      \<rparr>)"

text \<open>
  Visibility at a scope: content is visible if it is in the Lucene docs map and
  the scope’s generation has advanced at least once since the model started
  (generation \<open>> 0\<close>), matching “present in a refresh for that scope”. Ops
  written after the last refresh for that scope are not yet visible there.
  Because the abstract Lucene map updates immediately, we ghost the generation
  at which each id last changed.
\<close>

record engine_searcher_with_history =
  esh_searcher :: engine_searcher
  esh_last_change_gen :: "document_id \<rightharpoonup> lucene_generation"

definition engine_searcher_with_history_initial :: engine_searcher_with_history where
  "engine_searcher_with_history_initial =
     \<lparr>esh_searcher = engine_searcher_initial, esh_last_change_gen = Map.empty\<rparr>"

definition engine_index_tracked ::
  "document_id \<Rightarrow> document_content \<Rightarrow> engine_searcher_with_history \<Rightarrow>
     engine_searcher_with_history"
  where
  "engine_index_tracked document_id content esh =
     (let es = esh_searcher esh;
          gen = lucene_reader_generation (es_store es)
      in \<lparr>
        esh_searcher        = engine_index document_id content es,
        esh_last_change_gen = (esh_last_change_gen esh)(document_id \<mapsto> gen)
      \<rparr>)"

definition engine_delete_tracked ::
  "document_id \<Rightarrow> engine_searcher_with_history \<Rightarrow> engine_searcher_with_history"
  where
  "engine_delete_tracked document_id esh =
     (let es = esh_searcher esh;
          gen = lucene_reader_generation (es_store es);
          es' = es\<lparr>es_store := lucene_delete document_id (es_store es)\<rparr>
      in \<lparr>
        esh_searcher        = es',
        esh_last_change_gen = (esh_last_change_gen esh)(document_id \<mapsto> gen)
      \<rparr>)"

definition engine_refresh_internal_tracked ::
  "engine_searcher_with_history \<Rightarrow> engine_searcher_with_history"
  where
  "engine_refresh_internal_tracked esh =
     esh\<lparr>esh_searcher := engine_refresh_internal (esh_searcher esh)\<rparr>"

definition engine_refresh_external_tracked ::
  "engine_searcher_with_history \<Rightarrow> engine_searcher_with_history"
  where
  "engine_refresh_external_tracked esh =
     esh\<lparr>esh_searcher := engine_refresh_external (esh_searcher esh)\<rparr>"

definition scope_generation ::
  "engine_searcher \<Rightarrow> searcher_scope \<Rightarrow> lucene_generation"
  where
  "scope_generation es scope =
     (case scope of
        Searcher_external \<Rightarrow> es_external_generation es
      | Searcher_internal \<Rightarrow> es_internal_generation es)"

definition engine_visible_in_scope ::
  "engine_searcher_with_history \<Rightarrow> searcher_scope \<Rightarrow> document_id \<Rightarrow>
     document_content option"
  where
  "engine_visible_in_scope esh scope document_id =
     (case esh_last_change_gen esh document_id of
        None \<Rightarrow> None
      | Some change_gen \<Rightarrow>
          if change_gen < scope_generation (esh_searcher esh) scope
          then lucene_visible_at_reader
                 (es_store (esh_searcher esh)) document_id
          else None)"

lemma engine_refresh_external_advances_both:
  "es_external_generation (engine_refresh_external es) =
     Suc (lucene_reader_generation (es_store es))"
  and "es_internal_generation (engine_refresh_external es) =
         Suc (lucene_reader_generation (es_store es))"
  by (simp_all add: engine_refresh_external_def lucene_refresh_def Let_def)

lemma engine_refresh_internal_preserves_external:
  "es_external_generation (engine_refresh_internal es) = es_external_generation es"
  and "es_internal_generation (engine_refresh_internal es) =
         Suc (lucene_reader_generation (es_store es))"
  by (simp_all add: engine_refresh_internal_def lucene_refresh_def Let_def)

lemma engine_scopes_advance_separately:
  "es_external_generation (engine_refresh_internal es) = es_external_generation es"
  by (simp add: engine_refresh_internal_preserves_external)

lemma engine_not_visible_before_scope_refresh:
  assumes "esh_last_change_gen esh document_id = Some change_gen"
    and "\<not> change_gen < scope_generation (esh_searcher esh) scope"
  shows "engine_visible_in_scope esh scope document_id = None"
  using assms by (simp add: engine_visible_in_scope_def)

lemma engine_external_refresh_exposes_pre_refresh_ops:
  assumes "esh_last_change_gen esh document_id =
             Some (lucene_reader_generation (es_store (esh_searcher esh)))"
  shows "engine_visible_in_scope (engine_refresh_external_tracked esh) Searcher_external document_id =
         lucene_visible_at_reader
           (es_store (esh_searcher (engine_refresh_external_tracked esh)))
           document_id"
  using assms
  by (simp add: engine_visible_in_scope_def scope_generation_def
                engine_refresh_external_tracked_def
                engine_refresh_external_def lucene_refresh_def Let_def)

lemma engine_index_then_external_refresh_visible:
  "engine_visible_in_scope
       (engine_refresh_external_tracked
          (engine_index_tracked document_id content engine_searcher_with_history_initial))
       Searcher_external
       document_id
   =
    Some content"
  by (simp add: engine_index_tracked_def engine_refresh_external_tracked_def
                engine_visible_in_scope_def scope_generation_def
                engine_index_def engine_refresh_external_def
                engine_searcher_with_history_initial_def engine_searcher_initial_def
                lucene_initial_def lucene_index_def lucene_refresh_def
                lucene_visible_at_reader_def Let_def)

lemma engine_internal_refresh_does_not_advance_external:
  assumes "engine_searcher_well_formed (esh_searcher esh)"
    and "esh_last_change_gen esh document_id =
           Some (lucene_reader_generation (es_store (esh_searcher esh)))"
  shows "engine_visible_in_scope (engine_refresh_internal_tracked esh) Searcher_external document_id = None"
proof -
  let ?es = "esh_searcher esh"
  let ?gen = "lucene_reader_generation (es_store ?es)"
  from assms have "es_external_generation ?es \<le> ?gen"
    by (simp add: engine_searcher_well_formed_def)
  then have "\<not> ?gen < es_external_generation ?es" by simp
  moreover have "es_external_generation (engine_refresh_internal ?es) =
                   es_external_generation ?es"
    by (simp add: engine_refresh_internal_preserves_external)
  ultimately show ?thesis
    using assms(2)
    by (simp add: engine_refresh_internal_tracked_def engine_visible_in_scope_def
                  scope_generation_def)
qed

end
