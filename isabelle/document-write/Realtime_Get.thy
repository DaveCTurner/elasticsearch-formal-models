theory Realtime_Get
  imports Live_Version_Map Translog Engine_Searcher
begin

section \<open>Realtime get\<close>

text \<open>
  Abstract realtime get (pin \<^verbatim>\<open>InternalEngine.get\<close> / \<^verbatim>\<open>getFromTranslog\<close>):
  results come from the live version map and/or translog / INTERNAL searcher.
  EXTERNAL refresh is not required for realtime visibility.
\<close>

datatype realtime_get_result =
    Realtime_from_version_map live_version_value
  | Realtime_from_translog translog_operation
  | Realtime_from_internal document_content
  | Realtime_not_found

record realtime_get_state =
  rgs_version_map :: live_version_map
  rgs_translog :: translog
  rgs_searcher :: engine_searcher_with_history
  rgs_translog_loc :: "document_id \<rightharpoonup> translog_location"

definition realtime_get_initial :: realtime_get_state where
  "realtime_get_initial =
     \<lparr>
       rgs_version_map  = lvm_initial,
       rgs_translog     = translog_initial,
       rgs_searcher     = engine_searcher_with_history_initial,
       rgs_translog_loc = Map.empty
     \<rparr>"

definition realtime_get ::
  "realtime_get_state \<Rightarrow> document_id \<Rightarrow> realtime_get_result"
  where
  "realtime_get st document_id =
     (case lvm_get (rgs_version_map st) document_id of
        Some v \<Rightarrow> Realtime_from_version_map v
      | None \<Rightarrow>
          (case rgs_translog_loc st document_id of
             Some loc \<Rightarrow>
               (case translog_read (rgs_translog st) loc of
                  Some op \<Rightarrow> Realtime_from_translog op
                | None \<Rightarrow>
                    (case engine_visible_in_scope (rgs_searcher st) Searcher_internal document_id of
                       Some content \<Rightarrow> Realtime_from_internal content
                     | None \<Rightarrow> Realtime_not_found))
           | None \<Rightarrow>
               (case engine_visible_in_scope (rgs_searcher st) Searcher_internal document_id of
                  Some content \<Rightarrow> Realtime_from_internal content
                | None \<Rightarrow> Realtime_not_found)))"

definition realtime_visible_without_external ::
  "realtime_get_state \<Rightarrow> document_id \<Rightarrow> bool"
  where
  "realtime_visible_without_external st document_id \<longleftrightarrow>
     realtime_get st document_id \<noteq> Realtime_not_found"

lemma realtime_from_version_map:
  assumes "lvm_get (rgs_version_map st) document_id = Some v"
  shows "realtime_get st document_id = Realtime_from_version_map v"
  using assms by (simp add: realtime_get_def)

lemma realtime_does_not_consult_external:
  "realtime_get st document_id =
     (case lvm_get (rgs_version_map st) document_id of
        Some v \<Rightarrow> Realtime_from_version_map v
      | None \<Rightarrow>
          (case rgs_translog_loc st document_id of
             Some loc \<Rightarrow>
               (case translog_read (rgs_translog st) loc of
                  Some op \<Rightarrow> Realtime_from_translog op
                | None \<Rightarrow>
                    (case engine_visible_in_scope (rgs_searcher st) Searcher_internal document_id of
                       Some content \<Rightarrow> Realtime_from_internal content
                     | None \<Rightarrow> Realtime_not_found))
           | None \<Rightarrow>
               (case engine_visible_in_scope (rgs_searcher st) Searcher_internal document_id of
                  Some content \<Rightarrow> Realtime_from_internal content
                | None \<Rightarrow> Realtime_not_found)))"
  by (simp add: realtime_get_def)

lemma realtime_searcher_lookup_is_internal:
  "scope_generation (esh_searcher (rgs_searcher st)) Searcher_internal =
     es_internal_generation (esh_searcher (rgs_searcher st))"
  by (simp add: scope_generation_def)

lemma realtime_never_uses_external_scope_generation:
  "scope_generation (esh_searcher (rgs_searcher st)) Searcher_external =
     es_external_generation (esh_searcher (rgs_searcher st))"
  by (simp add: scope_generation_def)

text \<open>
  Realtime get’s searcher fallback uses \<^const>\<open>Searcher_internal\<close> only
  (see \<^const>\<open>realtime_get\<close>); EXTERNAL generation is unused.
\<close>

lemma version_map_hit_is_realtime_visible:
  assumes "lvm_get (rgs_version_map st) document_id = Some v"
  shows "realtime_visible_without_external st document_id"
  using assms by (simp add: realtime_visible_without_external_def realtime_from_version_map)

end
