theory Refresh_API
  imports Refresh_Listeners
begin

section \<open>Public shard refresh API (M56–M57)\<close>

text \<open>
  Abstract \<^verbatim>\<open>TransportShardRefreshAction\<close> / public \<^verbatim>\<open>IndexShard.refresh\<close>
  (M56) plus tagged refresh sources and the WAIT_UNTIL
  \<^verbatim>\<open>forceRefresh\<close> rare path when listener capacity is exceeded (M57 /
  \<^verbatim>\<open>RefreshListeners\<close> / \<^verbatim>\<open>too_many_listeners\<close>).
\<close>

datatype refresh_source =
    Refresh_src_schedule
  | Refresh_src_post_recovery
  | Refresh_src_recovery_finalization
  | Refresh_src_too_many_listeners
  | Refresh_src_api
  | Refresh_src_write_immediate

definition public_shard_refresh ::
  "refresh_listeners_state \<Rightarrow> refresh_listeners_state"
  where
  "public_shard_refresh st =
     (if \<not> rls_allowed st then st
      else
        fire_covered_listeners
          (st\<lparr>rls_searcher :=
                engine_refresh_external_tracked (rls_searcher st)\<rparr>))"

definition refresh_with_source ::
  "refresh_source \<Rightarrow> refresh_listeners_state \<Rightarrow> refresh_listeners_state"
  where
  "refresh_with_source source st =
     (if \<not> rls_allowed st then st
      else public_shard_refresh st)"

definition force_refresh_for_wait_until ::
  "nat \<Rightarrow> refresh_listeners_state \<Rightarrow> refresh_listeners_state"
  where
  "force_refresh_for_wait_until max_listeners st =
     (if \<not> rls_allowed st then st
      else if length (rls_listeners st) < max_listeners then st
      else refresh_with_source Refresh_src_too_many_listeners st)"

lemma public_refresh_inert_before_allowed:
  assumes "\<not> rls_allowed st"
  shows "public_shard_refresh st = st"
  using assms by (simp add: public_shard_refresh_def)

lemma public_refresh_advances_external_when_allowed:
  assumes "rls_allowed st"
  shows "es_external_generation
           (esh_searcher (rls_searcher (public_shard_refresh st))) =
         Suc (lucene_reader_generation
                (es_store (esh_searcher (rls_searcher st))))"
  using assms
  by (simp add: public_shard_refresh_def fire_covered_listeners_def
                engine_refresh_external_tracked_def engine_refresh_external_def
                lucene_refresh_def Let_def)

lemma public_refresh_preserves_synced_through:
  "rls_synced_through (public_shard_refresh st) = rls_synced_through st"
  by (simp add: public_shard_refresh_def fire_covered_listeners_def)

lemma public_shard_refresh_preserves_allowed:
  "rls_allowed (public_shard_refresh st) = rls_allowed st"
  by (simp add: public_shard_refresh_def fire_covered_listeners_def)

lemma refresh_with_source_eq_public_when_allowed:
  assumes "rls_allowed st"
  shows "refresh_with_source source st = public_shard_refresh st"
  using assms by (simp add: refresh_with_source_def)

lemma force_refresh_noop_when_under_cap:
  assumes "rls_allowed st"
    and "length (rls_listeners st) < max_listeners"
  shows "force_refresh_for_wait_until max_listeners st = st"
  using assms by (simp add: force_refresh_for_wait_until_def)

lemma force_refresh_runs_when_at_cap:
  assumes "rls_allowed st"
    and "\<not> length (rls_listeners st) < max_listeners"
  shows "force_refresh_for_wait_until max_listeners st =
           refresh_with_source Refresh_src_too_many_listeners st"
  using assms by (simp add: force_refresh_for_wait_until_def)

lemma force_refresh_advances_external_at_cap:
  assumes "rls_allowed st"
    and "\<not> length (rls_listeners st) < max_listeners"
  shows "es_external_generation
           (esh_searcher (rls_searcher
              (force_refresh_for_wait_until max_listeners st))) =
         Suc (lucene_reader_generation
                (es_store (esh_searcher (rls_searcher st))))"
  using assms
  by (simp add: force_refresh_for_wait_until_def refresh_with_source_def
                public_refresh_advances_external_when_allowed)

end
