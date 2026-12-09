theory Refresh_API
  imports Refresh_Listeners
begin

section \<open>Public shard refresh API (M56)\<close>

text \<open>
  Abstract \<^verbatim>\<open>TransportShardRefreshAction\<close> / public \<^verbatim>\<open>IndexShard.refresh\<close>:
  an explicit EXTERNAL refresh independent of write-path
  \<^verbatim>\<open>PostWriteRefresh\<close> policies. When listeners are allowed, the public
  refresh advances EXTERNAL (and fires covered WAIT_UNTIL listeners via the
  searcher façade already embedded in \<^verbatim>\<open>refresh_listeners_state\<close>).
\<close>

definition public_shard_refresh ::
  "refresh_listeners_state \<Rightarrow> refresh_listeners_state"
  where
  "public_shard_refresh st =
     (if \<not> rls_allowed st then st
      else
        fire_covered_listeners
          (st\<lparr>rls_searcher :=
                engine_refresh_external_tracked (rls_searcher st)\<rparr>))"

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

end
