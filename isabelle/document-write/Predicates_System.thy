theory Predicates_System
  imports System
begin

section \<open>Predicates refined over System (M40)\<close>

text \<open>
  M1 froze opaque predicate \<^emph>\<open>shapes\<close> in \<^verbatim>\<open>Predicates\<close>. M40 replaces those
  roles with definitions over \<^verbatim>\<open>system_state\<close> / \<^verbatim>\<open>system_reachable\<close>. Headline
  strengthenings across disruption remain M41–M43.
\<close>

definition system_acked :: "system_state \<Rightarrow> write_receipt \<Rightarrow> bool" where
  "system_acked st w \<longleftrightarrow> w \<in> sys_acked_writes st"

definition system_refreshed_for :: "system_state \<Rightarrow> document_id \<Rightarrow> bool" where
  "system_refreshed_for st document_id \<longleftrightarrow>
     rls_allowed (sys_listeners st)
     \<and> engine_visible_in_scope (rls_searcher (sys_listeners st)) Searcher_external document_id
         \<noteq> None"

definition system_serving_realtime :: "system_state \<Rightarrow> allocation_id \<Rightarrow> bool" where
  "system_serving_realtime st aid \<longleftrightarrow> shard_copy_may_serve (sys_routing st) aid"

definition system_serving_search :: "system_state \<Rightarrow> allocation_id \<Rightarrow> bool" where
  "system_serving_search st aid \<longleftrightarrow>
     shard_copy_may_serve (sys_routing st) aid
     \<and> rls_allowed (sys_listeners st)"

definition system_realtime_visible :: "system_state \<Rightarrow> document_id \<Rightarrow> bool" where
  "system_realtime_visible st document_id \<longleftrightarrow>
     system_realtime_get st document_id \<noteq> Realtime_not_found"

definition system_search_visible ::
  "system_state \<Rightarrow> document_id \<Rightarrow> document_content \<Rightarrow> bool"
  where
  "system_search_visible st document_id content \<longleftrightarrow>
     rls_allowed (sys_listeners st)
     \<and> engine_visible_in_scope (rls_searcher (sys_listeners st)) Searcher_external document_id =
         Some content"

definition system_live_seq_no :: "system_state \<Rightarrow> document_id \<Rightarrow> seq_no option" where
  "system_live_seq_no st document_id =
     current_seq_no (primary_current_version (sys_primary st) document_id)"

definition system_live_primary_term ::
  "system_state \<Rightarrow> document_id \<Rightarrow> primary_term option"
  where
  "system_live_primary_term st document_id =
     current_primary_term (primary_current_version (sys_primary st) document_id)"

definition system_occ_match ::
  "system_state \<Rightarrow> document_id \<Rightarrow> seq_no \<Rightarrow> primary_term \<Rightarrow> bool"
  where
  "system_occ_match st document_id if_seq_no if_primary_term \<longleftrightarrow>
     system_live_seq_no st document_id = Some if_seq_no
     \<and> system_live_primary_term st document_id = Some if_primary_term"

definition reachable_acked :: "system_state \<Rightarrow> write_receipt \<Rightarrow> bool" where
  "reachable_acked st w \<longleftrightarrow> system_reachable st \<and> system_acked st w"

definition reachable_refreshed_for :: "system_state \<Rightarrow> document_id \<Rightarrow> bool" where
  "reachable_refreshed_for st document_id \<longleftrightarrow>
     system_reachable st \<and> system_refreshed_for st document_id"

definition reachable_serving_realtime :: "system_state \<Rightarrow> allocation_id \<Rightarrow> bool" where
  "reachable_serving_realtime st aid \<longleftrightarrow>
     system_reachable st \<and> system_serving_realtime st aid"

definition reachable_serving_search :: "system_state \<Rightarrow> allocation_id \<Rightarrow> bool" where
  "reachable_serving_search st aid \<longleftrightarrow>
     system_reachable st \<and> system_serving_search st aid"


lemma system_occ_match_iff_live:
  "system_occ_match st document_id if_seq_no if_primary_term \<longleftrightarrow>
     current_seq_no (primary_current_version (sys_primary st) document_id) = Some if_seq_no
     \<and> current_primary_term (primary_current_version (sys_primary st) document_id) =
         Some if_primary_term"
  by (simp add: system_occ_match_def system_live_seq_no_def system_live_primary_term_def)

lemma system_search_visible_implies_refreshed_for:
  assumes "system_search_visible st document_id content"
  shows "system_refreshed_for st document_id"
  using assms
  by (simp add: system_search_visible_def system_refreshed_for_def)

lemma system_serving_search_implies_realtime:
  assumes "system_serving_search st aid"
  shows "system_serving_realtime st aid"
  using assms by (simp add: system_serving_search_def system_serving_realtime_def)

lemma reachable_acked_implies_guarantee_ack:
  assumes "reachable_acked st w"
  shows "\<exists>rop. sys_replications st w = Some rop \<and> replication_may_ack rop"
    and "system_guarantee_holds st"
  using assms system_reachable_replication_ok[of st]
  by (auto simp: reachable_acked_def system_acked_def system_reachable_guarantee
                 system_replication_ok_def)

lemma failed_copy_not_serving_realtime:
  assumes "aid \<in> srv_failed (sys_routing st)"
  shows "\<not> system_serving_realtime st aid"
  using assms
  by (simp add: system_serving_realtime_def shard_copy_may_serve_def)

lemma failed_copy_not_serving_search:
  assumes "aid \<in> srv_failed (sys_routing st)"
  shows "\<not> system_serving_search st aid"
  using assms failed_copy_not_serving_realtime
  by (simp add: system_serving_search_def system_serving_realtime_def)

end
