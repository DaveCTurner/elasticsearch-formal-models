theory Refresh_Listeners
  imports Translog Engine_Searcher
begin

section \<open>Refresh listeners and post-write refresh\<close>

text \<open>
  Abstract \<^verbatim>\<open>RefreshListeners\<close> / \<^verbatim>\<open>PostWriteRefresh\<close> (pin write refresh
  policy): \<open>WAIT_UNTIL\<close> fires when a translog location is covered by a refresh;
  \<open>IMMEDIATE\<close> advances EXTERNAL; \<open>NONE\<close> makes no visibility claim. Listeners are
  inert until post-recovery / reads allowed (rely).
\<close>

datatype refresh_policy =
    Refresh_none
  | Refresh_immediate
  | Refresh_wait_until

record refresh_listener =
  rl_location :: translog_location
  rl_fired :: bool

record refresh_listeners_state =
  rls_allowed :: bool
  rls_listeners :: "refresh_listener list"
  rls_searcher :: engine_searcher_with_history
  rls_synced_through :: "translog_location option"

definition refresh_listeners_initial :: refresh_listeners_state where
  "refresh_listeners_initial =
     \<lparr>
       rls_allowed        = False,
       rls_listeners      = [],
       rls_searcher       = engine_searcher_with_history_initial,
       rls_synced_through = None
     \<rparr>"

definition enable_refresh_listeners ::
  "refresh_listeners_state \<Rightarrow> refresh_listeners_state"
  where
  "enable_refresh_listeners st = st\<lparr>rls_allowed := True\<rparr>"

definition add_refresh_listener ::
  "translog_location \<Rightarrow> refresh_listeners_state \<Rightarrow> refresh_listeners_state"
  where
  "add_refresh_listener loc st =
     (if \<not> rls_allowed st then st
      else st\<lparr>rls_listeners :=
                rls_listeners st @ [\<lparr>rl_location = loc, rl_fired = False\<rparr>]\<rparr>)"

definition location_covered ::
  "translog_location option \<Rightarrow> translog_location \<Rightarrow> bool"
  where
  "location_covered synced_through loc \<longleftrightarrow>
     (case synced_through of
        None \<Rightarrow> False
      | Some synced \<Rightarrow> loc \<le>\<^sub>t\<^sub>l synced)"

definition fire_covered_listeners ::
  "refresh_listeners_state \<Rightarrow> refresh_listeners_state"
  where
  "fire_covered_listeners st =
     st\<lparr>rls_listeners :=
          map (\<lambda>listener.
                 if location_covered (rls_synced_through st) (rl_location listener)
                 then listener\<lparr>rl_fired := True\<rparr>
                 else listener)
              (rls_listeners st)\<rparr>"

definition post_write_refresh ::
  "refresh_policy \<Rightarrow> translog_location \<Rightarrow> refresh_listeners_state \<Rightarrow>
     refresh_listeners_state"
  where
  "post_write_refresh policy loc st =
     (if \<not> rls_allowed st then st
      else (case policy of
              Refresh_none \<Rightarrow> st
            | Refresh_immediate \<Rightarrow>
                fire_covered_listeners
                  (st\<lparr>
                    rls_searcher       := engine_refresh_external_tracked (rls_searcher st),
                    rls_synced_through := (case rls_synced_through st of
                                             None \<Rightarrow> Some loc
                                           | Some prev \<Rightarrow>
                                               if prev \<le>\<^sub>t\<^sub>l loc then Some loc else Some prev)
                  \<rparr>)
            | Refresh_wait_until \<Rightarrow>
                fire_covered_listeners
                  (add_refresh_listener loc
                     (st\<lparr>rls_synced_through := rls_synced_through st\<rparr>))))"

definition advance_synced_through ::
  "translog_location \<Rightarrow> refresh_listeners_state \<Rightarrow> refresh_listeners_state"
  where
  "advance_synced_through loc st =
     fire_covered_listeners
       (st\<lparr>rls_synced_through :=
             (case rls_synced_through st of
                None \<Rightarrow> Some loc
              | Some prev \<Rightarrow>
                  if prev \<le>\<^sub>t\<^sub>l loc then Some loc else Some prev)\<rparr>)"

lemma listeners_inert_before_allowed:
  assumes "\<not> rls_allowed st"
  shows "add_refresh_listener loc st = st"
    and "post_write_refresh policy loc st = st"
  using assms by (simp_all add: add_refresh_listener_def post_write_refresh_def)

lemma none_makes_no_claim:
  assumes "rls_allowed st"
  shows "post_write_refresh Refresh_none loc st = st"
  using assms by (simp add: post_write_refresh_def)

lemma immediate_advances_external:
  assumes "rls_allowed st"
  shows "es_external_generation
           (esh_searcher (rls_searcher (post_write_refresh Refresh_immediate loc st))) =
         Suc (lucene_reader_generation
                (es_store (esh_searcher (rls_searcher st))))"
  using assms
  by (simp add: post_write_refresh_def fire_covered_listeners_def
                engine_refresh_external_tracked_def engine_refresh_external_def
                lucene_refresh_def Let_def)

lemma wait_until_registers_listener:
  assumes "rls_allowed st"
  shows "\<exists>listener \<in> set (rls_listeners (post_write_refresh Refresh_wait_until loc st)).
           rl_location listener = loc"
  using assms
  by (simp add: post_write_refresh_def add_refresh_listener_def fire_covered_listeners_def)

lemma wait_until_fires_when_covered:
  assumes "rls_allowed st"
    and "location_covered (Some synced) loc"
    and "rls_synced_through st = None"
  shows "\<exists>listener \<in> set (rls_listeners
            (advance_synced_through synced
               (post_write_refresh Refresh_wait_until loc st))).
           rl_location listener = loc \<and> rl_fired listener"
  using assms
  by (simp add: post_write_refresh_def add_refresh_listener_def
                advance_synced_through_def fire_covered_listeners_def
                location_covered_def)

end
