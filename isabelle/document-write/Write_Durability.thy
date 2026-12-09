theory Write_Durability
  imports Translog
begin

section \<open>Translog durability / AsyncAfterWriteAction (M60)\<close>

text \<open>
  Abstract \<^verbatim>\<open>Translog.Durability\<close> and
  \<^verbatim>\<open>TransportWriteAction.AsyncAfterWriteAction\<close>: when durability is
  \<open>REQUEST\<close> and a translog location exists, the write response waits for
  \<^verbatim>\<open>IndexShard.syncAfterWrite\<close> (ensure translog synced) before success.
  \<open>ASYNC\<close> may respond without syncing that location. Refresh pending ops are
  orthogonal pending counters (modeled as a bool flag here).
\<close>

datatype translog_durability =
    Durability_async
  | Durability_request

definition needs_request_sync ::
  "translog_durability \<Rightarrow> translog_location option \<Rightarrow> bool"
  where
  "needs_request_sync durability location \<longleftrightarrow>
     durability = Durability_request \<and> location \<noteq> None"

record after_write_action =
  awa_location :: "translog_location option"
  awa_durability :: translog_durability
  awa_needs_refresh :: bool
  awa_translog :: translog
  awa_sync_pending :: bool
  awa_refresh_pending :: bool
  awa_sync_failed :: bool
  awa_refresh_failed :: bool
  awa_core_pending :: bool

definition after_write_initial ::
  "translog_durability \<Rightarrow> translog_location option \<Rightarrow> bool \<Rightarrow> translog \<Rightarrow>
     after_write_action"
  where
  "after_write_initial durability location needs_refresh tr =
     \<lparr>
       awa_location        = location,
       awa_durability      = durability,
       awa_needs_refresh   = needs_refresh,
       awa_translog        = tr,
       awa_sync_pending    = needs_request_sync durability location,
       awa_refresh_pending = needs_refresh,
       awa_sync_failed     = False,
       awa_refresh_failed  = False,
       awa_core_pending    = True
     \<rparr>"

definition after_write_pending_count :: "after_write_action \<Rightarrow> nat" where
  "after_write_pending_count awa =
     (if awa_core_pending awa then 1 else 0)
     + (if awa_sync_pending awa then 1 else 0)
     + (if awa_refresh_pending awa then 1 else 0)"

definition after_write_may_respond :: "after_write_action \<Rightarrow> bool" where
  "after_write_may_respond awa \<longleftrightarrow>
     after_write_pending_count awa = 0
     \<and> \<not> awa_sync_failed awa
     \<and> \<not> awa_refresh_failed awa"

definition after_write_finish_core :: "after_write_action \<Rightarrow> after_write_action" where
  "after_write_finish_core awa = awa\<lparr>awa_core_pending := False\<rparr>"

definition sync_after_write :: "after_write_action \<Rightarrow> after_write_action" where
  "sync_after_write awa =
     (case awa_location awa of
        None \<Rightarrow> awa\<lparr>awa_sync_pending := False\<rparr>
      | Some loc \<Rightarrow>
          awa\<lparr>
            awa_translog     := translog_sync_up_to loc (awa_translog awa),
            awa_sync_pending := False
          \<rparr>)"

definition sync_after_write_fail :: "after_write_action \<Rightarrow> after_write_action" where
  "sync_after_write_fail awa =
     awa\<lparr>awa_sync_pending := False, awa_sync_failed := True\<rparr>"

definition after_write_finish_refresh :: "after_write_action \<Rightarrow> after_write_action" where
  "after_write_finish_refresh awa = awa\<lparr>awa_refresh_pending := False\<rparr>"

definition after_write_fail_refresh :: "after_write_action \<Rightarrow> after_write_action" where
  "after_write_fail_refresh awa =
     awa\<lparr>awa_refresh_pending := False, awa_refresh_failed := True\<rparr>"

lemma async_never_needs_request_sync:
  "\<not> needs_request_sync Durability_async location"
  by (simp add: needs_request_sync_def)

lemma request_needs_sync_iff_location:
  "needs_request_sync Durability_request location \<longleftrightarrow> location \<noteq> None"
  by (simp add: needs_request_sync_def)

lemma async_initial_no_sync_pending:
  "\<not> awa_sync_pending
        (after_write_initial Durability_async location needs_refresh tr)"
  by (simp add: after_write_initial_def needs_request_sync_def)

lemma request_initial_sync_pending_with_location:
  assumes "location = Some loc"
  shows "awa_sync_pending
           (after_write_initial Durability_request location needs_refresh tr)"
  using assms by (simp add: after_write_initial_def needs_request_sync_def)

lemma request_initial_no_sync_without_location:
  "\<not> awa_sync_pending
        (after_write_initial Durability_request None needs_refresh tr)"
  by (simp add: after_write_initial_def needs_request_sync_def)

lemma sync_after_write_covers_location:
  assumes "awa_location awa = Some loc"
    and "translog_read (awa_translog awa) loc = Some operation"
  shows "translog_synced_covers (awa_translog (sync_after_write awa)) loc"
    and "\<not> awa_sync_pending (sync_after_write awa)"
  using assms
  by (simp_all add: sync_after_write_def
                    translog_sync_covers_synced_location)

lemma request_path_sync_then_respond_covers:
  assumes "translog_read tr loc = Some operation"
  shows "let awa0 = after_write_initial Durability_request (Some loc) False tr;
             awa1 = after_write_finish_core awa0;
             awa2 = sync_after_write awa1
         in after_write_may_respond awa2
            \<and> translog_synced_covers (awa_translog awa2) loc"
  using assms
  by (simp add: after_write_initial_def needs_request_sync_def
                after_write_finish_core_def sync_after_write_def
                after_write_may_respond_def after_write_pending_count_def
                translog_sync_covers_synced_location)

lemma request_pending_sync_blocks_respond:
  assumes "awa =
             after_write_finish_core
               (after_write_initial Durability_request (Some loc) False tr)"
  shows "awa_sync_pending awa"
    and "\<not> after_write_may_respond awa"
  using assms
  by (simp_all add: after_write_finish_core_def after_write_initial_def
                    needs_request_sync_def after_write_may_respond_def
                    after_write_pending_count_def)

lemma async_may_respond_without_sync:
  shows "let awa = after_write_finish_core
                     (after_write_initial Durability_async (Some loc) False tr)
         in after_write_may_respond awa"
  by (simp add: after_write_may_respond_def after_write_pending_count_def
                after_write_finish_core_def after_write_initial_def
                needs_request_sync_def)

lemma sync_failure_blocks_success:
  assumes "awa_sync_failed awa"
  shows "\<not> after_write_may_respond awa"
  using assms by (simp add: after_write_may_respond_def)

lemma pending_blocks_respond:
  assumes "after_write_pending_count awa > 0"
  shows "\<not> after_write_may_respond awa"
  using assms by (simp add: after_write_may_respond_def)

end
