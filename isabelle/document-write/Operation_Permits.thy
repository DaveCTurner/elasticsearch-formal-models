theory Operation_Permits
  imports Identifiers Primary_Terms
begin

section \<open>IndexShardOperationPermits (M67)\<close>

text \<open>
  Abstract \<^verbatim>\<open>IndexShardOperationPermits\<close>: each write acquires a permit;
  \<^verbatim>\<open>blockOperations\<close> / \<^verbatim>\<open>asyncBlockOperations\<close> delay new acquires, wait for
  in-flight permits to drain, then run the blocked action (term bump /
  relocation). When the block releases, delayed acquires complete.
\<close>

record operation_permits =
  op_active :: nat
  op_queued_blocks :: nat
  op_delayed :: nat
  op_closed :: bool
  op_block_held :: bool

definition operation_permits_initial :: operation_permits where
  "operation_permits_initial =
     \<lparr>
       op_active        = 0,
       op_queued_blocks = 0,
       op_delayed       = 0,
       op_closed        = False,
       op_block_held    = False
     \<rparr>"

definition operations_blocked :: "operation_permits \<Rightarrow> bool" where
  "operations_blocked st \<longleftrightarrow> op_block_held st"

definition try_acquire_permit ::
  "operation_permits \<Rightarrow> (operation_permits \<times> bool) option"
  where
  "try_acquire_permit st =
     (if op_closed st then None
      else if op_queued_blocks st > 0 then
        Some (st\<lparr>op_delayed := op_delayed st + 1\<rparr>, False)
      else Some (st\<lparr>op_active := op_active st + 1\<rparr>, True))"

definition release_permit :: "operation_permits \<Rightarrow> operation_permits option" where
  "release_permit st =
     (if op_active st = 0 then None
      else Some (st\<lparr>op_active := op_active st - 1\<rparr>))"

definition begin_block_operations ::
  "operation_permits \<Rightarrow> operation_permits option"
  where
  "begin_block_operations st =
     (if op_closed st then None
      else Some (st\<lparr>op_queued_blocks := op_queued_blocks st + 1\<rparr>))"

definition acquire_block_when_drained ::
  "operation_permits \<Rightarrow> operation_permits option"
  where
  "acquire_block_when_drained st =
     (if op_queued_blocks st = 0 \<or> op_active st \<noteq> 0 \<or> op_block_held st
      then None
      else Some (st\<lparr>op_block_held := True\<rparr>))"

definition release_block_operations ::
  "operation_permits \<Rightarrow> operation_permits option"
  where
  "release_block_operations st =
     (if \<not> op_block_held st \<or> op_queued_blocks st = 0 then None
      else
        (let blocks' = op_queued_blocks st - 1;
             delayed = op_delayed st;
             st1 = st\<lparr>
                     op_block_held := False,
                     op_queued_blocks := blocks',
                     op_delayed := (if blocks' = 0 then 0 else delayed),
                     op_active :=
                       (if blocks' = 0 then op_active st + delayed
                        else op_active st)
                   \<rparr>
         in Some st1))"

text \<open>
  M95: a queued block that never acquired the permits, because acquiring them
  failed or timed out, releases the delayed operations all the same
  (\<^verbatim>\<open>IndexShardOperationPermits.waitUntilBlocked\<close>,
  \<^verbatim>\<open>IndexShardOperationPermits.java:93-127\<close>).
\<close>

definition abandon_block_operations ::
  "operation_permits \<Rightarrow> operation_permits option"
  where
  "abandon_block_operations st =
     (if op_block_held st \<or> op_queued_blocks st = 0 then None
      else
        (let blocks' = op_queued_blocks st - 1
         in Some (st\<lparr>
                    op_queued_blocks := blocks',
                    op_delayed := (if blocks' = 0 then 0 else op_delayed st),
                    op_active :=
                      (if blocks' = 0 then op_active st + op_delayed st
                       else op_active st)
                  \<rparr>)))"

text \<open>
  Java \<^verbatim>\<open>blockOperations\<close> waits until in-flight permits drain
  (\<^verbatim>\<open>IndexShardOperationPermits.acquireAll\<close>). Do \<^emph>\<open>not\<close> invent
  \<open>op_active := 0\<close> (FIDELITY_GAPS B15). Callers step
  \<^const>\<open>begin_block_operations\<close> then \<^const>\<open>acquire_block_when_drained\<close>
  when \<open>op_active = 0\<close>, then apply the term and release.
\<close>

definition bump_terms_under_block ::
  "primary_term \<Rightarrow> primary_terms_state \<Rightarrow> operation_permits \<Rightarrow>
     (primary_terms_state \<times> operation_permits) option"
  where
  "bump_terms_under_block new_term terms permits =
     (case begin_primary_term_bump new_term terms of
        None \<Rightarrow> None
      | Some terms1 \<Rightarrow>
          (case begin_block_operations permits of
             None \<Rightarrow> None
           | Some permits1 \<Rightarrow>
               (case acquire_block_when_drained permits1 of
                  None \<Rightarrow> None
                | Some permits2 \<Rightarrow>
                    (case apply_operation_primary_term terms1 of
                       None \<Rightarrow> None
                     | Some terms2 \<Rightarrow>
                         (case release_block_operations permits2 of
                            None \<Rightarrow> None
                          | Some permits3 \<Rightarrow> Some (terms2, permits3))))))"

lemma acquire_immediate_when_unblocked:
  assumes "\<not> op_closed st"
    and "op_queued_blocks st = 0"
  shows "try_acquire_permit st =
           Some (st\<lparr>op_active := op_active st + 1\<rparr>, True)"
  using assms by (simp add: try_acquire_permit_def)

text \<open>
  M96: an action that runs under a primary permit and releases it when done
  (\<^verbatim>\<open>RecoverySourceHandler.runUnderPrimaryPermit\<close>) can run exactly when a
  permit would be granted at once. A queued or held block delays it.
\<close>

definition permit_available :: "operation_permits \<Rightarrow> bool" where
  "permit_available st \<longleftrightarrow> \<not> op_closed st \<and> op_queued_blocks st = 0"

lemma permit_available_iff_acquire:
  "permit_available st \<longleftrightarrow> (\<exists>st'. try_acquire_permit st = Some (st', True))"
  by (auto simp: permit_available_def try_acquire_permit_def)

lemma acquire_delayed_when_block_queued:
  assumes "\<not> op_closed st"
    and "op_queued_blocks st > 0"
  shows "try_acquire_permit st =
           Some (st\<lparr>op_delayed := op_delayed st + 1\<rparr>, False)"
  using assms by (simp add: try_acquire_permit_def)

lemma block_waits_for_drain:
  assumes "op_queued_blocks st > 0"
    and "op_active st > 0"
  shows "acquire_block_when_drained st = None"
  using assms by (simp add: acquire_block_when_drained_def)

lemma block_acquired_when_drained:
  assumes "op_queued_blocks st > 0"
    and "op_active st = 0"
    and "\<not> op_block_held st"
  shows "acquire_block_when_drained st = Some (st\<lparr>op_block_held := True\<rparr>)"
  using assms by (simp add: acquire_block_when_drained_def)

lemma release_block_flushes_delayed_when_last:
  assumes "op_block_held st"
    and "op_queued_blocks st = 1"
  shows "\<exists>st'.
           release_block_operations st = Some st'
           \<and> op_delayed st' = 0
           \<and> op_active st' = op_active st + op_delayed st
           \<and> \<not> op_block_held st'
           \<and> op_queued_blocks st' = 0"
  using assms by (simp add: release_block_operations_def Let_def)

lemma closed_refuses_acquire:
  assumes "op_closed st"
  shows "try_acquire_permit st = None"
  using assms by (simp add: try_acquire_permit_def)

lemma bump_under_block_aligns_terms_when_idle_drained:
  assumes "pts_phase terms = Term_idle"
    and "pts_operation terms = pts_pending terms"
    and "new_term > pts_pending terms"
    and "\<not> op_closed permits"
    and "op_queued_blocks permits = 0"
    and "op_active permits = 0"
    and "\<not> op_block_held permits"
    and "op_delayed permits = 0"
  shows "\<exists>terms' permits'.
           bump_terms_under_block new_term terms permits = Some (terms', permits')
           \<and> pts_operation terms' = new_term
           \<and> pts_pending terms' = new_term
           \<and> pts_phase terms' = Term_idle
           \<and> \<not> op_block_held permits'
           \<and> op_queued_blocks permits' = 0"
  using assms
  by (simp add: bump_terms_under_block_def begin_primary_term_bump_def
                begin_block_operations_def acquire_block_when_drained_def
                apply_operation_primary_term_def release_block_operations_def
                Let_def)

end
