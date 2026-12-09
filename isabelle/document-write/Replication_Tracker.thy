theory Replication_Tracker
  imports Identifiers
begin

section \<open>Replication tracker\<close>

text \<open>
  Abstract \<^verbatim>\<open>ReplicationTracker\<close> (pin \<^verbatim>\<open>index/seqno/ReplicationTracker.java\<close>):
  global checkpoint is at most the minimum in-sync local checkpoint;
  \<open>pendingInSync\<close> blocks GCP advances.
  M63: mode bits \<open>primaryMode\<close> / \<open>handoffInProgress\<close> / \<open>relocated\<close> gate
  in-sync growth and local-checkpoint updates (handoff forbids those while
  still allowing cluster-state updates in later milestones).
\<close>

type_synonym allocation_local_checkpoint = "allocation_id \<rightharpoonup> seq_no"

record replication_tracker =
  rt_in_sync :: "allocation_id set"
  rt_local_checkpoints :: allocation_local_checkpoint
  rt_global_checkpoint :: seq_no
  rt_pending_in_sync :: "allocation_id set"
  rt_primary_mode :: bool
  rt_handoff_in_progress :: bool
  rt_relocated :: bool
  rt_applied_cluster_state_version :: nat

definition replication_tracker_initial :: "seq_no \<Rightarrow> replication_tracker" where
  "replication_tracker_initial initial_gcp =
     \<lparr>
       rt_in_sync                       = {},
       rt_local_checkpoints             = Map.empty,
       rt_global_checkpoint             = initial_gcp,
       rt_pending_in_sync               = {},
       rt_primary_mode                  = False,
       rt_handoff_in_progress           = False,
       rt_relocated                     = False,
       rt_applied_cluster_state_version = 0
     \<rparr>"

definition in_sync_checkpoints :: "replication_tracker \<Rightarrow> seq_no set" where
  "in_sync_checkpoints tracker =
     {cp. \<exists>allocation_id.
            allocation_id \<in> rt_in_sync tracker
            \<and> rt_local_checkpoints tracker allocation_id = Some cp}"

definition min_in_sync_local_checkpoint :: "replication_tracker \<Rightarrow> seq_no option" where
  "min_in_sync_local_checkpoint tracker =
     (if in_sync_checkpoints tracker = {} then None
      else Some (Min (in_sync_checkpoints tracker)))"

definition replication_tracker_mode_invariant :: "replication_tracker \<Rightarrow> bool" where
  "replication_tracker_mode_invariant tracker \<longleftrightarrow>
     (rt_relocated tracker \<longrightarrow> \<not> rt_primary_mode tracker)
     \<and> (rt_handoff_in_progress tracker \<longrightarrow> rt_primary_mode tracker)
     \<and> (rt_handoff_in_progress tracker \<longrightarrow> rt_pending_in_sync tracker = {})
     \<and> (rt_pending_in_sync tracker \<noteq> {} \<longrightarrow>
          rt_primary_mode tracker \<and> \<not> rt_handoff_in_progress tracker)"

definition replication_tracker_well_formed :: "replication_tracker \<Rightarrow> bool" where
  "replication_tracker_well_formed tracker \<longleftrightarrow>
     replication_tracker_mode_invariant tracker
     \<and> rt_pending_in_sync tracker \<inter> rt_in_sync tracker = {}
     \<and> (\<forall>allocation_id \<in> rt_in_sync tracker.
          \<exists>cp. rt_local_checkpoints tracker allocation_id = Some cp)
     \<and> (case min_in_sync_local_checkpoint tracker of
          None \<Rightarrow> True
        | Some min_cp \<Rightarrow> rt_global_checkpoint tracker \<le> min_cp)"

definition may_mutate_primary_checkpoints :: "replication_tracker \<Rightarrow> bool" where
  "may_mutate_primary_checkpoints tracker \<longleftrightarrow>
     rt_primary_mode tracker
     \<and> \<not> rt_handoff_in_progress tracker
     \<and> \<not> rt_relocated tracker"

definition update_local_checkpoint ::
  "allocation_id \<Rightarrow> seq_no \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker"
  where
  "update_local_checkpoint allocation_id checkpoint tracker =
     tracker\<lparr>rt_local_checkpoints :=
               (rt_local_checkpoints tracker)(allocation_id \<mapsto> checkpoint)\<rparr>"

definition mark_pending_in_sync ::
  "allocation_id \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker"
  where
  "mark_pending_in_sync allocation_id tracker =
     tracker\<lparr>rt_pending_in_sync := insert allocation_id (rt_pending_in_sync tracker)\<rparr>"

definition clear_pending_in_sync ::
  "allocation_id \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker"
  where
  "clear_pending_in_sync allocation_id tracker =
     tracker\<lparr>rt_pending_in_sync := rt_pending_in_sync tracker - {allocation_id}\<rparr>"

definition add_in_sync ::
  "allocation_id \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker"
  where
  "add_in_sync allocation_id tracker =
     clear_pending_in_sync allocation_id
       (tracker\<lparr>rt_in_sync := insert allocation_id (rt_in_sync tracker)\<rparr>)"

definition compute_global_checkpoint :: "replication_tracker \<Rightarrow> seq_no" where
  "compute_global_checkpoint tracker =
     (if rt_pending_in_sync tracker \<noteq> {} then rt_global_checkpoint tracker
      else (case min_in_sync_local_checkpoint tracker of
              None \<Rightarrow> rt_global_checkpoint tracker
            | Some min_cp \<Rightarrow> max (rt_global_checkpoint tracker) min_cp))"

  text \<open>
    Note: when pending is empty and a min exists, Java advances GCP up to that
    min (never backwards). Here \<open>max\<close> with the prior GCP encodes monotonicity.
  \<close>

definition advance_global_checkpoint :: "replication_tracker \<Rightarrow> replication_tracker" where
  "advance_global_checkpoint tracker =
     tracker\<lparr>rt_global_checkpoint := compute_global_checkpoint tracker\<rparr>"

definition activate_primary_mode ::
  "allocation_id \<Rightarrow> seq_no \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker option"
  where
  "activate_primary_mode primary_aid local_checkpoint tracker =
     (if rt_primary_mode tracker then None
      else Some (advance_global_checkpoint
                   (update_local_checkpoint primary_aid local_checkpoint
                      (add_in_sync primary_aid
                         (tracker\<lparr>rt_primary_mode := True\<rparr>)))))"

definition start_relocation_handoff ::
  "replication_tracker \<Rightarrow> replication_tracker option"
  where
  "start_relocation_handoff tracker =
     (if \<not> rt_primary_mode tracker
         \<or> rt_handoff_in_progress tracker
         \<or> rt_pending_in_sync tracker \<noteq> {}
      then None
      else Some (tracker\<lparr>rt_handoff_in_progress := True\<rparr>))"

definition abort_relocation_handoff ::
  "replication_tracker \<Rightarrow> replication_tracker option"
  where
  "abort_relocation_handoff tracker =
     (if \<not> rt_primary_mode tracker \<or> \<not> rt_handoff_in_progress tracker then None
      else Some (tracker\<lparr>rt_handoff_in_progress := False\<rparr>))"

definition complete_relocation_handoff ::
  "replication_tracker \<Rightarrow> replication_tracker option"
  where
  "complete_relocation_handoff tracker =
     (if \<not> rt_primary_mode tracker
         \<or> \<not> rt_handoff_in_progress tracker
         \<or> rt_relocated tracker
      then None
      else Some (tracker\<lparr>
                   rt_primary_mode        := False,
                   rt_handoff_in_progress := False,
                   rt_relocated           := True,
                   rt_local_checkpoints   := Map.empty
                 \<rparr>))"

definition try_update_local_checkpoint ::
  "allocation_id \<Rightarrow> seq_no \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker option"
  where
  "try_update_local_checkpoint allocation_id checkpoint tracker =
     (if may_mutate_primary_checkpoints tracker
      then Some (update_local_checkpoint allocation_id checkpoint tracker)
      else None)"

definition try_add_in_sync ::
  "allocation_id \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker option"
  where
  "try_add_in_sync allocation_id tracker =
     (if may_mutate_primary_checkpoints tracker
      then Some (add_in_sync allocation_id tracker)
      else None)"

definition try_mark_pending_in_sync ::
  "allocation_id \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker option"
  where
  "try_mark_pending_in_sync allocation_id tracker =
     (if may_mutate_primary_checkpoints tracker
      then Some (mark_pending_in_sync allocation_id tracker)
      else None)"

lemma pending_in_sync_blocks_gcp_advance:
  assumes "rt_pending_in_sync tracker \<noteq> {}"
  shows "compute_global_checkpoint tracker = rt_global_checkpoint tracker"
    and "rt_global_checkpoint (advance_global_checkpoint tracker) =
           rt_global_checkpoint tracker"
  using assms by (simp_all add: compute_global_checkpoint_def advance_global_checkpoint_def)

lemma gcp_le_min_in_sync_when_advanced:
  assumes "rt_pending_in_sync tracker = {}"
    and "min_in_sync_local_checkpoint tracker = Some min_cp"
    and "rt_global_checkpoint tracker \<le> min_cp"
  shows "rt_global_checkpoint (advance_global_checkpoint tracker) \<le> min_cp"
  using assms by (simp add: advance_global_checkpoint_def compute_global_checkpoint_def)

lemma advance_gcp_monotone:
  "rt_global_checkpoint tracker \<le> rt_global_checkpoint (advance_global_checkpoint tracker)"
  by (cases "rt_pending_in_sync tracker = {}";
      cases "min_in_sync_local_checkpoint tracker")
     (auto simp: advance_global_checkpoint_def compute_global_checkpoint_def)

lemma well_formed_implies_gcp_le_min:
  assumes "replication_tracker_well_formed tracker"
    and "min_in_sync_local_checkpoint tracker = Some min_cp"
  shows "rt_global_checkpoint tracker \<le> min_cp"
  using assms by (simp add: replication_tracker_well_formed_def)

lemma initial_mode_invariant:
  "replication_tracker_mode_invariant (replication_tracker_initial gcp)"
  by (simp add: replication_tracker_mode_invariant_def replication_tracker_initial_def)

lemma handoff_blocks_checkpoint_mutation:
  assumes "rt_handoff_in_progress tracker"
  shows "\<not> may_mutate_primary_checkpoints tracker"
    and "try_add_in_sync aid tracker = None"
    and "try_update_local_checkpoint aid cp tracker = None"
    and "try_mark_pending_in_sync aid tracker = None"
  using assms
  by (simp_all add: may_mutate_primary_checkpoints_def try_add_in_sync_def
                    try_update_local_checkpoint_def try_mark_pending_in_sync_def)

lemma relocated_blocks_checkpoint_mutation:
  assumes "rt_relocated tracker"
  shows "\<not> may_mutate_primary_checkpoints tracker"
  using assms by (simp add: may_mutate_primary_checkpoints_def)

lemma start_handoff_sets_flag:
  assumes "start_relocation_handoff tracker = Some tracker'"
  shows "rt_handoff_in_progress tracker'"
    and "rt_primary_mode tracker'"
    and "rt_pending_in_sync tracker' = {}"
  using assms
  by (auto simp: start_relocation_handoff_def split: if_splits)

lemma complete_handoff_leaves_replica_relocated:
  assumes "complete_relocation_handoff tracker = Some tracker'"
  shows "\<not> rt_primary_mode tracker'"
    and "\<not> rt_handoff_in_progress tracker'"
    and "rt_relocated tracker'"
  using assms
  by (auto simp: complete_relocation_handoff_def split: if_splits)

lemma abort_handoff_clears_flag:
  assumes "abort_relocation_handoff tracker = Some tracker'"
  shows "\<not> rt_handoff_in_progress tracker'"
    and "rt_primary_mode tracker'"
  using assms
  by (auto simp: abort_relocation_handoff_def split: if_splits)

lemma activate_primary_sets_mode:
  assumes "activate_primary_mode primary_aid cp tracker = Some tracker'"
  shows "rt_primary_mode tracker'"
  using assms
  by (auto simp: activate_primary_mode_def add_in_sync_def clear_pending_in_sync_def
                 update_local_checkpoint_def advance_global_checkpoint_def
          split: if_splits)

lemma activate_primary_preserves_cleared_handoff:
  assumes "activate_primary_mode primary_aid cp tracker = Some tracker'"
    and "\<not> rt_handoff_in_progress tracker"
  shows "\<not> rt_handoff_in_progress tracker'"
  using assms
  by (auto simp: activate_primary_mode_def add_in_sync_def clear_pending_in_sync_def
                 update_local_checkpoint_def advance_global_checkpoint_def
          split: if_splits)

lemma try_add_in_sync_when_allowed:
  assumes "may_mutate_primary_checkpoints tracker"
  shows "try_add_in_sync aid tracker = Some (add_in_sync aid tracker)"
  using assms by (simp add: try_add_in_sync_def)

subsection \<open>pendingInSync wait/notify alphabet (M64)\<close>

text \<open>
  Fine-grained model of \<^verbatim>\<open>markAllocationIdAsInSync\<close> /
  \<^verbatim>\<open>updateLocalCheckpoint\<close> / interrupt cleanup:
  if the replica’s local checkpoint is still below GCP, the primary adds the
  allocation to \<open>pendingInSync\<close> and waits; a concurrent local-checkpoint
  update that reaches GCP promotes to in-sync and notifies waiters; interrupt
  removes the pending entry and recomputes GCP.
\<close>

definition begin_mark_allocation_in_sync ::
  "allocation_id \<Rightarrow> seq_no \<Rightarrow> replication_tracker \<Rightarrow>
     (replication_tracker \<times> bool) option"
  where
  "begin_mark_allocation_in_sync allocation_id local_checkpoint tracker =
     (if \<not> may_mutate_primary_checkpoints tracker then None
      else
        (let tracker1 = update_local_checkpoint allocation_id local_checkpoint tracker
         in if local_checkpoint \<ge> rt_global_checkpoint tracker1 then
              Some (advance_global_checkpoint (add_in_sync allocation_id tracker1), False)
            else Some (mark_pending_in_sync allocation_id tracker1, True)))"

definition still_waiting_in_sync ::
  "allocation_id \<Rightarrow> replication_tracker \<Rightarrow> bool"
  where
  "still_waiting_in_sync allocation_id tracker \<longleftrightarrow>
     allocation_id \<in> rt_pending_in_sync tracker"

definition update_local_checkpoint_may_notify ::
  "allocation_id \<Rightarrow> seq_no \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker option"
  where
  "update_local_checkpoint_may_notify allocation_id local_checkpoint tracker =
     (if \<not> may_mutate_primary_checkpoints tracker then None
      else
        (let tracker1 = update_local_checkpoint allocation_id local_checkpoint tracker;
             pending = allocation_id \<in> rt_pending_in_sync tracker1
         in if pending \<and> local_checkpoint \<ge> rt_global_checkpoint tracker1 then
              Some (advance_global_checkpoint
                      (add_in_sync allocation_id
                         (clear_pending_in_sync allocation_id tracker1)))
            else if \<not> pending then
              Some (advance_global_checkpoint tracker1)
            else Some tracker1))"

definition interrupt_pending_in_sync_wait ::
  "allocation_id \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker"
  where
  "interrupt_pending_in_sync_wait allocation_id tracker =
     (if allocation_id \<in> rt_pending_in_sync tracker then
        advance_global_checkpoint (clear_pending_in_sync allocation_id tracker)
      else tracker)"

lemma begin_mark_in_sync_immediate_when_caught_up:
  assumes "may_mutate_primary_checkpoints tracker"
    and "local_checkpoint \<ge> rt_global_checkpoint tracker"
  shows "\<exists>tracker'.
           begin_mark_allocation_in_sync allocation_id local_checkpoint tracker =
             Some (tracker', False)
           \<and> allocation_id \<in> rt_in_sync tracker'
           \<and> allocation_id \<notin> rt_pending_in_sync tracker'"
  using assms
  by (auto simp: begin_mark_allocation_in_sync_def update_local_checkpoint_def
                 add_in_sync_def clear_pending_in_sync_def advance_global_checkpoint_def
                 Let_def)

lemma begin_mark_in_sync_waits_when_behind:
  assumes "may_mutate_primary_checkpoints tracker"
    and "local_checkpoint < rt_global_checkpoint tracker"
  shows "\<exists>tracker'.
           begin_mark_allocation_in_sync allocation_id local_checkpoint tracker =
             Some (tracker', True)
           \<and> still_waiting_in_sync allocation_id tracker'"
  using assms
  by (auto simp: begin_mark_allocation_in_sync_def update_local_checkpoint_def
                 mark_pending_in_sync_def still_waiting_in_sync_def Let_def)

lemma notify_promotes_pending_when_caught_up:
  assumes "may_mutate_primary_checkpoints tracker"
    and "allocation_id \<in> rt_pending_in_sync tracker"
    and "local_checkpoint \<ge> rt_global_checkpoint tracker"
  shows "\<exists>tracker'.
           update_local_checkpoint_may_notify allocation_id local_checkpoint tracker =
             Some tracker'
           \<and> allocation_id \<in> rt_in_sync tracker'
           \<and> allocation_id \<notin> rt_pending_in_sync tracker'"
  using assms
  by (auto simp: update_local_checkpoint_may_notify_def update_local_checkpoint_def
                 add_in_sync_def clear_pending_in_sync_def advance_global_checkpoint_def
                 Let_def)

lemma interrupt_clears_pending_and_recomputes_gcp:
  assumes "allocation_id \<in> rt_pending_in_sync tracker"
  shows "allocation_id \<notin>
           rt_pending_in_sync (interrupt_pending_in_sync_wait allocation_id tracker)"
    and "rt_global_checkpoint
           (interrupt_pending_in_sync_wait allocation_id tracker) =
         compute_global_checkpoint
           (clear_pending_in_sync allocation_id tracker)"
  using assms
  by (simp_all add: interrupt_pending_in_sync_wait_def clear_pending_in_sync_def
                    advance_global_checkpoint_def)

lemma handoff_blocks_begin_mark_in_sync:
  assumes "rt_handoff_in_progress tracker"
  shows "begin_mark_allocation_in_sync allocation_id local_checkpoint tracker = None"
  using assms
  by (simp add: begin_mark_allocation_in_sync_def may_mutate_primary_checkpoints_def)

subsection \<open>updateFromMaster ‖ handoff (M65)\<close>

text \<open>
  \<^verbatim>\<open>updateFromMaster\<close> is allowed during relocation handoff (unlike in-sync /
  LCP mutations). In primary mode the master must not fabricate new in-sync
  IDs; removed allocation IDs are dropped from checkpoints/pending and GCP may
  advance. Cluster-state version is monotone.
\<close>

definition master_in_sync_ids_locally_known ::
  "allocation_id set \<Rightarrow> replication_tracker \<Rightarrow> bool"
  where
  "master_in_sync_ids_locally_known in_sync_ids tracker \<longleftrightarrow>
     (\<forall>allocation_id \<in> in_sync_ids.
        allocation_id \<in> rt_in_sync tracker
        \<and> rt_local_checkpoints tracker allocation_id \<noteq> None)"

definition known_allocation_ids :: "replication_tracker \<Rightarrow> allocation_id set" where
  "known_allocation_ids tracker =
     rt_in_sync tracker \<union> dom (rt_local_checkpoints tracker)
     \<union> rt_pending_in_sync tracker"

definition remove_unknown_allocations ::
  "allocation_id set \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker \<times> bool"
  where
  "remove_unknown_allocations keep tracker =
     (let removed = known_allocation_ids tracker - keep;
          tracker1 =
            tracker\<lparr>
              rt_in_sync := rt_in_sync tracker - removed,
              rt_pending_in_sync := rt_pending_in_sync tracker - removed,
              rt_local_checkpoints :=
                (\<lambda>allocation_id.
                   if allocation_id \<in> removed then None
                   else rt_local_checkpoints tracker allocation_id)
            \<rparr>
      in (tracker1, removed \<noteq> {}))"

definition add_initializing_ids_primary ::
  "allocation_id set \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker"
  where
  "add_initializing_ids_primary initializing_ids tracker =
     tracker\<lparr>rt_local_checkpoints :=
       (\<lambda>allocation_id.
          if allocation_id \<in> initializing_ids
             \<and> rt_local_checkpoints tracker allocation_id = None
          then Some unassigned_seq_no
          else rt_local_checkpoints tracker allocation_id)\<rparr>"

definition update_from_master ::
  "nat \<Rightarrow> allocation_id set \<Rightarrow> allocation_id set \<Rightarrow> replication_tracker \<Rightarrow>
     replication_tracker option"
  where
  "update_from_master version in_sync_ids initializing_ids tracker =
     (if version \<le> rt_applied_cluster_state_version tracker then Some tracker
      else if rt_primary_mode tracker
              \<and> \<not> master_in_sync_ids_locally_known in_sync_ids tracker then None
      else
        (let keep = in_sync_ids \<union> initializing_ids;
             (tracker1, removed) = remove_unknown_allocations keep tracker;
             tracker2 =
               (if rt_primary_mode tracker1 then
                  add_initializing_ids_primary initializing_ids tracker1
                else
                  tracker1\<lparr>
                    rt_in_sync := in_sync_ids,
                    rt_local_checkpoints :=
                      (\<lambda>allocation_id.
                         if allocation_id \<in> in_sync_ids \<union> initializing_ids then
                           Some unassigned_seq_no
                         else None)
                  \<rparr>);
             tracker3 =
               tracker2\<lparr>rt_applied_cluster_state_version := version\<rparr>
         in Some (if rt_primary_mode tracker3 \<and> removed then
                    advance_global_checkpoint tracker3
                  else tracker3)))"

lemma update_from_master_allowed_during_handoff:
  assumes "rt_handoff_in_progress tracker"
    and "rt_primary_mode tracker"
    and "master_in_sync_ids_locally_known in_sync_ids tracker"
    and "version > rt_applied_cluster_state_version tracker"
  shows "\<exists>tracker'.
           update_from_master version in_sync_ids initializing_ids tracker =
             Some tracker'"
  using assms
  by (simp add: update_from_master_def Let_def split: prod.splits)

lemma update_from_master_refuses_fabricated_in_sync:
  assumes "rt_primary_mode tracker"
    and "\<not> master_in_sync_ids_locally_known in_sync_ids tracker"
    and "version > rt_applied_cluster_state_version tracker"
  shows "update_from_master version in_sync_ids initializing_ids tracker = None"
  using assms by (simp add: update_from_master_def)

lemma update_from_master_stale_version_noop:
  assumes "version \<le> rt_applied_cluster_state_version tracker"
  shows "update_from_master version in_sync_ids initializing_ids tracker =
           Some tracker"
  using assms by (simp add: update_from_master_def)

lemma update_from_master_advances_applied_version:
  assumes "version > rt_applied_cluster_state_version tracker"
    and "\<not> rt_primary_mode tracker
         \<or> master_in_sync_ids_locally_known in_sync_ids tracker"
  shows "\<exists>tracker'.
           update_from_master version in_sync_ids initializing_ids tracker =
             Some tracker'
           \<and> rt_applied_cluster_state_version tracker' = version"
  using assms
  by (simp add: update_from_master_def remove_unknown_allocations_def
                add_initializing_ids_primary_def advance_global_checkpoint_def
                Let_def split: prod.splits)

lemma remove_unknown_clears_pending_for_removed:
  assumes "allocation_id \<notin> keep"
    and "allocation_id \<in> rt_pending_in_sync tracker"
  shows "allocation_id \<notin>
           rt_pending_in_sync (fst (remove_unknown_allocations keep tracker))"
  using assms by (simp add: remove_unknown_allocations_def known_allocation_ids_def Let_def)

end
