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
  M96: \<open>rt_tracked\<close> holds the ids whose \<^verbatim>\<open>CheckpointState.tracked\<close> is set:
  the copies the primary replicates to (\<^verbatim>\<open>ReplicationGroup.java:47-73\<close>).
\<close>

type_synonym allocation_local_checkpoint = "allocation_id \<rightharpoonup> seq_no"

record replication_tracker =
  rt_in_sync :: "allocation_id set"
  rt_tracked :: "allocation_id set"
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
       rt_tracked                       = {},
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

definition has_unassigned_in_sync :: "replication_tracker \<Rightarrow> bool" where
  "has_unassigned_in_sync tracker \<longleftrightarrow>
     (\<exists>allocation_id \<in> rt_in_sync tracker.
        rt_local_checkpoints tracker allocation_id = Some unassigned_seq_no)"

definition assigned_in_sync_checkpoints :: "replication_tracker \<Rightarrow> seq_no set" where
  "assigned_in_sync_checkpoints tracker =
     {cp. \<exists>allocation_id.
            allocation_id \<in> rt_in_sync tracker
            \<and> rt_local_checkpoints tracker allocation_id = Some cp
            \<and> cp \<noteq> unassigned_seq_no}"

definition min_assigned_in_sync_checkpoint :: "replication_tracker \<Rightarrow> seq_no option" where
  "min_assigned_in_sync_checkpoint tracker =
     (if assigned_in_sync_checkpoints tracker = {} then None
      else Some (Min (assigned_in_sync_checkpoints tracker)))"

text \<open>
  Java \<^verbatim>\<open>computeGlobalCheckpoint\<close>: pending nonempty or any in-sync
  \<^verbatim>\<open>UNASSIGNED\<close> \<Rightarrow> fallback (current GCP); else the min in-sync LCP.
  We still take \<open>max\<close> with the prior GCP so the model never moves GCP
  backwards if a caller would have tripped Java's assert.
\<close>

definition compute_global_checkpoint :: "replication_tracker \<Rightarrow> seq_no" where
  "compute_global_checkpoint tracker =
     (if rt_pending_in_sync tracker \<noteq> {} \<or> has_unassigned_in_sync tracker then
        rt_global_checkpoint tracker
      else (case min_assigned_in_sync_checkpoint tracker of
              None \<Rightarrow> rt_global_checkpoint tracker
            | Some min_cp \<Rightarrow> max (rt_global_checkpoint tracker) min_cp))"

  text \<open>
    Note: when pending is empty and a min exists, Java advances GCP up to that
    min (never backwards). Here \<open>max\<close> with the prior GCP encodes monotonicity.
  \<close>

definition advance_global_checkpoint :: "replication_tracker \<Rightarrow> replication_tracker" where
  "advance_global_checkpoint tracker =
     tracker\<lparr>rt_global_checkpoint := compute_global_checkpoint tracker\<rparr>"

text \<open>
  M84 / FIDELITY_GAPS A3: mark-stale / fail-shard remove the copy from the
  in-sync set (Java master path). GCP may be recomputed by a later
  \<^verbatim>\<open>updateFromMaster\<close> / advance step. M96: the copy also stops being
  tracked and pending, as when \<^verbatim>\<open>updateFromMaster\<close> drops its entry
  (\<^verbatim>\<open>ReplicationTracker.java:1179-1196\<close>).
\<close>

definition remove_in_sync ::
  "allocation_id \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker"
  where
  "remove_in_sync allocation_id tracker =
     tracker\<lparr>rt_in_sync := rt_in_sync tracker - {allocation_id},
             rt_tracked := rt_tracked tracker - {allocation_id},
             rt_pending_in_sync := rt_pending_in_sync tracker - {allocation_id}\<rparr>"

definition activate_primary_mode ::
  "allocation_id \<Rightarrow> seq_no \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker option"
  where
  "activate_primary_mode primary_aid local_checkpoint tracker =
     (if rt_primary_mode tracker
         \<or> local_checkpoint < rt_global_checkpoint tracker
         \<or> local_checkpoint < no_ops_performed
      then None
      else Some (advance_global_checkpoint
                   (update_local_checkpoint primary_aid local_checkpoint
                      (add_in_sync primary_aid
                         (tracker\<lparr>rt_primary_mode := True,
                                  rt_tracked := insert primary_aid (rt_tracked tracker)\<rparr>)))))"

text \<open>
  M96: \<^verbatim>\<open>ReplicationTracker.initiateTracking\<close> (\<^verbatim>\<open>ReplicationTracker.java:1227-1239\<close>):
  in primary mode and outside a handoff (asserted), a copy the tracker knows
  from the routing it applied starts being tracked; an unknown copy is an
  \<^verbatim>\<open>IllegalStateException\<close>.
\<close>

definition initiate_tracking ::
  "allocation_id \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker option"
  where
  "initiate_tracking allocation_id tracker =
     (if \<not> rt_primary_mode tracker
         \<or> rt_handoff_in_progress tracker
         \<or> rt_local_checkpoints tracker allocation_id = None
      then None
      else Some (tracker\<lparr>rt_tracked := insert allocation_id (rt_tracked tracker)\<rparr>))"

lemma initiate_tracking_fields:
  assumes "initiate_tracking allocation_id tracker = Some tracker'"
  shows "tracker' = tracker\<lparr>rt_tracked := insert allocation_id (rt_tracked tracker)\<rparr>"
    and "rt_primary_mode tracker" and "\<not> rt_handoff_in_progress tracker"
    and "rt_local_checkpoints tracker allocation_id \<noteq> None"
  using assms by (auto simp: initiate_tracking_def split: if_splits)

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

text \<open>
  M95: the relocation target's tracker after the handoff
  (\<^verbatim>\<open>ReplicationTracker.activateWithPrimaryContext\<close>,
  \<^verbatim>\<open>ReplicationTracker.java:1457-1477\<close>): primary mode, with the source's
  checkpoints, then \<^verbatim>\<open>updateGlobalCheckpointOnPrimary\<close>. The argument is the
  source's tracker during the handoff.
\<close>

definition activate_with_primary_context ::
  "replication_tracker \<Rightarrow> replication_tracker"
  where
  "activate_with_primary_context context =
     advance_global_checkpoint
       (context\<lparr>
          rt_primary_mode        := True,
          rt_handoff_in_progress := False,
          rt_relocated           := False
        \<rparr>)"

lemma activate_with_primary_context_fields [simp]:
  "rt_in_sync (activate_with_primary_context t) = rt_in_sync t"
  "rt_tracked (activate_with_primary_context t) = rt_tracked t"
  "rt_local_checkpoints (activate_with_primary_context t) = rt_local_checkpoints t"
  "rt_pending_in_sync (activate_with_primary_context t) = rt_pending_in_sync t"
  "rt_primary_mode (activate_with_primary_context t)"
  "\<not> rt_handoff_in_progress (activate_with_primary_context t)"
  "\<not> rt_relocated (activate_with_primary_context t)"
  by (simp_all add: activate_with_primary_context_def advance_global_checkpoint_def)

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
    and "\<not> has_unassigned_in_sync tracker"
    and "min_assigned_in_sync_checkpoint tracker = Some min_cp"
    and "rt_global_checkpoint tracker \<le> min_cp"
  shows "rt_global_checkpoint (advance_global_checkpoint tracker) \<le> min_cp"
  using assms by (simp add: advance_global_checkpoint_def compute_global_checkpoint_def)

lemma advance_gcp_monotone:
  "rt_global_checkpoint tracker \<le> rt_global_checkpoint (advance_global_checkpoint tracker)"
  by (cases "rt_pending_in_sync tracker = {}";
      cases "has_unassigned_in_sync tracker";
      cases "min_assigned_in_sync_checkpoint tracker")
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
  M96: the copy must be known (else \<^verbatim>\<open>IllegalStateException\<close>), tracked and
  not already pending (asserted, \<^verbatim>\<open>ReplicationTracker.java:1252-1260\<close>).
\<close>

definition begin_mark_allocation_in_sync ::
  "allocation_id \<Rightarrow> seq_no \<Rightarrow> replication_tracker \<Rightarrow>
     (replication_tracker \<times> bool) option"
  where
  "begin_mark_allocation_in_sync allocation_id local_checkpoint tracker =
     (if \<not> may_mutate_primary_checkpoints tracker
         \<or> rt_local_checkpoints tracker allocation_id = None
         \<or> allocation_id \<notin> rt_tracked tracker
         \<or> allocation_id \<in> rt_pending_in_sync tracker
         \<or> local_checkpoint < no_ops_performed
         \<or> (allocation_id \<in> rt_in_sync tracker
              \<and> local_checkpoint < rt_global_checkpoint tracker)
      then None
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
     (if \<not> may_mutate_primary_checkpoints tracker
         \<or> rt_local_checkpoints tracker allocation_id = None
         \<or> local_checkpoint < no_ops_performed
         \<or> (allocation_id \<in> rt_in_sync tracker
              \<and> local_checkpoint < rt_global_checkpoint tracker)
      then None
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
    and "rt_local_checkpoints tracker allocation_id \<noteq> None"
    and "allocation_id \<in> rt_tracked tracker"
    and "allocation_id \<notin> rt_pending_in_sync tracker"
    and "local_checkpoint \<ge> rt_global_checkpoint tracker"
    and "\<not> local_checkpoint < no_ops_performed"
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
    and "rt_local_checkpoints tracker allocation_id \<noteq> None"
    and "allocation_id \<in> rt_tracked tracker"
    and "allocation_id \<notin> rt_pending_in_sync tracker"
    and "local_checkpoint < rt_global_checkpoint tracker"
    and "\<not> local_checkpoint < no_ops_performed"
    and "allocation_id \<notin> rt_in_sync tracker"
  shows "\<exists>tracker'.
           begin_mark_allocation_in_sync allocation_id local_checkpoint tracker =
             Some (tracker', True)
           \<and> still_waiting_in_sync allocation_id tracker'"
  using assms
  by (auto simp: begin_mark_allocation_in_sync_def update_local_checkpoint_def
                 mark_pending_in_sync_def still_waiting_in_sync_def Let_def)

lemma notify_promotes_pending_when_caught_up:
  assumes "may_mutate_primary_checkpoints tracker"
    and "rt_local_checkpoints tracker allocation_id \<noteq> None"
    and "allocation_id \<in> rt_pending_in_sync tracker"
    and "local_checkpoint \<ge> rt_global_checkpoint tracker"
    and "\<not> local_checkpoint < no_ops_performed"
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
     rt_in_sync tracker \<union> rt_tracked tracker \<union> dom (rt_local_checkpoints tracker)
     \<union> rt_pending_in_sync tracker"

definition remove_unknown_allocations ::
  "allocation_id set \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker \<times> bool"
  where
  "remove_unknown_allocations keep tracker =
     (let removed = known_allocation_ids tracker - keep;
          tracker1 =
            tracker\<lparr>
              rt_in_sync := rt_in_sync tracker - removed,
              rt_tracked := rt_tracked tracker - removed,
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
      else if \<not> finite in_sync_ids \<or> \<not> finite initializing_ids then None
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
                    rt_tracked := in_sync_ids,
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
    and "finite in_sync_ids" and "finite initializing_ids"
  shows "\<exists>tracker'.
           update_from_master version in_sync_ids initializing_ids tracker =
             Some tracker'"
  using assms unfolding update_from_master_def
  by (simp add: Let_def split: prod.splits)

lemma update_from_master_refuses_fabricated_in_sync:
  assumes "rt_primary_mode tracker"
    and "\<not> master_in_sync_ids_locally_known in_sync_ids tracker"
    and "version > rt_applied_cluster_state_version tracker"
    and "finite in_sync_ids" and "finite initializing_ids"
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
    and "finite in_sync_ids" and "finite initializing_ids"
  shows "\<exists>tracker'.
           update_from_master version in_sync_ids initializing_ids tracker =
             Some tracker'
           \<and> rt_applied_cluster_state_version tracker' = version"
  using assms unfolding update_from_master_def
  by (simp add: remove_unknown_allocations_def
                add_initializing_ids_primary_def advance_global_checkpoint_def
                Let_def split: prod.splits)

lemma remove_unknown_clears_pending_for_removed:
  assumes "allocation_id \<notin> keep"
    and "allocation_id \<in> rt_pending_in_sync tracker"
  shows "allocation_id \<notin>
           rt_pending_in_sync (fst (remove_unknown_allocations keep tracker))"
  using assms by (simp add: remove_unknown_allocations_def known_allocation_ids_def Let_def)


subsection \<open>tracker_gcp_ok preservation\<close>

text \<open>
  GCP \<open>\<le>\<close> every assigned (non-\<^verbatim>\<open>UNASSIGNED\<close>) in-sync LCP, with a finite
  in-sync set. System must not post-filter on GCP; enable a step when the
  component returns \<open>Some\<close> (interrupt is total). Activate refuses
  \<open>local_checkpoint < GCP\<close> / \<open>< NO_OPS\<close> (Java asserts \<^verbatim>\<open>invariant()\<close>
  after \<^verbatim>\<open>activatePrimaryMode\<close>). Begin-mark / notify refuse an already
  in-sync id with LCP below GCP (not a Java call shape under the invariant).
\<close>

definition tracker_gcp_ok :: "replication_tracker \<Rightarrow> bool" where
  "tracker_gcp_ok tracker \<longleftrightarrow>
     finite (rt_in_sync tracker) \<and>
     (\<forall>cp. cp \<in> assigned_in_sync_checkpoints tracker
           \<longrightarrow> rt_global_checkpoint tracker \<le> cp)"

lemma remove_in_sync_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
  shows "tracker_gcp_ok (remove_in_sync allocation_id tracker)"
  using assms
  by (auto simp: remove_in_sync_def tracker_gcp_ok_def assigned_in_sync_checkpoints_def)

text \<open>
  M94: the tracker of a replica that is about to be promoted. A replica's
  tracker is in replica mode, knows the in-sync and tracked ids from the
  cluster state it applied, holds \<^verbatim>\<open>UNASSIGNED\<close> for their local
  checkpoints (\<^verbatim>\<open>updateFromMaster\<close> in replica mode) and the global checkpoint
  the primary last sent it.
\<close>

definition tracker_as_replica ::
  "seq_no \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker"
  where
  "tracker_as_replica gcp tracker =
     tracker\<lparr>
       rt_tracked := rt_in_sync tracker,
       rt_local_checkpoints :=
         (\<lambda>aid. map_option (\<lambda>_. unassigned_seq_no) (rt_local_checkpoints tracker aid)),
       rt_global_checkpoint   := gcp,
       rt_pending_in_sync     := {},
       rt_primary_mode        := False,
       rt_handoff_in_progress := False,
       rt_relocated           := False
     \<rparr>"

lemma tracker_as_replica_fields [simp]:
  "rt_in_sync (tracker_as_replica gcp tracker) = rt_in_sync tracker"
  "rt_tracked (tracker_as_replica gcp tracker) = rt_in_sync tracker"
  "rt_global_checkpoint (tracker_as_replica gcp tracker) = gcp"
  "\<not> rt_primary_mode (tracker_as_replica gcp tracker)"
  "\<not> rt_handoff_in_progress (tracker_as_replica gcp tracker)"
  "\<not> rt_relocated (tracker_as_replica gcp tracker)"
  "rt_pending_in_sync (tracker_as_replica gcp tracker) = {}"
  by (simp_all add: tracker_as_replica_def)

lemma tracker_as_replica_gcp_ok:
  assumes "tracker_gcp_ok tracker"
  shows "tracker_gcp_ok (tracker_as_replica gcp tracker)"
  using assms
  by (auto simp: tracker_gcp_ok_def tracker_as_replica_def assigned_in_sync_checkpoints_def)

lemma assigned_in_sync_checkpoints_finite:
  assumes "finite (rt_in_sync tracker)"
  shows "finite (assigned_in_sync_checkpoints tracker)"
proof -
  have "assigned_in_sync_checkpoints tracker \<subseteq>
          (\<lambda>aid. the (rt_local_checkpoints tracker aid)) ` rt_in_sync tracker"
  proof
    fix x assume "x \<in> assigned_in_sync_checkpoints tracker"
    then obtain aid where
      "aid \<in> rt_in_sync tracker"
      and "rt_local_checkpoints tracker aid = Some x"
      by (auto simp: assigned_in_sync_checkpoints_def)
    then have "x = the (rt_local_checkpoints tracker aid)" by simp
    with \<open>aid \<in> rt_in_sync tracker\<close>
    show "x \<in> (\<lambda>aid. the (rt_local_checkpoints tracker aid)) ` rt_in_sync tracker"
      by (rule rev_image_eqI)
  qed
  then show ?thesis
    using finite_imageI[OF assms] by (rule finite_subset)
qed

lemma initial_tracker_gcp_ok:
  "tracker_gcp_ok (replication_tracker_initial gcp)"
  by (simp add: tracker_gcp_ok_def replication_tracker_initial_def
                assigned_in_sync_checkpoints_def)

lemma advance_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
  shows "tracker_gcp_ok (advance_global_checkpoint tracker)"
proof -
  from assms have fin: "finite (rt_in_sync tracker)"
    and le: "\<And>cp. cp \<in> assigned_in_sync_checkpoints tracker \<Longrightarrow>
                    rt_global_checkpoint tracker \<le> cp"
    by (simp_all add: tracker_gcp_ok_def)
  have fin': "finite (rt_in_sync (advance_global_checkpoint tracker))"
    using fin by (simp add: advance_global_checkpoint_def)
  have assigned_same:
    "assigned_in_sync_checkpoints (advance_global_checkpoint tracker) =
       assigned_in_sync_checkpoints tracker"
    by (simp add: advance_global_checkpoint_def assigned_in_sync_checkpoints_def)
  have "\<And>cp. cp \<in> assigned_in_sync_checkpoints tracker \<Longrightarrow>
              rt_global_checkpoint (advance_global_checkpoint tracker) \<le> cp"
  proof -
    fix cp assume cp: "cp \<in> assigned_in_sync_checkpoints tracker"
    from le[OF cp] have gcp_le: "rt_global_checkpoint tracker \<le> cp" .
    show "rt_global_checkpoint (advance_global_checkpoint tracker) \<le> cp"
    proof (cases "rt_pending_in_sync tracker \<noteq> {} \<or> has_unassigned_in_sync tracker")
      case True
      then show ?thesis
        using gcp_le
        by (simp add: advance_global_checkpoint_def compute_global_checkpoint_def)
    next
      case False
      then have pend: "rt_pending_in_sync tracker = {}"
        and nun: "\<not> has_unassigned_in_sync tracker" by simp_all
      show ?thesis
      proof (cases "min_assigned_in_sync_checkpoint tracker")
        case None
        then show ?thesis
          using pend nun gcp_le
          by (simp add: advance_global_checkpoint_def compute_global_checkpoint_def)
      next
        case (Some min_cp)
        then have nonempty: "assigned_in_sync_checkpoints tracker \<noteq> {}"
          and min_eq: "min_cp = Min (assigned_in_sync_checkpoints tracker)"
          by (auto simp: min_assigned_in_sync_checkpoint_def split: if_splits)
        from assigned_in_sync_checkpoints_finite[OF fin] nonempty min_eq cp
        have "min_cp \<le> cp" by (simp add: Min_le)
        with gcp_le pend nun Some
        show ?thesis
          by (simp add: advance_global_checkpoint_def compute_global_checkpoint_def)
      qed
    qed
  qed
  then show ?thesis
    using fin' assigned_same by (simp add: tracker_gcp_ok_def)
qed

lemma start_handoff_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
    and "start_relocation_handoff tracker = Some tracker'"
  shows "tracker_gcp_ok tracker'"
proof -
  from assms(2) have "tracker' = tracker\<lparr>rt_handoff_in_progress := True\<rparr>"
    by (auto simp: start_relocation_handoff_def split: if_splits)
  with assms(1) show ?thesis
    by (simp add: tracker_gcp_ok_def assigned_in_sync_checkpoints_def)
qed

lemma abort_handoff_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
    and "abort_relocation_handoff tracker = Some tracker'"
  shows "tracker_gcp_ok tracker'"
proof -
  from assms(2) have "tracker' = tracker\<lparr>rt_handoff_in_progress := False\<rparr>"
    by (auto simp: abort_relocation_handoff_def split: if_splits)
  with assms(1) show ?thesis
    by (simp add: tracker_gcp_ok_def assigned_in_sync_checkpoints_def)
qed

lemma complete_handoff_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
    and "complete_relocation_handoff tracker = Some tracker'"
  shows "tracker_gcp_ok tracker'"
proof -
  from assms(2) have
    "tracker' = tracker\<lparr>
                   rt_primary_mode        := False,
                   rt_handoff_in_progress := False,
                   rt_relocated           := True,
                   rt_local_checkpoints   := Map.empty\<rparr>"
    by (auto simp: complete_relocation_handoff_def split: if_splits)
  with assms(1) show ?thesis
    by (simp add: tracker_gcp_ok_def assigned_in_sync_checkpoints_def)
qed

lemma interrupt_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
  shows "tracker_gcp_ok (interrupt_pending_in_sync_wait allocation_id tracker)"
proof (cases "allocation_id \<in> rt_pending_in_sync tracker")
  case False
  then show ?thesis using assms by (simp add: interrupt_pending_in_sync_wait_def)
next
  case True
  let ?t1 = "clear_pending_in_sync allocation_id tracker"
  from assms have "tracker_gcp_ok ?t1"
    by (simp add: tracker_gcp_ok_def clear_pending_in_sync_def
                  assigned_in_sync_checkpoints_def)
  moreover have "interrupt_pending_in_sync_wait allocation_id tracker =
                   advance_global_checkpoint ?t1"
    using True by (simp add: interrupt_pending_in_sync_wait_def)
  ultimately show ?thesis using advance_preserves_tracker_gcp_ok by simp
qed

lemma mode_flag_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
  shows "tracker_gcp_ok (tracker\<lparr>rt_primary_mode := m\<rparr>)"
  using assms
  by (simp add: tracker_gcp_ok_def assigned_in_sync_checkpoints_def)

lemma activate_with_primary_context_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
  shows "tracker_gcp_ok (activate_with_primary_context tracker)"
proof -
  have "tracker_gcp_ok
          (tracker\<lparr>rt_primary_mode := True, rt_handoff_in_progress := False,
                   rt_relocated := False\<rparr>)"
    using assms by (simp add: tracker_gcp_ok_def assigned_in_sync_checkpoints_def)
  then show ?thesis
    unfolding activate_with_primary_context_def by (rule advance_preserves_tracker_gcp_ok)
qed

lemma local_checkpoint_ne_unassigned_of_ge_no_ops:
  assumes "\<not> local_checkpoint < no_ops_performed"
  shows "local_checkpoint \<noteq> unassigned_seq_no"
  using assms by (simp add: unassigned_seq_no_def no_ops_performed_def)

lemma in_sync_lcp_update_ge_gcp_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
    and "rt_global_checkpoint tracker \<le> local_checkpoint"
    and "local_checkpoint \<noteq> unassigned_seq_no"
  shows "tracker_gcp_ok
           (update_local_checkpoint allocation_id local_checkpoint
              (add_in_sync allocation_id tracker))"
proof -
  let ?t =
    "update_local_checkpoint allocation_id local_checkpoint
       (add_in_sync allocation_id tracker)"
  from assms(1) have fin: "finite (rt_in_sync tracker)"
    and le: "\<And>cp. cp \<in> assigned_in_sync_checkpoints tracker \<Longrightarrow>
                    rt_global_checkpoint tracker \<le> cp"
    by (simp_all add: tracker_gcp_ok_def)
  have fin': "finite (rt_in_sync ?t)"
    using fin by (simp add: add_in_sync_def clear_pending_in_sync_def
                            update_local_checkpoint_def)
  have gcp_same: "rt_global_checkpoint ?t = rt_global_checkpoint tracker"
    by (simp add: add_in_sync_def clear_pending_in_sync_def update_local_checkpoint_def)
  have "\<And>cp. cp \<in> assigned_in_sync_checkpoints ?t \<Longrightarrow>
              rt_global_checkpoint tracker \<le> cp"
  proof -
    fix cp assume "cp \<in> assigned_in_sync_checkpoints ?t"
    then obtain aid where
      aid_in: "aid \<in> rt_in_sync ?t"
      and aid_cp: "rt_local_checkpoints ?t aid = Some cp"
      and not_u: "cp \<noteq> unassigned_seq_no"
      by (auto simp: assigned_in_sync_checkpoints_def)
    show "rt_global_checkpoint tracker \<le> cp"
    proof (cases "aid = allocation_id")
      case True
      then have "cp = local_checkpoint"
        using aid_cp
        by (simp add: add_in_sync_def clear_pending_in_sync_def
                      update_local_checkpoint_def)
      with assms(2) show ?thesis by simp
    next
      case False
      then have "aid \<in> rt_in_sync tracker"
        and "rt_local_checkpoints tracker aid = Some cp"
        using aid_in aid_cp
        by (auto simp: add_in_sync_def clear_pending_in_sync_def
                       update_local_checkpoint_def)
      then have "cp \<in> assigned_in_sync_checkpoints tracker"
        using not_u by (auto simp: assigned_in_sync_checkpoints_def)
      then show ?thesis by (rule le)
    qed
  qed
  then show ?thesis
    using fin' gcp_same by (simp add: tracker_gcp_ok_def)
qed

lemma activate_primary_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
    and "activate_primary_mode primary_aid local_checkpoint tracker = Some tracker'"
  shows "tracker_gcp_ok tracker'"
proof -
  from assms(2) have
    lcp_ge: "rt_global_checkpoint tracker \<le> local_checkpoint"
    and lcp_ge_noop: "\<not> local_checkpoint < no_ops_performed"
    and eq:
      "tracker' =
         advance_global_checkpoint
           (update_local_checkpoint primary_aid local_checkpoint
              (add_in_sync primary_aid
                 (tracker\<lparr>rt_primary_mode := True,
                          rt_tracked := insert primary_aid (rt_tracked tracker)\<rparr>)))"
    by (auto simp: activate_primary_mode_def split: if_splits)
  let ?base = "tracker\<lparr>rt_primary_mode := True,
                       rt_tracked := insert primary_aid (rt_tracked tracker)\<rparr>"
  from assms(1) have "tracker_gcp_ok ?base"
    by (simp add: tracker_gcp_ok_def assigned_in_sync_checkpoints_def)
  from lcp_ge_noop have "local_checkpoint \<noteq> unassigned_seq_no"
    by (rule local_checkpoint_ne_unassigned_of_ge_no_ops)
  have ge_base: "rt_global_checkpoint ?base \<le> local_checkpoint"
    using lcp_ge by simp
  have
    "tracker_gcp_ok
       (update_local_checkpoint primary_aid local_checkpoint
          (add_in_sync primary_aid ?base))"
    using \<open>tracker_gcp_ok ?base\<close> ge_base \<open>local_checkpoint \<noteq> unassigned_seq_no\<close>
    by (rule in_sync_lcp_update_ge_gcp_preserves_tracker_gcp_ok)
  with eq show ?thesis using advance_preserves_tracker_gcp_ok by simp
qed

lemma pending_lcp_update_preserves_assigned:
  assumes "allocation_id \<notin> rt_in_sync tracker"
  shows "assigned_in_sync_checkpoints
           (update_local_checkpoint allocation_id local_checkpoint tracker) =
         assigned_in_sync_checkpoints tracker"
  using assms by (auto simp: update_local_checkpoint_def assigned_in_sync_checkpoints_def)

lemma begin_mark_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
    and "begin_mark_allocation_in_sync allocation_id local_checkpoint tracker =
           Some (tracker', waiting)"
  shows "tracker_gcp_ok tracker'"
proof -
  from assms(2) have
    mut: "may_mutate_primary_checkpoints tracker"
    and known: "rt_local_checkpoints tracker allocation_id \<noteq> None"
    and tr: "allocation_id \<in> rt_tracked tracker"
    and np: "allocation_id \<notin> rt_pending_in_sync tracker"
    and ge_noop: "\<not> local_checkpoint < no_ops_performed"
    and not_bad: "\<not> (allocation_id \<in> rt_in_sync tracker
                       \<and> local_checkpoint < rt_global_checkpoint tracker)"
    by (auto simp: begin_mark_allocation_in_sync_def split: if_splits)
  let ?t1 = "update_local_checkpoint allocation_id local_checkpoint tracker"
  have gcp_t1: "rt_global_checkpoint ?t1 = rt_global_checkpoint tracker"
    by (simp add: update_local_checkpoint_def)
  from ge_noop have ne_u: "local_checkpoint \<noteq> unassigned_seq_no"
    by (rule local_checkpoint_ne_unassigned_of_ge_no_ops)
  show ?thesis
  proof (cases "rt_global_checkpoint tracker \<le> local_checkpoint")
    case True
    with gcp_t1 have ge_t1: "rt_global_checkpoint ?t1 \<le> local_checkpoint" by simp
    from assms(2) mut known tr np ge_noop not_bad ge_t1 have
      eq: "tracker' = advance_global_checkpoint (add_in_sync allocation_id ?t1)"
      by (simp add: begin_mark_allocation_in_sync_def Let_def)
    have same:
      "update_local_checkpoint allocation_id local_checkpoint
         (add_in_sync allocation_id tracker) =
       add_in_sync allocation_id ?t1"
      by (simp add: add_in_sync_def clear_pending_in_sync_def update_local_checkpoint_def)
    have "tracker_gcp_ok
            (update_local_checkpoint allocation_id local_checkpoint
               (add_in_sync allocation_id tracker))"
      using assms(1) True ne_u
      by (rule in_sync_lcp_update_ge_gcp_preserves_tracker_gcp_ok)
    then have "tracker_gcp_ok (add_in_sync allocation_id ?t1)"
      using same by simp
    with eq show ?thesis using advance_preserves_tracker_gcp_ok by simp
  next
    case False
    with gcp_t1 have "\<not> rt_global_checkpoint ?t1 \<le> local_checkpoint" by simp
    with assms(2) mut known tr np ge_noop not_bad have
      eq: "tracker' = mark_pending_in_sync allocation_id ?t1"
      by (simp add: begin_mark_allocation_in_sync_def Let_def)
    from False not_bad have "allocation_id \<notin> rt_in_sync tracker" by auto
    then have "assigned_in_sync_checkpoints ?t1 =
                 assigned_in_sync_checkpoints tracker"
      by (rule pending_lcp_update_preserves_assigned)
    moreover from assms(1) have fin: "finite (rt_in_sync tracker)"
      and le: "\<And>cp. cp \<in> assigned_in_sync_checkpoints tracker \<Longrightarrow>
                      rt_global_checkpoint tracker \<le> cp"
      by (simp_all add: tracker_gcp_ok_def)
    ultimately have "tracker_gcp_ok ?t1"
      using fin
      by (simp add: tracker_gcp_ok_def update_local_checkpoint_def
                    assigned_in_sync_checkpoints_def)
    with eq show ?thesis
      by (simp add: tracker_gcp_ok_def mark_pending_in_sync_def
                    assigned_in_sync_checkpoints_def)
  qed
qed

lemma notify_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
    and "update_local_checkpoint_may_notify allocation_id local_checkpoint tracker =
           Some tracker'"
  shows "tracker_gcp_ok tracker'"
proof -
  from assms(2) have
    mut: "may_mutate_primary_checkpoints tracker"
    and known: "rt_local_checkpoints tracker allocation_id \<noteq> None"
    and ge_noop: "\<not> local_checkpoint < no_ops_performed"
    and not_bad: "\<not> (allocation_id \<in> rt_in_sync tracker
                       \<and> local_checkpoint < rt_global_checkpoint tracker)"
    by (auto simp: update_local_checkpoint_may_notify_def split: if_splits)
  let ?t1 = "update_local_checkpoint allocation_id local_checkpoint tracker"
  have gcp_t1: "rt_global_checkpoint ?t1 = rt_global_checkpoint tracker"
    by (simp add: update_local_checkpoint_def)
  have pend_t1: "allocation_id \<in> rt_pending_in_sync ?t1 \<longleftrightarrow>
                   allocation_id \<in> rt_pending_in_sync tracker"
    by (simp add: update_local_checkpoint_def)
  from ge_noop have ne_u: "local_checkpoint \<noteq> unassigned_seq_no"
    by (rule local_checkpoint_ne_unassigned_of_ge_no_ops)
  show ?thesis
  proof (cases "allocation_id \<in> rt_pending_in_sync tracker")
    case pend: True
    show ?thesis
    proof (cases "rt_global_checkpoint tracker \<le> local_checkpoint")
      case True
      with gcp_t1 pend_t1 pend have
        "allocation_id \<in> rt_pending_in_sync ?t1"
        and "rt_global_checkpoint ?t1 \<le> local_checkpoint" by simp_all
      with assms(2) mut known ge_noop not_bad have eq:
        "tracker' =
           advance_global_checkpoint
             (add_in_sync allocation_id
                (clear_pending_in_sync allocation_id ?t1))"
        by (simp add: update_local_checkpoint_may_notify_def Let_def)
      have same:
        "update_local_checkpoint allocation_id local_checkpoint
           (add_in_sync allocation_id tracker) =
         add_in_sync allocation_id (clear_pending_in_sync allocation_id ?t1)"
        by (simp add: add_in_sync_def clear_pending_in_sync_def
                      update_local_checkpoint_def)
      have "tracker_gcp_ok
              (update_local_checkpoint allocation_id local_checkpoint
                 (add_in_sync allocation_id tracker))"
        using assms(1) True ne_u
        by (rule in_sync_lcp_update_ge_gcp_preserves_tracker_gcp_ok)
      then have "tracker_gcp_ok
                   (add_in_sync allocation_id
                      (clear_pending_in_sync allocation_id ?t1))"
        using same by simp
      with eq show ?thesis using advance_preserves_tracker_gcp_ok by simp
    next
      case False
      with gcp_t1 pend_t1 pend have
        "allocation_id \<in> rt_pending_in_sync ?t1"
        and "\<not> rt_global_checkpoint ?t1 \<le> local_checkpoint" by simp_all
      with assms(2) mut known ge_noop not_bad have eq: "tracker' = ?t1"
        by (simp add: update_local_checkpoint_may_notify_def Let_def)
      from not_bad False have "allocation_id \<notin> rt_in_sync tracker" by auto
      then have "assigned_in_sync_checkpoints ?t1 =
                   assigned_in_sync_checkpoints tracker"
        by (rule pending_lcp_update_preserves_assigned)
      moreover from assms(1) have fin: "finite (rt_in_sync tracker)"
        and le: "\<And>cp. cp \<in> assigned_in_sync_checkpoints tracker \<Longrightarrow>
                        rt_global_checkpoint tracker \<le> cp"
        by (simp_all add: tracker_gcp_ok_def)
      ultimately show ?thesis
        using fin eq
        by (simp add: tracker_gcp_ok_def update_local_checkpoint_def
                      assigned_in_sync_checkpoints_def)
    qed
  next
    case not_pend: False
    with pend_t1 have "allocation_id \<notin> rt_pending_in_sync ?t1" by simp
    with assms(2) mut known ge_noop not_bad have eq:
      "tracker' = advance_global_checkpoint ?t1"
      by (simp add: update_local_checkpoint_may_notify_def Let_def)
    show ?thesis
    proof (cases "allocation_id \<in> rt_in_sync tracker")
      case True
      with not_bad have ge: "rt_global_checkpoint tracker \<le> local_checkpoint"
        by auto
      from assms(1) have fin: "finite (rt_in_sync tracker)"
        and le: "\<And>cp. cp \<in> assigned_in_sync_checkpoints tracker \<Longrightarrow>
                        rt_global_checkpoint tracker \<le> cp"
        by (simp_all add: tracker_gcp_ok_def)
      have "tracker_gcp_ok ?t1"
      proof -
        have fin': "finite (rt_in_sync ?t1)"
          using fin by (simp add: update_local_checkpoint_def)
        have "\<And>cp. cp \<in> assigned_in_sync_checkpoints ?t1 \<Longrightarrow>
                    rt_global_checkpoint tracker \<le> cp"
        proof -
          fix cp assume "cp \<in> assigned_in_sync_checkpoints ?t1"
          then obtain aid where
            aid_in: "aid \<in> rt_in_sync ?t1"
            and aid_cp: "rt_local_checkpoints ?t1 aid = Some cp"
            and not_u: "cp \<noteq> unassigned_seq_no"
            by (auto simp: assigned_in_sync_checkpoints_def)
          show "rt_global_checkpoint tracker \<le> cp"
          proof (cases "aid = allocation_id")
            case True
            then have "cp = local_checkpoint"
              using aid_cp by (simp add: update_local_checkpoint_def)
            with ge show ?thesis by simp
          next
            case False
            then have "aid \<in> rt_in_sync tracker"
              and "rt_local_checkpoints tracker aid = Some cp"
              using aid_in aid_cp
              by (auto simp: update_local_checkpoint_def)
            then have "cp \<in> assigned_in_sync_checkpoints tracker"
              using not_u by (auto simp: assigned_in_sync_checkpoints_def)
            then show ?thesis by (rule le)
          qed
        qed
        then show ?thesis
          using fin' gcp_t1 by (simp add: tracker_gcp_ok_def)
      qed
      with eq show ?thesis using advance_preserves_tracker_gcp_ok by simp
    next
      case False
      then have "assigned_in_sync_checkpoints ?t1 =
                   assigned_in_sync_checkpoints tracker"
        by (rule pending_lcp_update_preserves_assigned)
      moreover from assms(1) have fin: "finite (rt_in_sync tracker)"
        by (simp add: tracker_gcp_ok_def)
      moreover from assms(1) have
        "\<And>cp. cp \<in> assigned_in_sync_checkpoints tracker \<Longrightarrow>
               rt_global_checkpoint tracker \<le> cp"
        by (simp add: tracker_gcp_ok_def)
      ultimately have "tracker_gcp_ok ?t1"
        using fin
        by (simp add: tracker_gcp_ok_def update_local_checkpoint_def
                      assigned_in_sync_checkpoints_def)
      with eq show ?thesis using advance_preserves_tracker_gcp_ok by simp
    qed
  qed
qed

lemma remove_unknown_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
  shows "tracker_gcp_ok (fst (remove_unknown_allocations keep tracker))"
proof -
  from assms have fin: "finite (rt_in_sync tracker)"
    and le: "\<And>cp. cp \<in> assigned_in_sync_checkpoints tracker \<Longrightarrow>
                    rt_global_checkpoint tracker \<le> cp"
    by (simp_all add: tracker_gcp_ok_def)
  let ?t' = "fst (remove_unknown_allocations keep tracker)"
  have sub: "rt_in_sync ?t' \<subseteq> rt_in_sync tracker"
    by (auto simp: remove_unknown_allocations_def known_allocation_ids_def Let_def)
  then have fin': "finite (rt_in_sync ?t')"
    using fin by (rule finite_subset)
  have "assigned_in_sync_checkpoints ?t' \<subseteq> assigned_in_sync_checkpoints tracker"
    by (auto simp: remove_unknown_allocations_def known_allocation_ids_def Let_def
                   assigned_in_sync_checkpoints_def)
  moreover have "rt_global_checkpoint ?t' = rt_global_checkpoint tracker"
    by (simp add: remove_unknown_allocations_def known_allocation_ids_def Let_def)
  ultimately show ?thesis
    using fin' le by (auto simp: tracker_gcp_ok_def)
qed

lemma add_initializing_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
  shows "tracker_gcp_ok (add_initializing_ids_primary initializing_ids tracker)"
  using assms
  by (auto simp: tracker_gcp_ok_def add_initializing_ids_primary_def
                 assigned_in_sync_checkpoints_def)

lemma update_from_master_preserves_tracker_gcp_ok:
  assumes ok: "tracker_gcp_ok tracker"
    and step: "update_from_master version in_sync_ids initializing_ids tracker =
                 Some tracker'"
  shows "tracker_gcp_ok tracker'"
proof (cases "version \<le> rt_applied_cluster_state_version tracker")
  case True
  with step have "tracker' = tracker" by (simp add: update_from_master_def)
  then show ?thesis using ok by simp
next
  case False
  note fresh = this
  with step have
    fins: "finite in_sync_ids" "finite initializing_ids"
    and known: "\<not> rt_primary_mode tracker
                \<or> master_in_sync_ids_locally_known in_sync_ids tracker"
    by (auto simp: update_from_master_def split: if_splits)
  define keep where "keep = in_sync_ids \<union> initializing_ids"
  obtain t1 removed where
    rm: "remove_unknown_allocations keep tracker = (t1, removed)"
    by (cases "remove_unknown_allocations keep tracker") auto
  have t1_ok: "tracker_gcp_ok t1"
    using ok rm
    by (metis fst_conv remove_unknown_preserves_tracker_gcp_ok)
  have prim1: "rt_primary_mode (fst (remove_unknown_allocations keep tracker)) =
                 rt_primary_mode tracker"
    by (simp add: remove_unknown_allocations_def known_allocation_ids_def Let_def)
  then have prim1': "rt_primary_mode t1 = rt_primary_mode tracker"
    using rm by simp
  show ?thesis
  proof (cases "rt_primary_mode tracker")
    case True
    note is_primary = this
    then have prim_t1: "rt_primary_mode t1" using prim1' by simp
    define t2 where "t2 = add_initializing_ids_primary initializing_ids t1"
    define t3 where "t3 = t2\<lparr>rt_applied_cluster_state_version := version\<rparr>"
    have t2_ok: "tracker_gcp_ok t2"
      using t1_ok by (simp add: t2_def add_initializing_preserves_tracker_gcp_ok)
    then have t3_ok: "tracker_gcp_ok t3"
      by (simp add: t3_def tracker_gcp_ok_def assigned_in_sync_checkpoints_def)
    have prim_t2: "rt_primary_mode t2"
      using prim_t1 by (simp add: t2_def add_initializing_ids_primary_def)
    have prim_t3: "rt_primary_mode t3" using prim_t2 by (simp add: t3_def)
    show ?thesis
    proof (cases removed)
      case True
      from step fresh fins known is_primary keep_def rm prim_t1 prim_t2 prim_t3 True
        t2_def t3_def
      have "tracker' = advance_global_checkpoint t3"
        by (simp add: update_from_master_def Let_def add_initializing_ids_primary_def)
      with t3_ok show ?thesis using advance_preserves_tracker_gcp_ok by simp
    next
      case False
      from step fresh fins known is_primary keep_def rm prim_t1 prim_t2 prim_t3 False
        t2_def t3_def
      have "tracker' = t3"
        by (simp add: update_from_master_def Let_def add_initializing_ids_primary_def)
      with t3_ok show ?thesis by simp
    qed
  next
    case False
    note not_primary = this
    then have not_prim_t1: "\<not> rt_primary_mode t1" using prim1' by simp
    define t2 where "t2 = t1\<lparr>
                 rt_in_sync := in_sync_ids,
                 rt_tracked := in_sync_ids,
                 rt_local_checkpoints :=
                   (\<lambda>allocation_id.
                      if allocation_id \<in> in_sync_ids \<union> initializing_ids then
                        Some unassigned_seq_no
                      else None)\<rparr>"
    define t3 where "t3 = t2\<lparr>rt_applied_cluster_state_version := version\<rparr>"
    have t2_ok: "tracker_gcp_ok t2"
      using fins
      by (auto simp: t2_def tracker_gcp_ok_def assigned_in_sync_checkpoints_def)
    then have t3_ok: "tracker_gcp_ok t3"
      by (auto simp: t3_def tracker_gcp_ok_def assigned_in_sync_checkpoints_def)
    from step fresh fins known not_primary not_prim_t1 keep_def rm t2_def t3_def
    have "tracker' = t3"
      by (simp add: update_from_master_def Let_def)
    with t3_ok show ?thesis by simp
  qed
qed

subsection \<open>In-sync growth (M93, FIDELITY_GAPS A3)\<close>

text \<open>Which allocation ids each tracker step can add to the in-sync set.\<close>

lemma remove_in_sync_in_sync [simp]:
  "rt_in_sync (remove_in_sync allocation_id tracker) = rt_in_sync tracker - {allocation_id}"
  by (simp add: remove_in_sync_def)

lemma activate_primary_in_sync:
  assumes "activate_primary_mode primary_aid local_checkpoint tracker = Some tracker'"
  shows "rt_in_sync tracker' = insert primary_aid (rt_in_sync tracker)"
  using assms
  by (auto simp: activate_primary_mode_def advance_global_checkpoint_def
                 update_local_checkpoint_def add_in_sync_def clear_pending_in_sync_def
           split: if_splits)

lemma relocation_handoff_keeps_in_sync:
  shows "start_relocation_handoff tracker = Some tracker' \<Longrightarrow>
           rt_in_sync tracker' = rt_in_sync tracker"
    and "abort_relocation_handoff tracker = Some tracker' \<Longrightarrow>
           rt_in_sync tracker' = rt_in_sync tracker"
    and "complete_relocation_handoff tracker = Some tracker' \<Longrightarrow>
           rt_in_sync tracker' = rt_in_sync tracker"
  by (auto simp: start_relocation_handoff_def abort_relocation_handoff_def
                 complete_relocation_handoff_def
           split: if_splits)

lemma begin_mark_in_sync_subset:
  assumes "begin_mark_allocation_in_sync allocation_id local_checkpoint tracker =
             Some (tracker', waiting)"
  shows "rt_in_sync tracker' \<subseteq> insert allocation_id (rt_in_sync tracker)"
  using assms
  by (auto simp: begin_mark_allocation_in_sync_def update_local_checkpoint_def
                 advance_global_checkpoint_def add_in_sync_def clear_pending_in_sync_def
                 mark_pending_in_sync_def Let_def
           split: if_splits)

lemma notify_in_sync_subset:
  assumes "update_local_checkpoint_may_notify allocation_id local_checkpoint tracker =
             Some tracker'"
  shows "rt_in_sync tracker' \<subseteq> insert allocation_id (rt_in_sync tracker)"
  using assms
  by (auto simp: update_local_checkpoint_may_notify_def update_local_checkpoint_def
                 advance_global_checkpoint_def add_in_sync_def clear_pending_in_sync_def
                 Let_def
           split: if_splits)

lemma interrupt_keeps_in_sync:
  "rt_in_sync (interrupt_pending_in_sync_wait allocation_id tracker) = rt_in_sync tracker"
  by (simp add: interrupt_pending_in_sync_wait_def advance_global_checkpoint_def
                clear_pending_in_sync_def)

lemma update_from_master_in_sync_subset:
  assumes step: "update_from_master version in_sync_ids initializing_ids tracker =
                   Some tracker'"
  shows "rt_in_sync tracker' \<subseteq> rt_in_sync tracker \<union> in_sync_ids"
proof (cases "version \<le> rt_applied_cluster_state_version tracker")
  case True
  with step have "tracker' = tracker" by (simp add: update_from_master_def)
  then show ?thesis by simp
next
  case False
  obtain t1 removed where
    rm: "remove_unknown_allocations (in_sync_ids \<union> initializing_ids) tracker = (t1, removed)"
    by (cases "remove_unknown_allocations (in_sync_ids \<union> initializing_ids) tracker") auto
  have t1_sub: "rt_in_sync t1 \<subseteq> rt_in_sync tracker"
    using rm by (auto simp: remove_unknown_allocations_def Let_def)
  from step False rm t1_sub show ?thesis
    by (auto simp: update_from_master_def Let_def add_initializing_ids_primary_def
                   advance_global_checkpoint_def
             split: if_splits)
qed

subsection \<open>Primary mode and handoff flags (M95)\<close>

text \<open>
  Only activation, the relocation handoff and taking over as a promoted replica
  change these flags; the checkpoint and cluster-state updates leave them alone.
\<close>

lemma begin_mark_keeps_flags:
  assumes "begin_mark_allocation_in_sync allocation_id local_checkpoint tracker =
             Some (tracker', waiting)"
  shows "rt_primary_mode tracker' = rt_primary_mode tracker"
    and "rt_handoff_in_progress tracker' = rt_handoff_in_progress tracker"
  using assms
  by (auto simp: begin_mark_allocation_in_sync_def update_local_checkpoint_def
                 add_in_sync_def clear_pending_in_sync_def mark_pending_in_sync_def
                 advance_global_checkpoint_def Let_def
           split: if_splits)

lemma notify_keeps_flags:
  assumes "update_local_checkpoint_may_notify allocation_id local_checkpoint tracker =
             Some tracker'"
  shows "rt_primary_mode tracker' = rt_primary_mode tracker"
    and "rt_handoff_in_progress tracker' = rt_handoff_in_progress tracker"
  using assms
  by (auto simp: update_local_checkpoint_may_notify_def update_local_checkpoint_def
                 add_in_sync_def clear_pending_in_sync_def advance_global_checkpoint_def
                 Let_def
           split: if_splits)

lemma interrupt_keeps_flags:
  "rt_primary_mode (interrupt_pending_in_sync_wait allocation_id tracker) =
     rt_primary_mode tracker"
  "rt_handoff_in_progress (interrupt_pending_in_sync_wait allocation_id tracker) =
     rt_handoff_in_progress tracker"
  by (simp_all add: interrupt_pending_in_sync_wait_def advance_global_checkpoint_def
                    clear_pending_in_sync_def)

lemma update_from_master_keeps_flags:
  assumes step: "update_from_master version in_sync_ids initializing_ids tracker =
                   Some tracker'"
  shows "rt_primary_mode tracker' = rt_primary_mode tracker
         \<and> rt_handoff_in_progress tracker' = rt_handoff_in_progress tracker"
proof (cases "version \<le> rt_applied_cluster_state_version tracker")
  case True
  with step have "tracker' = tracker" by (simp add: update_from_master_def)
  then show ?thesis by simp
next
  case False
  obtain t1 removed where
    rm: "remove_unknown_allocations (in_sync_ids \<union> initializing_ids) tracker = (t1, removed)"
    by (cases "remove_unknown_allocations (in_sync_ids \<union> initializing_ids) tracker") auto
  have t1: "rt_primary_mode t1 = rt_primary_mode tracker"
    "rt_handoff_in_progress t1 = rt_handoff_in_progress tracker"
    using rm by (auto simp: remove_unknown_allocations_def Let_def)
  from step False rm t1 show ?thesis
    by (auto simp: update_from_master_def Let_def add_initializing_ids_primary_def
                   advance_global_checkpoint_def
             split: if_splits)
qed

lemma activate_primary_flags:
  assumes "activate_primary_mode primary_aid local_checkpoint tracker = Some tracker'"
  shows "\<not> rt_primary_mode tracker"
    and "rt_handoff_in_progress tracker' = rt_handoff_in_progress tracker"
  using assms
  by (auto simp: activate_primary_mode_def advance_global_checkpoint_def
                 update_local_checkpoint_def add_in_sync_def clear_pending_in_sync_def
           split: if_splits)

subsection \<open>Tracking (M96)\<close>

lemma initiate_tracking_preserves_tracker_gcp_ok:
  assumes "tracker_gcp_ok tracker"
    and "initiate_tracking allocation_id tracker = Some tracker'"
  shows "tracker_gcp_ok tracker'"
proof -
  from assms(2) have "tracker' = tracker\<lparr>rt_tracked := insert allocation_id (rt_tracked tracker)\<rparr>"
    by (rule initiate_tracking_fields(1))
  with assms(1) show ?thesis
    by (simp add: tracker_gcp_ok_def assigned_in_sync_checkpoints_def)
qed

lemma initiate_tracking_keeps:
  assumes "initiate_tracking allocation_id tracker = Some tracker'"
  shows "rt_in_sync tracker' = rt_in_sync tracker"
    and "rt_pending_in_sync tracker' = rt_pending_in_sync tracker"
    and "rt_local_checkpoints tracker' = rt_local_checkpoints tracker"
    and "rt_global_checkpoint tracker' = rt_global_checkpoint tracker"
    and "rt_primary_mode tracker' = rt_primary_mode tracker"
    and "rt_handoff_in_progress tracker' = rt_handoff_in_progress tracker"
    and "rt_relocated tracker' = rt_relocated tracker"
    and "rt_applied_cluster_state_version tracker' = rt_applied_cluster_state_version tracker"
    and "rt_tracked tracker' = insert allocation_id (rt_tracked tracker)"
  using assms by (auto simp: initiate_tracking_def split: if_splits)

text \<open>
  In-sync and pending copies are tracked, a pending copy is not in-sync, and
  copies are pending only in primary mode outside a handoff
  (\<^verbatim>\<open>ReplicationTracker.invariant\<close>, \<^verbatim>\<open>ReplicationTracker.java:822-827, 867-879\<close>;
  \<^verbatim>\<open>markAllocationIdAsInSync\<close> asserts that a copy it makes pending is tracked,
  \<^verbatim>\<open>:1260\<close>).
\<close>

definition tracker_tracking_ok :: "replication_tracker \<Rightarrow> bool" where
  "tracker_tracking_ok tracker \<longleftrightarrow>
     rt_in_sync tracker \<subseteq> rt_tracked tracker
     \<and> rt_pending_in_sync tracker \<subseteq> rt_tracked tracker
     \<and> rt_pending_in_sync tracker \<inter> rt_in_sync tracker = {}
     \<and> (rt_pending_in_sync tracker \<noteq> {} \<longrightarrow>
          rt_primary_mode tracker \<and> \<not> rt_handoff_in_progress tracker)"

lemma initial_tracker_tracking_ok:
  "tracker_tracking_ok (replication_tracker_initial gcp)"
  by (simp add: tracker_tracking_ok_def replication_tracker_initial_def)

lemma tracker_tracking_ok_advance_iff [simp]:
  "tracker_tracking_ok (advance_global_checkpoint tracker) \<longleftrightarrow> tracker_tracking_ok tracker"
  by (simp add: tracker_tracking_ok_def advance_global_checkpoint_def)

lemma tracker_tracking_ok_update_lcp_iff [simp]:
  "tracker_tracking_ok (update_local_checkpoint allocation_id local_checkpoint tracker) \<longleftrightarrow>
     tracker_tracking_ok tracker"
  by (simp add: tracker_tracking_ok_def update_local_checkpoint_def)

lemma initiate_tracking_preserves_tracking_ok:
  assumes "tracker_tracking_ok tracker"
    and "initiate_tracking allocation_id tracker = Some tracker'"
  shows "tracker_tracking_ok tracker'"
  using assms by (auto simp: tracker_tracking_ok_def initiate_tracking_def split: if_splits)

lemma begin_mark_preserves_tracking_ok:
  assumes ok: "tracker_tracking_ok tracker"
    and step: "begin_mark_allocation_in_sync allocation_id local_checkpoint tracker =
                 Some (tracker', waiting)"
  shows "tracker_tracking_ok tracker'"
proof -
  from step have
    mut: "may_mutate_primary_checkpoints tracker"
    and tr: "allocation_id \<in> rt_tracked tracker"
    and np: "allocation_id \<notin> rt_pending_in_sync tracker"
    and not_bad: "\<not> (allocation_id \<in> rt_in_sync tracker
                       \<and> local_checkpoint < rt_global_checkpoint tracker)"
    by (auto simp: begin_mark_allocation_in_sync_def split: if_splits)
  from mut have prim: "rt_primary_mode tracker" and nh: "\<not> rt_handoff_in_progress tracker"
    by (simp_all add: may_mutate_primary_checkpoints_def)
  show ?thesis
  proof (cases "rt_global_checkpoint tracker \<le> local_checkpoint")
    case True
    with step have "tracker' =
        advance_global_checkpoint
          (add_in_sync allocation_id
             (update_local_checkpoint allocation_id local_checkpoint tracker))"
      by (auto simp: begin_mark_allocation_in_sync_def update_local_checkpoint_def Let_def
               split: if_splits)
    with ok tr show ?thesis
      by (auto simp: tracker_tracking_ok_def add_in_sync_def clear_pending_in_sync_def
                     update_local_checkpoint_def advance_global_checkpoint_def)
  next
    case False
    with not_bad have nis: "allocation_id \<notin> rt_in_sync tracker" by auto
    from False step have "tracker' =
        mark_pending_in_sync allocation_id
          (update_local_checkpoint allocation_id local_checkpoint tracker)"
      by (auto simp: begin_mark_allocation_in_sync_def update_local_checkpoint_def Let_def
               split: if_splits)
    with ok tr nis prim nh show ?thesis
      by (auto simp: tracker_tracking_ok_def mark_pending_in_sync_def
                     update_local_checkpoint_def)
  qed
qed

lemma notify_preserves_tracking_ok:
  assumes ok: "tracker_tracking_ok tracker"
    and step: "update_local_checkpoint_may_notify allocation_id local_checkpoint tracker =
                 Some tracker'"
  shows "tracker_tracking_ok tracker'"
proof (cases "allocation_id \<in> rt_pending_in_sync tracker
              \<and> rt_global_checkpoint tracker \<le> local_checkpoint")
  case True
  with ok have tr: "allocation_id \<in> rt_tracked tracker"
    by (auto simp: tracker_tracking_ok_def)
  from True step have "tracker' =
      advance_global_checkpoint
        (add_in_sync allocation_id
           (clear_pending_in_sync allocation_id
              (update_local_checkpoint allocation_id local_checkpoint tracker)))"
    by (auto simp: update_local_checkpoint_may_notify_def update_local_checkpoint_def Let_def
             split: if_splits)
  with ok tr show ?thesis
    by (auto simp: tracker_tracking_ok_def add_in_sync_def clear_pending_in_sync_def
                   update_local_checkpoint_def advance_global_checkpoint_def)
next
  case False
  with step have "tracker' = update_local_checkpoint allocation_id local_checkpoint tracker
                  \<or> tracker' = advance_global_checkpoint
                                (update_local_checkpoint allocation_id local_checkpoint tracker)"
    by (auto simp: update_local_checkpoint_may_notify_def update_local_checkpoint_def Let_def
             split: if_splits)
  with ok show ?thesis by auto
qed

lemma interrupt_preserves_tracking_ok:
  assumes "tracker_tracking_ok tracker"
  shows "tracker_tracking_ok (interrupt_pending_in_sync_wait allocation_id tracker)"
  using assms
  by (auto simp: tracker_tracking_ok_def interrupt_pending_in_sync_wait_def
                 clear_pending_in_sync_def advance_global_checkpoint_def)

lemma activate_primary_preserves_tracking_ok:
  assumes ok: "tracker_tracking_ok tracker"
    and step: "activate_primary_mode primary_aid local_checkpoint tracker = Some tracker'"
  shows "tracker_tracking_ok tracker'"
proof -
  from step have np: "\<not> rt_primary_mode tracker"
    by (auto simp: activate_primary_mode_def split: if_splits)
  with ok have pend: "rt_pending_in_sync tracker = {}"
    by (auto simp: tracker_tracking_ok_def)
  from step have "tracker' =
      advance_global_checkpoint
        (update_local_checkpoint primary_aid local_checkpoint
           (add_in_sync primary_aid
              (tracker\<lparr>rt_primary_mode := True,
                       rt_tracked := insert primary_aid (rt_tracked tracker)\<rparr>)))"
    by (auto simp: activate_primary_mode_def split: if_splits)
  with ok pend show ?thesis
    by (auto simp: tracker_tracking_ok_def add_in_sync_def clear_pending_in_sync_def
                   update_local_checkpoint_def advance_global_checkpoint_def)
qed

lemma remove_in_sync_preserves_tracking_ok:
  assumes "tracker_tracking_ok tracker"
  shows "tracker_tracking_ok (remove_in_sync allocation_id tracker)"
  using assms by (auto simp: tracker_tracking_ok_def remove_in_sync_def)

lemma update_from_master_preserves_tracking_ok:
  assumes ok: "tracker_tracking_ok tracker"
    and step: "update_from_master version in_sync_ids initializing_ids tracker =
                 Some tracker'"
  shows "tracker_tracking_ok tracker'"
proof (cases "version \<le> rt_applied_cluster_state_version tracker")
  case True
  with step ok show ?thesis by (simp add: update_from_master_def)
next
  case False
  obtain t1 removed where
    rm: "remove_unknown_allocations (in_sync_ids \<union> initializing_ids) tracker = (t1, removed)"
    by (cases "remove_unknown_allocations (in_sync_ids \<union> initializing_ids) tracker") auto
  have t1: "rt_in_sync t1 \<subseteq> rt_in_sync tracker"
    "rt_tracked t1 = rt_tracked tracker - (known_allocation_ids tracker - (in_sync_ids \<union> initializing_ids))"
    "rt_in_sync t1 = rt_in_sync tracker - (known_allocation_ids tracker - (in_sync_ids \<union> initializing_ids))"
    "rt_pending_in_sync t1 = rt_pending_in_sync tracker - (known_allocation_ids tracker - (in_sync_ids \<union> initializing_ids))"
    "rt_primary_mode t1 = rt_primary_mode tracker"
    "rt_handoff_in_progress t1 = rt_handoff_in_progress tracker"
    using rm by (auto simp: remove_unknown_allocations_def Let_def)
  have ok1: "tracker_tracking_ok t1"
    using ok t1 by (auto simp: tracker_tracking_ok_def)
  show ?thesis
  proof (cases "rt_primary_mode tracker")
    case True
    let ?t3 = "(add_initializing_ids_primary initializing_ids t1)
                 \<lparr>rt_applied_cluster_state_version := version\<rparr>"
    have ok3: "tracker_tracking_ok ?t3"
      using ok1 by (simp add: tracker_tracking_ok_def add_initializing_ids_primary_def)
    from True step False rm t1 have
      "tracker' = (if removed then advance_global_checkpoint ?t3 else ?t3)"
      by (auto simp: update_from_master_def Let_def add_initializing_ids_primary_def
               split: if_splits)
    with ok3 show ?thesis by (cases removed) simp_all
  next
    case not_prim: False
    with ok have "rt_pending_in_sync tracker = {}"
      by (auto simp: tracker_tracking_ok_def)
    with t1 have pend1: "rt_pending_in_sync t1 = {}" by simp
    from step False rm t1 not_prim have "tracker' =
        t1\<lparr>rt_in_sync := in_sync_ids, rt_tracked := in_sync_ids,
           rt_local_checkpoints :=
             (\<lambda>allocation_id.
                if allocation_id \<in> in_sync_ids \<union> initializing_ids then Some unassigned_seq_no
                else None),
           rt_applied_cluster_state_version := version\<rparr>"
      by (auto simp: update_from_master_def Let_def split: if_splits)
    with pend1 show ?thesis by (simp add: tracker_tracking_ok_def)
  qed
qed

lemma tracker_as_replica_tracking_ok:
  "tracker_tracking_ok (tracker_as_replica gcp tracker)"
  by (simp add: tracker_tracking_ok_def)

lemma activate_with_primary_context_tracking_ok:
  assumes "tracker_tracking_ok tracker"
  shows "tracker_tracking_ok (activate_with_primary_context tracker)"
  using assms by (simp add: tracker_tracking_ok_def)

lemma start_handoff_preserves_tracking_ok:
  assumes "tracker_tracking_ok tracker"
    and "start_relocation_handoff tracker = Some tracker'"
  shows "tracker_tracking_ok tracker'"
  using assms
  by (auto simp: tracker_tracking_ok_def start_relocation_handoff_def split: if_splits)

lemma abort_handoff_preserves_tracking_ok:
  assumes "tracker_tracking_ok tracker"
    and "abort_relocation_handoff tracker = Some tracker'"
  shows "tracker_tracking_ok tracker'"
  using assms
  by (auto simp: tracker_tracking_ok_def abort_relocation_handoff_def split: if_splits)

lemma initiate_tracking_in_sync:
  assumes "initiate_tracking allocation_id tracker = Some tracker'"
  shows "rt_in_sync tracker' = rt_in_sync tracker"
  using initiate_tracking_keeps(1)[OF assms] .

text \<open>
  Which copies each operation can add to the in-sync, pending and known sets.
  Only the primary's activation, a pending copy catching up, a mark-in-sync
  request and a replica's cluster-state application add in-sync copies.
\<close>

lemma activate_primary_sets:
  assumes "activate_primary_mode primary_aid local_checkpoint tracker = Some tracker'"
  shows "rt_in_sync tracker' \<subseteq> insert primary_aid (rt_in_sync tracker)"
    and "rt_pending_in_sync tracker' \<subseteq> rt_pending_in_sync tracker"
    and "known_allocation_ids tracker' \<subseteq> insert primary_aid (known_allocation_ids tracker)"
  using assms
  by (auto simp: activate_primary_mode_def advance_global_checkpoint_def
                 update_local_checkpoint_def add_in_sync_def clear_pending_in_sync_def
                 known_allocation_ids_def split: if_splits)

lemma notify_sets:
  assumes "update_local_checkpoint_may_notify allocation_id local_checkpoint tracker =
             Some tracker'"
  shows "rt_local_checkpoints tracker allocation_id \<noteq> None"
    and "rt_in_sync tracker' \<subseteq>
           rt_in_sync tracker \<union> (rt_pending_in_sync tracker \<inter> {allocation_id})"
    and "rt_pending_in_sync tracker' \<subseteq> rt_pending_in_sync tracker"
    and "known_allocation_ids tracker' \<subseteq> known_allocation_ids tracker"
  using assms
  by (auto simp: update_local_checkpoint_may_notify_def advance_global_checkpoint_def
                 update_local_checkpoint_def add_in_sync_def clear_pending_in_sync_def
                 known_allocation_ids_def Let_def split: if_splits)

lemma begin_mark_sets:
  assumes "begin_mark_allocation_in_sync allocation_id local_checkpoint tracker =
             Some (tracker', waiting)"
  shows "rt_local_checkpoints tracker allocation_id \<noteq> None"
    and "rt_in_sync tracker' \<subseteq> insert allocation_id (rt_in_sync tracker)"
    and "rt_pending_in_sync tracker' \<subseteq> insert allocation_id (rt_pending_in_sync tracker)"
    and "known_allocation_ids tracker' \<subseteq> known_allocation_ids tracker"
  using assms
  by (auto simp: begin_mark_allocation_in_sync_def advance_global_checkpoint_def
                 update_local_checkpoint_def add_in_sync_def clear_pending_in_sync_def
                 mark_pending_in_sync_def known_allocation_ids_def Let_def
           split: if_splits)

lemma interrupt_sets:
  "rt_in_sync (interrupt_pending_in_sync_wait allocation_id tracker) = rt_in_sync tracker"
  "rt_pending_in_sync (interrupt_pending_in_sync_wait allocation_id tracker) \<subseteq>
     rt_pending_in_sync tracker"
  "known_allocation_ids (interrupt_pending_in_sync_wait allocation_id tracker) \<subseteq>
     known_allocation_ids tracker"
  by (auto simp: interrupt_pending_in_sync_wait_def advance_global_checkpoint_def
                 clear_pending_in_sync_def known_allocation_ids_def)

lemma remove_in_sync_sets:
  "rt_in_sync (remove_in_sync allocation_id tracker) \<subseteq> rt_in_sync tracker"
  "rt_pending_in_sync (remove_in_sync allocation_id tracker) \<subseteq> rt_pending_in_sync tracker"
  "known_allocation_ids (remove_in_sync allocation_id tracker) \<subseteq> known_allocation_ids tracker"
  by (auto simp: remove_in_sync_def known_allocation_ids_def)

lemma initiate_tracking_sets:
  assumes "initiate_tracking allocation_id tracker = Some tracker'"
  shows "rt_in_sync tracker' = rt_in_sync tracker"
    and "rt_pending_in_sync tracker' = rt_pending_in_sync tracker"
    and "known_allocation_ids tracker' = known_allocation_ids tracker"
  using assms
  by (auto simp: initiate_tracking_def known_allocation_ids_def split: if_splits)

lemma tracker_as_replica_sets:
  "known_allocation_ids (tracker_as_replica gcp tracker) \<subseteq> known_allocation_ids tracker"
  by (auto simp: tracker_as_replica_def known_allocation_ids_def)

lemma activate_with_primary_context_sets [simp]:
  "known_allocation_ids (activate_with_primary_context tracker) = known_allocation_ids tracker"
  by (simp add: known_allocation_ids_def)

lemma handoff_sets:
  assumes "start_relocation_handoff tracker = Some tracker'
           \<or> abort_relocation_handoff tracker = Some tracker'"
  shows "rt_in_sync tracker' = rt_in_sync tracker"
    and "rt_pending_in_sync tracker' = rt_pending_in_sync tracker"
    and "known_allocation_ids tracker' = known_allocation_ids tracker"
  using assms
  by (auto simp: start_relocation_handoff_def abort_relocation_handoff_def
                 known_allocation_ids_def split: if_splits)

lemma update_from_master_sets:
  assumes step: "update_from_master version in_sync_ids initializing_ids tracker =
                   Some tracker'"
  shows "rt_in_sync tracker' \<subseteq> rt_in_sync tracker \<union> in_sync_ids"
    and "rt_pending_in_sync tracker' \<subseteq> rt_pending_in_sync tracker"
    and "known_allocation_ids tracker' \<subseteq>
           known_allocation_ids tracker \<union> in_sync_ids \<union> initializing_ids"
proof -
  have "rt_in_sync tracker' \<subseteq> rt_in_sync tracker \<union> in_sync_ids
        \<and> rt_pending_in_sync tracker' \<subseteq> rt_pending_in_sync tracker
        \<and> known_allocation_ids tracker' \<subseteq>
            known_allocation_ids tracker \<union> in_sync_ids \<union> initializing_ids"
  proof (cases "version \<le> rt_applied_cluster_state_version tracker")
    case True
    with step show ?thesis by (auto simp: update_from_master_def)
  next
    case False
    obtain t1 removed where
      rm: "remove_unknown_allocations (in_sync_ids \<union> initializing_ids) tracker = (t1, removed)"
      by (cases "remove_unknown_allocations (in_sync_ids \<union> initializing_ids) tracker") auto
    have t1: "rt_in_sync t1 \<subseteq> rt_in_sync tracker"
      "rt_tracked t1 \<subseteq> rt_tracked tracker"
      "rt_pending_in_sync t1 \<subseteq> rt_pending_in_sync tracker"
      "dom (rt_local_checkpoints t1) \<subseteq> dom (rt_local_checkpoints tracker)"
      "rt_primary_mode t1 = rt_primary_mode tracker"
      using rm by (auto simp: remove_unknown_allocations_def Let_def split: if_splits)
    show ?thesis
    proof (cases "rt_primary_mode tracker")
      case True
      let ?t3 = "(add_initializing_ids_primary initializing_ids t1)
                   \<lparr>rt_applied_cluster_state_version := version\<rparr>"
      from True step False rm t1 have
        eq: "tracker' = (if removed then advance_global_checkpoint ?t3 else ?t3)"
        by (auto simp: update_from_master_def Let_def add_initializing_ids_primary_def
                 split: if_splits)
      have "dom (rt_local_checkpoints ?t3) \<subseteq>
              dom (rt_local_checkpoints t1) \<union> initializing_ids"
        by (auto simp: add_initializing_ids_primary_def split: if_splits)
      with t1 have "rt_in_sync ?t3 \<subseteq> rt_in_sync tracker \<union> in_sync_ids
          \<and> rt_pending_in_sync ?t3 \<subseteq> rt_pending_in_sync tracker
          \<and> known_allocation_ids ?t3 \<subseteq>
              known_allocation_ids tracker \<union> in_sync_ids \<union> initializing_ids"
        by (auto simp: known_allocation_ids_def add_initializing_ids_primary_def dom_def)
      with eq show ?thesis
        by (cases removed) (simp_all add: advance_global_checkpoint_def known_allocation_ids_def)
    next
      case not_prim: False
      from step False rm t1 not_prim have "tracker' =
          t1\<lparr>rt_in_sync := in_sync_ids, rt_tracked := in_sync_ids,
             rt_local_checkpoints :=
               (\<lambda>allocation_id.
                  if allocation_id \<in> in_sync_ids \<union> initializing_ids then Some unassigned_seq_no
                  else None),
             rt_applied_cluster_state_version := version\<rparr>"
        by (auto simp: update_from_master_def Let_def split: if_splits)
      with t1 show ?thesis
        by (auto simp: known_allocation_ids_def split: if_splits)
    qed
  qed
  then show "rt_in_sync tracker' \<subseteq> rt_in_sync tracker \<union> in_sync_ids"
    and "rt_pending_in_sync tracker' \<subseteq> rt_pending_in_sync tracker"
    and "known_allocation_ids tracker' \<subseteq>
           known_allocation_ids tracker \<union> in_sync_ids \<union> initializing_ids"
    by simp_all
qed

end
