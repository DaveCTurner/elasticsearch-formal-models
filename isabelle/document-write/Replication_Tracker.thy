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

definition replication_tracker_initial :: "seq_no \<Rightarrow> replication_tracker" where
  "replication_tracker_initial initial_gcp =
     \<lparr>
       rt_in_sync             = {},
       rt_local_checkpoints   = Map.empty,
       rt_global_checkpoint   = initial_gcp,
       rt_pending_in_sync     = {},
       rt_primary_mode        = False,
       rt_handoff_in_progress = False,
       rt_relocated           = False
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

end
