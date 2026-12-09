theory Replication_Tracker
  imports Identifiers
begin

section \<open>Replication tracker\<close>

text \<open>
  Abstract \<^verbatim>\<open>ReplicationTracker\<close> (pin \<^verbatim>\<open>index/seqno/ReplicationTracker.java\<close>):
  global checkpoint is at most the minimum in-sync local checkpoint;
  \<open>pendingInSync\<close> blocks GCP advances.
\<close>

type_synonym allocation_local_checkpoint = "allocation_id \<rightharpoonup> seq_no"

record replication_tracker =
  rt_in_sync :: "allocation_id set"
  rt_local_checkpoints :: allocation_local_checkpoint
  rt_global_checkpoint :: seq_no
  rt_pending_in_sync :: "allocation_id set"

definition replication_tracker_initial :: "seq_no \<Rightarrow> replication_tracker" where
  "replication_tracker_initial initial_gcp =
     \<lparr>
       rt_in_sync           = {},
       rt_local_checkpoints = Map.empty,
       rt_global_checkpoint = initial_gcp,
       rt_pending_in_sync   = {}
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

definition replication_tracker_well_formed :: "replication_tracker \<Rightarrow> bool" where
  "replication_tracker_well_formed tracker \<longleftrightarrow>
     rt_pending_in_sync tracker \<inter> rt_in_sync tracker = {}
     \<and> (\<forall>allocation_id \<in> rt_in_sync tracker.
          \<exists>cp. rt_local_checkpoints tracker allocation_id = Some cp)
     \<and> (case min_in_sync_local_checkpoint tracker of
          None \<Rightarrow> True
        | Some min_cp \<Rightarrow> rt_global_checkpoint tracker \<le> min_cp)"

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

end
