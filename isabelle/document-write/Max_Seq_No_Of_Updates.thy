theory Max_Seq_No_Of_Updates
  imports Identifiers Local_Checkpoint_Tracker
begin

section \<open>maxSeqNoOfUpdatesOrDeletes (M50)\<close>

text \<open>
  Faithful fragment of \<^verbatim>\<open>InternalEngine.maxSeqNoOfUpdatesOrDeletes\<close> /
  \<^verbatim>\<open>Engine#getMaxSeqNoOfUpdatesOrDeletes\<close> (pin javadoc I1/I2).

  The marker is the maximum sequence number of an update (index that
  overwrites an existing Lucene doc id) or delete processed by this engine,
  or advanced from the primary via \<^verbatim>\<open>advanceMaxSeqNoOfUpdatesOrDeletes\<close>.

  Replica append-only optimization is sound only when
  \<open>msu ≤ processed_checkpoint\<close> (and the op itself is not yet processed).
  Full replica strategy wiring is M51; this theory owns the clock and gate.
\<close>

type_synonym max_seq_no_of_updates = seq_no

definition msu_initial :: max_seq_no_of_updates where
  "msu_initial = no_ops_performed"

text \<open>
  Java \<^verbatim>\<open>advanceMaxSeqNoOfUpdatesOrDeletes\<close>: accumulate max with the
  incoming marker (rejects unassigned on the Java side; we only advance
  assigned seqnos).
\<close>

definition advance_max_seq_no_of_updates ::
  "seq_no \<Rightarrow> max_seq_no_of_updates \<Rightarrow> max_seq_no_of_updates"
  where
  "advance_max_seq_no_of_updates seq_no msu =
     (if is_assigned_seq_no seq_no then max msu seq_no else msu)"

text \<open>
  Primary advances MSU when the accepted op is an update or delete
  (not a pure append create). Callers decide whether the op is an update;
  this definition is the clock step once that decision is made.
\<close>

definition advance_msu_on_update_or_delete ::
  "seq_no \<Rightarrow> max_seq_no_of_updates \<Rightarrow> max_seq_no_of_updates"
  where
  "advance_msu_on_update_or_delete seq_no msu =
     advance_max_seq_no_of_updates seq_no msu"

text \<open>
  Gate from Engine javadoc: if \<open>MSU ≤ LCP\<close> and \<open>LCP < seqno(O)\<close>, O may use
  optimized \<^verbatim>\<open>addDocument\<close> (append-only). Here we expose the MSU≤LCP half;
  callers still require the op not already processed (M51 / hasBeenProcessedBefore).
\<close>

definition msu_allows_append_only ::
  "max_seq_no_of_updates \<Rightarrow> local_checkpoint_tracker \<Rightarrow> bool"
  where
  "msu_allows_append_only msu tracker \<longleftrightarrow>
     msu ≤ lcp_processed_checkpoint tracker"

definition msu_well_formed :: "max_seq_no_of_updates \<Rightarrow> bool" where
  "msu_well_formed msu \<longleftrightarrow> msu ≥ no_ops_performed"

lemma msu_initial_well_formed:
  "msu_well_formed msu_initial"
  by (simp add: msu_well_formed_def msu_initial_def no_ops_performed_def)

lemma advance_msu_monotone:
  "msu ≤ advance_max_seq_no_of_updates seq_no msu"
  by (simp add: advance_max_seq_no_of_updates_def is_assigned_seq_no_def)

lemma advance_msu_raises_to_seq:
  assumes "is_assigned_seq_no seq_no"
  shows "advance_max_seq_no_of_updates seq_no msu = max msu seq_no"
  using assms by (simp add: advance_max_seq_no_of_updates_def)

lemma advance_msu_ignores_unassigned:
  assumes "¬ is_assigned_seq_no seq_no"
  shows "advance_max_seq_no_of_updates seq_no msu = msu"
  using assms by (simp add: advance_max_seq_no_of_updates_def)

lemma advance_msu_preserves_well_formed:
  assumes "msu_well_formed msu"
  shows "msu_well_formed (advance_max_seq_no_of_updates seq_no msu)"
  using assms
  by (auto simp: msu_well_formed_def advance_max_seq_no_of_updates_def
                 is_assigned_seq_no_def no_ops_performed_def)

lemma advance_on_update_eq_advance:
  "advance_msu_on_update_or_delete seq_no msu =
     advance_max_seq_no_of_updates seq_no msu"
  by (simp add: advance_msu_on_update_or_delete_def)

lemma msu_allows_append_only_when_le_processed:
  assumes "msu ≤ lcp_processed_checkpoint tracker"
  shows "msu_allows_append_only msu tracker"
  using assms by (simp add: msu_allows_append_only_def)

lemma msu_blocks_append_only_when_above_processed:
  assumes "lcp_processed_checkpoint tracker < msu"
  shows "¬ msu_allows_append_only msu tracker"
  using assms by (simp add: msu_allows_append_only_def)

text \<open>
  Once MSU is at most the processed checkpoint, further advances of the
  processed checkpoint (without raising MSU) preserve the append-only gate.
\<close>

lemma msu_allows_append_only_monotone_in_processed:
  assumes "msu_allows_append_only msu tracker"
    and "lcp_processed_checkpoint tracker ≤ lcp_processed_checkpoint tracker'"
  shows "msu_allows_append_only msu tracker'"
  using assms by (simp add: msu_allows_append_only_def)

end
