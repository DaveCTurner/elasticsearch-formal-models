theory Local_Checkpoint_Tracker
  imports Identifiers
begin

section \<open>Local checkpoint tracker\<close>

text \<open>
  Abstract \<^verbatim>\<open>LocalCheckpointTracker\<close>: processed and persisted local checkpoints
  and the maximum sequence number. Characterizing properties: contiguous
  processed prefix (represented by a single checkpoint), monotone advances,
  persisted \<le> processed.
\<close>

record local_checkpoint_tracker =
  lcp_max_seq_no :: seq_no
  lcp_processed_checkpoint :: seq_no
  lcp_persisted_checkpoint :: seq_no

definition lcp_initial :: local_checkpoint_tracker where
  "lcp_initial =
     \<lparr>lcp_max_seq_no = no_ops_performed,
      lcp_processed_checkpoint = no_ops_performed,
      lcp_persisted_checkpoint = no_ops_performed\<rparr>"

definition lcp_well_formed :: "local_checkpoint_tracker \<Rightarrow> bool" where
  "lcp_well_formed tracker \<longleftrightarrow>
     lcp_persisted_checkpoint tracker \<le> lcp_processed_checkpoint tracker
     \<and> lcp_processed_checkpoint tracker \<le> lcp_max_seq_no tracker"

definition lcp_generate_seq_no :: "local_checkpoint_tracker \<Rightarrow> seq_no \<times> local_checkpoint_tracker" where
  "lcp_generate_seq_no tracker =
     (let next = lcp_max_seq_no tracker + 1
      in (next, tracker\<lparr>lcp_max_seq_no := next\<rparr>))"

definition lcp_mark_processed :: "seq_no \<Rightarrow> local_checkpoint_tracker \<Rightarrow> local_checkpoint_tracker" where
  "lcp_mark_processed seq_no tracker =
     (if seq_no = lcp_processed_checkpoint tracker + 1
         \<and> seq_no \<le> lcp_max_seq_no tracker
      then tracker\<lparr>lcp_processed_checkpoint := seq_no\<rparr>
      else tracker)"

definition lcp_mark_persisted :: "seq_no \<Rightarrow> local_checkpoint_tracker \<Rightarrow> local_checkpoint_tracker" where
  "lcp_mark_persisted seq_no tracker =
     (if seq_no \<le> lcp_processed_checkpoint tracker
         \<and> lcp_persisted_checkpoint tracker < seq_no
      then tracker\<lparr>lcp_persisted_checkpoint := seq_no\<rparr>
      else tracker)"

lemma lcp_initial_well_formed: "lcp_well_formed lcp_initial"
  by (simp add: lcp_well_formed_def lcp_initial_def no_ops_performed_def)

lemma lcp_generate_increases_max:
  assumes "lcp_well_formed tracker"
  shows "lcp_max_seq_no (snd (lcp_generate_seq_no tracker)) = lcp_max_seq_no tracker + 1"
    and "lcp_well_formed (snd (lcp_generate_seq_no tracker))"
  using assms by (simp_all add: lcp_generate_seq_no_def lcp_well_formed_def Let_def)

lemma lcp_mark_processed_monotone:
  assumes "lcp_well_formed tracker"
  shows "lcp_processed_checkpoint (lcp_mark_processed seq_no tracker)
           \<ge> lcp_processed_checkpoint tracker"
    and "lcp_well_formed (lcp_mark_processed seq_no tracker)"
  using assms by (auto simp: lcp_mark_processed_def lcp_well_formed_def)

lemma lcp_mark_persisted_le_processed:
  assumes "lcp_well_formed tracker"
  shows "lcp_persisted_checkpoint (lcp_mark_persisted seq_no tracker)
           \<le> lcp_processed_checkpoint (lcp_mark_persisted seq_no tracker)"
    and "lcp_well_formed (lcp_mark_persisted seq_no tracker)"
  using assms by (auto simp: lcp_mark_persisted_def lcp_well_formed_def)

lemma lcp_persisted_le_processed:
  "lcp_well_formed tracker \<Longrightarrow>
     lcp_persisted_checkpoint tracker \<le> lcp_processed_checkpoint tracker"
  by (simp add: lcp_well_formed_def)

end
