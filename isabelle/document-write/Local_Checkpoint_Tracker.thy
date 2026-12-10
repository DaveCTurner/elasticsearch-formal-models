theory Local_Checkpoint_Tracker
  imports Identifiers
begin

section \<open>Local checkpoint tracker\<close>

text \<open>
  Abstract \<^verbatim>\<open>LocalCheckpointTracker\<close> (M52): processed / persisted checkpoints,
  max seqno, and a pending set for out-of-order processed marks (Java
  \<^verbatim>\<open>processedSeqNo\<close> bitsets). Checkpoint advances across a contiguous prefix;
  \<^verbatim>\<open>hasProcessed\<close> is true if \<open>seq ≤ checkpoint\<close> or the seq is pending.
\<close>

record local_checkpoint_tracker =
  lcp_max_seq_no :: seq_no
  lcp_processed_checkpoint :: seq_no
  lcp_persisted_checkpoint :: seq_no
  lcp_processed_pending :: "seq_no set"

definition lcp_initial :: local_checkpoint_tracker where
  "lcp_initial =
     \<lparr>
       lcp_max_seq_no           = no_ops_performed,
       lcp_processed_checkpoint = no_ops_performed,
       lcp_persisted_checkpoint = no_ops_performed,
       lcp_processed_pending    = {}
     \<rparr>"

definition lcp_well_formed :: "local_checkpoint_tracker \<Rightarrow> bool" where
  "lcp_well_formed tracker \<longleftrightarrow>
     lcp_persisted_checkpoint tracker ≤ lcp_processed_checkpoint tracker
     ∧ lcp_processed_checkpoint tracker ≤ lcp_max_seq_no tracker
     ∧ finite (lcp_processed_pending tracker)
     ∧ (∀s ∈ lcp_processed_pending tracker. lcp_processed_checkpoint tracker < s ∧ s ≤ lcp_max_seq_no tracker)"

definition lcp_generate_seq_no :: "local_checkpoint_tracker \<Rightarrow> seq_no × local_checkpoint_tracker" where
  "lcp_generate_seq_no tracker =
     (let next = lcp_max_seq_no tracker + 1
      in (next, tracker\<lparr>lcp_max_seq_no := next\<rparr>))"

text \<open>
  Advance the processed checkpoint while \<open>cp+1\<close> is pending, removing each
  advanced seq from the pending set (Java \<^verbatim>\<open>updateCheckpoint\<close>). Fuel is
  \<open>card pending\<close> so recursion is on \<open>nat\<close> (avoids \<^theory_text>\<open>function\<close> simp loops).
\<close>

fun advance_processed_checkpoint_n ::
  "nat \<Rightarrow> seq_no \<Rightarrow> seq_no set \<Rightarrow> seq_no × seq_no set"
  where
  "advance_processed_checkpoint_n 0 cp pending = (cp, pending)"
| "advance_processed_checkpoint_n (Suc n) cp pending =
     (if (cp + 1) ∈ pending
      then advance_processed_checkpoint_n n (cp + 1) (pending - {cp + 1})
      else (cp, pending))"

definition advance_processed_checkpoint ::
  "seq_no \<Rightarrow> seq_no set \<Rightarrow> seq_no × seq_no set"
  where
  "advance_processed_checkpoint cp pending
   = advance_processed_checkpoint_n (card pending) cp pending"

definition lcp_has_processed :: "local_checkpoint_tracker \<Rightarrow> seq_no \<Rightarrow> bool" where
  "lcp_has_processed tracker seq_no \<longleftrightarrow>
     seq_no ≤ lcp_processed_checkpoint tracker
     ∨ seq_no ∈ lcp_processed_pending tracker"

definition lcp_mark_processed :: "seq_no \<Rightarrow> local_checkpoint_tracker \<Rightarrow> local_checkpoint_tracker" where
  "lcp_mark_processed seq_no tracker =
     (let max' = max (lcp_max_seq_no tracker) seq_no;
          st1 = tracker\<lparr>lcp_max_seq_no := max'\<rparr>
      in if seq_no ≤ lcp_processed_checkpoint st1 then st1
         else
           (let pending1 = insert seq_no (lcp_processed_pending st1);
                (cp', pending') = advance_processed_checkpoint
                                    (lcp_processed_checkpoint st1) pending1
            in st1\<lparr>lcp_processed_checkpoint := cp', lcp_processed_pending := pending'\<rparr>))"

definition lcp_set_processed_checkpoint ::
  "seq_no \<Rightarrow> local_checkpoint_tracker \<Rightarrow> local_checkpoint_tracker"
  where
  "lcp_set_processed_checkpoint cp tracker =
     tracker\<lparr>
       lcp_processed_checkpoint := cp,
       lcp_processed_pending    := {s ∈ lcp_processed_pending tracker. s > cp},
       lcp_max_seq_no           := max (lcp_max_seq_no tracker) cp
     \<rparr>"

definition lcp_mark_persisted :: "seq_no \<Rightarrow> local_checkpoint_tracker \<Rightarrow> local_checkpoint_tracker" where
  "lcp_mark_persisted seq_no tracker =
     (if seq_no ≤ lcp_processed_checkpoint tracker
         ∧ lcp_persisted_checkpoint tracker < seq_no
      then tracker\<lparr>lcp_persisted_checkpoint := seq_no\<rparr>
      else tracker)"

lemma advance_n_monotone:
  "fst (advance_processed_checkpoint_n n cp pending) ≥ cp"
proof (induction n arbitrary: cp pending)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "(cp + 1) ∈ pending")
    case True
    have
      "cp + 1 ≤ fst (advance_processed_checkpoint_n n (cp + 1) (pending - {cp + 1}))"
      by (rule Suc.IH)
    with True show ?thesis by simp
  next
    case False
    then show ?thesis by simp
  qed
qed

lemma advance_n_pending_le:
  "snd (advance_processed_checkpoint_n n cp pending) ⊆ pending"
  by (induction n arbitrary: cp pending) auto

lemma advance_n_removes_only_absorbed:
  assumes "s ∈ pending"
    and "s ∉ snd (advance_processed_checkpoint_n n cp pending)"
  shows "s ≤ fst (advance_processed_checkpoint_n n cp pending)"
  using assms
proof (induction n arbitrary: cp pending)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "(cp + 1) ∈ pending")
    case True
    with Suc.prems have
      "s ∈ pending - {cp + 1}
       ∨ s = cp + 1"
      by auto
    then show ?thesis
    proof
      assume "s ∈ pending - {cp + 1}"
      moreover from Suc.prems True
      have "s ∉ snd (advance_processed_checkpoint_n n (cp + 1) (pending - {cp + 1}))"
        by simp
      ultimately have
        "s ≤ fst (advance_processed_checkpoint_n n (cp + 1) (pending - {cp + 1}))"
        by (rule Suc.IH)
      with True show ?thesis by simp
    next
      assume eq: "s = cp + 1"
      have mono:
        "cp + 1 ≤ fst (advance_processed_checkpoint_n n (cp + 1) (pending - {cp + 1}))"
        by (rule advance_n_monotone)
      from eq mono True show ?thesis by simp
    qed
  next
    case False
    with Suc.prems show ?thesis by simp
  qed
qed

lemma advance_processed_checkpoint_monotone:
  "fst (advance_processed_checkpoint cp pending) ≥ cp"
  by (simp add: advance_processed_checkpoint_def advance_n_monotone)

lemma advance_processed_checkpoint_pending_le:
  "snd (advance_processed_checkpoint cp pending) ⊆ pending"
  by (simp add: advance_processed_checkpoint_def advance_n_pending_le)

lemma advance_processed_removes_only_absorbed:
  assumes "s ∈ pending"
    and "s ∉ snd (advance_processed_checkpoint cp pending)"
  shows "s ≤ fst (advance_processed_checkpoint cp pending)"
  using assms
  by (simp add: advance_processed_checkpoint_def advance_n_removes_only_absorbed)

lemma lcp_initial_well_formed: "lcp_well_formed lcp_initial"
  by (simp add: lcp_well_formed_def lcp_initial_def no_ops_performed_def)

lemma lcp_generate_increases_max:
  assumes "lcp_well_formed tracker"
  shows "lcp_max_seq_no (snd (lcp_generate_seq_no tracker)) = lcp_max_seq_no tracker + 1"
    and "lcp_well_formed (snd (lcp_generate_seq_no tracker))"
  using assms by (auto simp: lcp_generate_seq_no_def lcp_well_formed_def Let_def)

lemma lcp_has_processed_at_or_below_checkpoint:
  assumes "seq_no ≤ lcp_processed_checkpoint tracker"
  shows "lcp_has_processed tracker seq_no"
  using assms by (simp add: lcp_has_processed_def)

lemma lcp_has_processed_when_pending:
  assumes "seq_no ∈ lcp_processed_pending tracker"
  shows "lcp_has_processed tracker seq_no"
  using assms by (simp add: lcp_has_processed_def)

lemma lcp_mark_processed_monotone:
  "lcp_processed_checkpoint (lcp_mark_processed seq_no tracker)
     ≥ lcp_processed_checkpoint tracker"
proof (cases "seq_no ≤ lcp_processed_checkpoint tracker")
  case True
  then show ?thesis by (simp add: lcp_mark_processed_def Let_def)
next
  case False
  let ?adv = "advance_processed_checkpoint
                (lcp_processed_checkpoint tracker)
                (insert seq_no (lcp_processed_pending tracker))"
  have cp:
    "lcp_processed_checkpoint (lcp_mark_processed seq_no tracker) = fst ?adv"
    using False by (simp add: lcp_mark_processed_def Let_def split_beta)
  have "fst ?adv ≥ lcp_processed_checkpoint tracker"
    by (rule advance_processed_checkpoint_monotone)
  with cp show ?thesis by simp
qed

lemma lcp_mark_processed_advances_max:
  "lcp_max_seq_no (lcp_mark_processed seq_no tracker) ≥ lcp_max_seq_no tracker"
proof (cases "seq_no ≤ lcp_processed_checkpoint tracker")
  case True
  then show ?thesis by (simp add: lcp_mark_processed_def Let_def)
next
  case False
  then show ?thesis
    by (simp add: lcp_mark_processed_def Let_def split_beta)
qed

lemma lcp_mark_processed_records_or_below:
  "lcp_has_processed (lcp_mark_processed seq_no tracker) seq_no"
proof (cases "seq_no ≤ lcp_processed_checkpoint tracker")
  case True
  then show ?thesis
    by (simp add: lcp_mark_processed_def lcp_has_processed_def Let_def)
next
  case False
  let ?pending1 = "insert seq_no (lcp_processed_pending tracker)"
  let ?adv = "advance_processed_checkpoint
                (lcp_processed_checkpoint tracker) ?pending1"
  have "seq_no ∈ ?pending1" by simp
  have mem: "seq_no ∈ ?pending1" by simp
  have "seq_no ∈ snd ?adv ∨ seq_no ≤ fst ?adv"
  proof (cases "seq_no ∈ snd ?adv")
    case True
    then show ?thesis by simp
  next
    case False
    with mem show ?thesis
      using advance_processed_removes_only_absorbed[of seq_no ?pending1
              "lcp_processed_checkpoint tracker"]
      by (simp add: advance_processed_checkpoint_def)
  qed
  then show ?thesis
    using False
    by (auto simp: lcp_mark_processed_def lcp_has_processed_def Let_def split_beta)
qed

lemma advance_suc_absorbs_next:
  assumes "(cp + 1) ∈ pending"
  shows "fst (advance_processed_checkpoint_n (Suc n) cp pending) ≥ cp + 1"
proof -
  from assms have
    "advance_processed_checkpoint_n (Suc n) cp pending
     = advance_processed_checkpoint_n n (cp + 1) (pending - {cp + 1})"
    by simp
  moreover have
    "fst (advance_processed_checkpoint_n n (cp + 1) (pending - {cp + 1}))
       ≥ cp + 1"
    by (rule advance_n_monotone)
  ultimately show ?thesis by simp
qed

lemma lcp_mark_processed_consecutive_advances:
  assumes "seq_no = lcp_processed_checkpoint tracker + 1"
    and "finite (lcp_processed_pending tracker)"
  shows "lcp_processed_checkpoint (lcp_mark_processed seq_no tracker) ≥ seq_no"
proof -
  let ?cp = "lcp_processed_checkpoint tracker"
  let ?pending1 = "insert seq_no (lcp_processed_pending tracker)"
  from assms(2) have fin: "finite ?pending1" by simp
  from assms(1) have next_pending: "(?cp + 1) ∈ ?pending1" by simp
  from assms(1) have not_below: "¬ seq_no ≤ ?cp" by simp
  from fin have "0 < card ?pending1"
    by (simp add: card_gt_0_iff)
  then obtain n where n_card: "card ?pending1 = Suc n"
    by (metis gr0_conv_Suc)
  have "fst (advance_processed_checkpoint ?cp ?pending1) ≥ seq_no"
  proof -
    have "advance_processed_checkpoint ?cp ?pending1 =
            advance_processed_checkpoint_n (Suc n) ?cp ?pending1"
      by (simp add: advance_processed_checkpoint_def n_card)
    moreover from next_pending
    have "fst (advance_processed_checkpoint_n (Suc n) ?cp ?pending1) ≥ ?cp + 1"
      by (rule advance_suc_absorbs_next)
    ultimately show ?thesis using assms(1) by simp
  qed
  then show ?thesis
    using not_below
    by (simp add: lcp_mark_processed_def Let_def split_beta)
qed

lemma lcp_mark_out_of_order_pending_until_gap_filled:
  assumes "seq_no > lcp_processed_checkpoint tracker + 1"
  shows "seq_no ∈ lcp_processed_pending (lcp_mark_processed seq_no tracker)
           ∨ seq_no ≤ lcp_processed_checkpoint (lcp_mark_processed seq_no tracker)"
proof -
  let ?cp = "lcp_processed_checkpoint tracker"
  let ?pending1 = "insert seq_no (lcp_processed_pending tracker)"
  let ?adv = "advance_processed_checkpoint ?cp ?pending1"
  from assms have not_below: "¬ seq_no ≤ ?cp" by simp
  have "seq_no ∈ ?pending1" by simp
  then have "seq_no ∈ snd ?adv ∨ seq_no ≤ fst ?adv"
  proof (cases "seq_no ∈ snd ?adv")
    case True
    then show ?thesis by simp
  next
    case False
    with ‹seq_no ∈ ?pending1› show ?thesis
      by (simp add: advance_processed_removes_only_absorbed)
  qed
  then show ?thesis
    using not_below
    by (auto simp: lcp_mark_processed_def Let_def split_beta)
qed

lemma lcp_mark_persisted_le_processed:
  assumes "lcp_well_formed tracker"
  shows "lcp_persisted_checkpoint (lcp_mark_persisted seq_no tracker)
           ≤ lcp_processed_checkpoint (lcp_mark_persisted seq_no tracker)"
    and "lcp_well_formed (lcp_mark_persisted seq_no tracker)"
  using assms by (auto simp add: lcp_mark_persisted_def lcp_well_formed_def)

lemma lcp_persisted_le_processed:
  "lcp_well_formed tracker ⟹
     lcp_persisted_checkpoint tracker ≤ lcp_processed_checkpoint tracker"
  by (simp add: lcp_well_formed_def)

lemma lcp_set_processed_filters_pending:
  "∀s ∈ lcp_processed_pending (lcp_set_processed_checkpoint cp tracker).
      s > cp"
  by (simp add: lcp_set_processed_checkpoint_def)

lemma lcp_has_processed_ignores_max [simp]:
  "lcp_has_processed (tracker\<lparr>lcp_max_seq_no := m\<rparr>) s = lcp_has_processed tracker s"
  by (simp add: lcp_has_processed_def)

lemma lcp_mark_processed_keeps_processed:
  assumes "lcp_has_processed tracker s"
  shows "lcp_has_processed (lcp_mark_processed seq_no tracker) s"
proof (cases "seq_no ≤ lcp_processed_checkpoint tracker")
  case True
  then show ?thesis
    using assms by (simp add: lcp_mark_processed_def lcp_has_processed_def Let_def)
next
  case False
  let ?pending1 = "insert seq_no (lcp_processed_pending tracker)"
  let ?adv = "advance_processed_checkpoint (lcp_processed_checkpoint tracker) ?pending1"
  have cp: "lcp_processed_checkpoint (lcp_mark_processed seq_no tracker) = fst ?adv"
    and pending: "lcp_processed_pending (lcp_mark_processed seq_no tracker) = snd ?adv"
    using False by (simp_all add: lcp_mark_processed_def Let_def split_beta)
  have mono: "lcp_processed_checkpoint tracker ≤ fst ?adv"
    by (rule advance_processed_checkpoint_monotone)
  show ?thesis
  proof (cases "s ≤ lcp_processed_checkpoint tracker")
    case True
    with mono cp show ?thesis by (simp add: lcp_has_processed_def)
  next
    case False
    with assms have mem: "s ∈ ?pending1" by (simp add: lcp_has_processed_def)
    have "s ∈ snd ?adv ∨ s ≤ fst ?adv"
      using advance_processed_removes_only_absorbed[OF mem] by blast
    with cp pending show ?thesis by (auto simp: lcp_has_processed_def)
  qed
qed

end
