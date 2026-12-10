theory Restart_Durability
  imports System
begin

section \<open>What a restart keeps (M104, FIDELITY_GAPS A6)\<close>

text \<open>
  A restart opens the engine on the store's commit and replays the store's
  translog operations above the commit's local checkpoint (M102). When the
  store is consistent, the replay leaves each document at the operation with
  the highest seqno among the commit and the translog
  (\<open>restart_engine_shows_op\<close>). A store is consistent when its translog has
  one operation per seqno, every Lucene doc has its operation in the
  translog, and every operation at or below the local checkpoint is in
  Lucene or deleted by a later operation in the translog. Java's flush gives
  its commit this property: it syncs the translog, then commits Lucene with
  the processed checkpoint (\<^verbatim>\<open>InternalEngine.java:3158\<close>, \<^verbatim>\<open>:3167\<close>).

  The stores of the copy's own line (\<open>sys_own_stores\<close>) stay consistent:
  only the copy's own primary engine writes them, and its writes, syncs,
  flushes, crashes and restarts keep the engine and its store consistent
  with each other (\<open>system_own_stores_ok\<close>).
\<close>

subsection \<open>Processed seqnos are at most the max seqno\<close>

definition lcp_bounded :: "local_checkpoint_tracker \<Rightarrow> bool" where
  "lcp_bounded lcp \<longleftrightarrow>
     lcp_processed_checkpoint lcp \<le> lcp_max_seq_no lcp
     \<and> (\<forall>s \<in> lcp_processed_pending lcp. s \<le> lcp_max_seq_no lcp)"

lemma lcp_bounded_processed:
  "lcp_bounded lcp \<Longrightarrow> lcp_has_processed lcp s \<Longrightarrow> s \<le> lcp_max_seq_no lcp"
  by (auto simp: lcp_bounded_def lcp_has_processed_def)

lemma advance_n_result:
  "fst (advance_processed_checkpoint_n n cp pending) = cp
   \<or> fst (advance_processed_checkpoint_n n cp pending) \<in> pending"
proof (induction n arbitrary: cp pending)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "cp + 1 \<in> pending")
    case True
    with Suc.IH[of "cp + 1" "pending - {cp + 1}"] show ?thesis by auto
  next
    case False
    then show ?thesis by simp
  qed
qed

lemma advance_n_absorbed:
  assumes "cp < x" and "x \<le> fst (advance_processed_checkpoint_n n cp pending)"
  shows "x \<in> pending"
  using assms
proof (induction n arbitrary: cp pending)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "cp + 1 \<in> pending")
    case nxt: True
    show ?thesis
    proof (cases "x = cp + 1")
      case True
      with nxt show ?thesis by simp
    next
      case False
      with Suc.prems have "cp + 1 < x" by simp
      moreover from Suc.prems nxt
      have "x \<le> fst (advance_processed_checkpoint_n n (cp + 1) (pending - {cp + 1}))"
        by simp
      ultimately have "x \<in> pending - {cp + 1}" by (rule Suc.IH)
      then show ?thesis by simp
    qed
  next
    case False
    with Suc.prems show ?thesis by simp
  qed
qed

lemma lcp_mark_processed_has_processed:
  "lcp_has_processed (lcp_mark_processed s lcp) x \<longleftrightarrow> lcp_has_processed lcp x \<or> x = s"
proof
  assume "lcp_has_processed lcp x \<or> x = s"
  then show "lcp_has_processed (lcp_mark_processed s lcp) x"
    using lcp_mark_processed_keeps_processed lcp_mark_processed_records_or_below by blast
next
  assume h: "lcp_has_processed (lcp_mark_processed s lcp) x"
  show "lcp_has_processed lcp x \<or> x = s"
  proof (cases "s \<le> lcp_processed_checkpoint lcp")
    case True
    with h show ?thesis by (simp add: lcp_mark_processed_def lcp_has_processed_def Let_def)
  next
    case False
    let ?p1 = "insert s (lcp_processed_pending lcp)"
    let ?adv = "advance_processed_checkpoint (lcp_processed_checkpoint lcp) ?p1"
    from h False have "x \<le> fst ?adv \<or> x \<in> snd ?adv"
      by (simp add: lcp_mark_processed_def lcp_has_processed_def Let_def split_beta)
    then show ?thesis
    proof
      assume le: "x \<le> fst ?adv"
      show ?thesis
      proof (cases "x \<le> lcp_processed_checkpoint lcp")
        case True
        then show ?thesis by (simp add: lcp_has_processed_def)
      next
        case False
        then have "lcp_processed_checkpoint lcp < x" by simp
        with le have "x \<in> ?p1"
          using advance_n_absorbed[of "lcp_processed_checkpoint lcp" x "card ?p1" ?p1]
          by (simp add: advance_processed_checkpoint_def)
        then show ?thesis by (auto simp: lcp_has_processed_def)
      qed
    next
      assume "x \<in> snd ?adv"
      then have "x \<in> ?p1" using advance_processed_checkpoint_pending_le by blast
      then show ?thesis by (auto simp: lcp_has_processed_def)
    qed
  qed
qed

lemma lcp_mark_processed_bounded:
  assumes "lcp_bounded lcp"
  shows "lcp_bounded (lcp_mark_processed s lcp)"
proof (cases "s \<le> lcp_processed_checkpoint lcp")
  case True
  with assms show ?thesis
    by (auto simp: lcp_mark_processed_def lcp_bounded_def Let_def)
next
  case False
  let ?m = "max (lcp_max_seq_no lcp) s"
  let ?p1 = "insert s (lcp_processed_pending lcp)"
  let ?adv = "advance_processed_checkpoint (lcp_processed_checkpoint lcp) ?p1"
  have p1: "\<forall>x \<in> ?p1. x \<le> ?m" using assms by (auto simp: lcp_bounded_def)
  have cp: "fst ?adv \<le> ?m"
    using advance_n_result[of "card ?p1" "lcp_processed_checkpoint lcp" ?p1] p1 assms
    by (auto simp: advance_processed_checkpoint_def lcp_bounded_def)
  have pend: "\<forall>x \<in> snd ?adv. x \<le> ?m"
    using advance_processed_checkpoint_pending_le[of "lcp_processed_checkpoint lcp" ?p1] p1
    by blast
  show ?thesis
    using False cp pend
    by (simp add: lcp_mark_processed_def lcp_bounded_def Let_def split_beta)
qed

lemma lcp_mark_persisted_processed [simp]:
  "lcp_has_processed (lcp_mark_persisted s lcp) x = lcp_has_processed lcp x"
  "lcp_bounded (lcp_mark_persisted s lcp) = lcp_bounded lcp"
  "lcp_processed_checkpoint (lcp_mark_persisted s lcp) = lcp_processed_checkpoint lcp"
  by (simp_all add: lcp_mark_persisted_def lcp_has_processed_def lcp_bounded_def)

lemma lcp_raise_max:
  "lcp_has_processed (lcp\<lparr>lcp_max_seq_no := m\<rparr>) x = lcp_has_processed lcp x"
  "lcp_bounded lcp \<Longrightarrow> lcp_max_seq_no lcp \<le> m \<Longrightarrow> lcp_bounded (lcp\<lparr>lcp_max_seq_no := m\<rparr>)"
  by (auto simp: lcp_has_processed_def lcp_bounded_def)

lemma fill_seq_no_gaps_lcp_bounded:
  assumes "lcp_bounded lcp"
  shows "lcp_bounded (fill_seq_no_gaps_lcp lcp)"
  using assms
  by (auto simp: fill_seq_no_gaps_lcp_def lcp_apply_gap_noops_def
                 lcp_set_processed_checkpoint_def lcp_bounded_def lcp_mark_persisted_def)

lemma lcp_bounded_initial: "lcp_bounded lcp_initial"
  by (simp add: lcp_bounded_def lcp_initial_def)

lemma mark_replica_seq_processed_lcp_facts:
  assumes "lcp_bounded (res_lcp e)"
  shows "lcp_has_processed (res_lcp (mark_replica_seq_processed s e)) x
           \<longleftrightarrow> lcp_has_processed (res_lcp e) x \<or> x = s"
    and "lcp_bounded (res_lcp (mark_replica_seq_processed s e))"
    and "lcp_max_seq_no (res_lcp (mark_replica_seq_processed s e)) =
           max (lcp_max_seq_no (res_lcp e)) s"
proof -
  let ?l = "(res_lcp e)\<lparr>lcp_max_seq_no := max (lcp_max_seq_no (res_lcp e)) s\<rparr>"
  have l: "res_lcp (mark_replica_seq_processed s e) = lcp_mark_processed s ?l"
    by (simp add: mark_replica_seq_processed_def)
  show "lcp_has_processed (res_lcp (mark_replica_seq_processed s e)) x
          \<longleftrightarrow> lcp_has_processed (res_lcp e) x \<or> x = s"
    by (simp add: l lcp_mark_processed_has_processed lcp_raise_max(1))
  show "lcp_bounded (res_lcp (mark_replica_seq_processed s e))"
    using lcp_mark_processed_bounded[OF lcp_raise_max(2)[OF assms]] by (simp add: l)
  show "lcp_max_seq_no (res_lcp (mark_replica_seq_processed s e)) =
          max (lcp_max_seq_no (res_lcp e)) s"
    by (simp add: l lcp_mark_processed_max_seq_no)
qed

subsection \<open>The replay of one operation\<close>

lemma apply_replica_op_store:
  "res_version_map (apply_replica_op op e) =
     (case ro_kind op of
        Replica_index \<Rightarrow>
          lvm_put_index (ro_id op)
            (Index_version (ro_seq_no op) (ro_primary_term op) (ro_doc_version op))
            (res_version_map e)
      | Replica_delete \<Rightarrow>
          lvm_put_delete (ro_id op)
            (Delete_version (ro_seq_no op) (ro_primary_term op) (ro_doc_version op))
            (res_version_map e))"
  "res_lucene (apply_replica_op op e) =
     (case ro_kind op of
        Replica_index \<Rightarrow>
          lucene_index_doc (ro_id op) (ro_content op)
            \<lparr>ldm_seq_no = ro_seq_no op, ldm_primary_term = ro_primary_term op,
             ldm_version = ro_doc_version op\<rparr>
            (res_lucene e)
      | Replica_delete \<Rightarrow> lucene_delete (ro_id op) (res_lucene e))"
  "res_msu (apply_replica_op op e) = res_msu e"
  by (simp_all add: apply_replica_op_def Let_def replica_add_to_translog_def
                    mark_replica_seq_processed_def replica_mark_persisted_from_translog_def
               split: replica_op_kind.splits)

lemma replay_replica_op_lcp_facts:
  assumes orig: "origin_is_from_translog (ro_origin op)" and b: "lcp_bounded (res_lcp e)"
  shows "lcp_has_processed (res_lcp (replay_replica_op op e)) x
           \<longleftrightarrow> lcp_has_processed (res_lcp e) x \<or> x = ro_seq_no op"
    and "lcp_bounded (res_lcp (replay_replica_op op e))"
    and "lcp_max_seq_no (res_lcp e) \<le> lcp_max_seq_no (res_lcp (replay_replica_op op e))"
    and "ro_seq_no op \<le> lcp_max_seq_no (res_lcp (replay_replica_op op e))"
    and "res_msu (replay_replica_op op e) = res_msu e"
proof -
  have pers: "res_lcp (replica_mark_persisted_from_translog op st) =
                lcp_mark_persisted (ro_seq_no op) (res_lcp st)" for st
    using orig by (simp add: replica_mark_persisted_from_translog_def)
  have add: "replica_add_to_translog op st = st" for st
    using orig by (simp add: replica_add_to_translog_def)
  have mp: "res_lcp (apply_replica_op op e) =
              lcp_mark_persisted (ro_seq_no op) (res_lcp (mark_replica_seq_processed (ro_seq_no op) e))"
    by (simp add: apply_replica_op_lcp pers)
  have "(lcp_has_processed (res_lcp (replay_replica_op op e)) x
           \<longleftrightarrow> lcp_has_processed (res_lcp e) x \<or> x = ro_seq_no op)
        \<and> lcp_bounded (res_lcp (replay_replica_op op e))
        \<and> lcp_max_seq_no (res_lcp e) \<le> lcp_max_seq_no (res_lcp (replay_replica_op op e))
        \<and> ro_seq_no op \<le> lcp_max_seq_no (res_lcp (replay_replica_op op e))
        \<and> res_msu (replay_replica_op op e) = res_msu e"
  proof (cases "replay_outcome e op")
    case Replica_skip_processed
    then have pr: "lcp_has_processed (res_lcp e) (ro_seq_no op)" by (rule replay_outcome_skip)
    have l: "res_lcp (replay_replica_op op e) = lcp_mark_persisted (ro_seq_no op) (res_lcp e)"
      using Replica_skip_processed by (simp add: replay_replica_op_def pers add)
    show ?thesis
      using l pr b lcp_bounded_processed[OF b pr] Replica_skip_processed
      by (auto simp: replay_replica_op_def add)
  next
    case Replica_stale
    have l: "res_lcp (replay_replica_op op e) =
               lcp_mark_persisted (ro_seq_no op) (res_lcp (mark_replica_seq_processed (ro_seq_no op) e))"
      using Replica_stale by (simp add: replay_replica_op_def pers add)
    show ?thesis
      using l mark_replica_seq_processed_lcp_facts[OF b, of "ro_seq_no op"] Replica_stale
      by (auto simp: replay_replica_op_def add)
  next
    case Replica_apply
    have l: "res_lcp (replay_replica_op op e) =
               lcp_mark_persisted (ro_seq_no op) (res_lcp (mark_replica_seq_processed (ro_seq_no op) e))"
      using Replica_apply by (simp add: replay_replica_op_def mp)
    show ?thesis
      using l mark_replica_seq_processed_lcp_facts[OF b, of "ro_seq_no op"] Replica_apply
      by (auto simp: replay_replica_op_def apply_replica_op_store)
  qed
  then show "lcp_has_processed (res_lcp (replay_replica_op op e)) x
               \<longleftrightarrow> lcp_has_processed (res_lcp e) x \<or> x = ro_seq_no op"
    and "lcp_bounded (res_lcp (replay_replica_op op e))"
    and "lcp_max_seq_no (res_lcp e) \<le> lcp_max_seq_no (res_lcp (replay_replica_op op e))"
    and "ro_seq_no op \<le> lcp_max_seq_no (res_lcp (replay_replica_op op e))"
    and "res_msu (replay_replica_op op e) = res_msu e"
    by blast+
qed

lemma replay_translog_op_lcp_facts:
  assumes b: "lcp_bounded (res_lcp e)"
  shows "lcp_has_processed (res_lcp (replay_translog_op tlop e)) x
           \<longleftrightarrow> lcp_has_processed (res_lcp e) x \<or> x = translog_op_seq_no tlop"
    and "lcp_bounded (res_lcp (replay_translog_op tlop e))"
    and "lcp_max_seq_no (res_lcp e) \<le> lcp_max_seq_no (res_lcp (replay_translog_op tlop e))"
    and "translog_op_seq_no tlop \<le> lcp_max_seq_no (res_lcp (replay_translog_op tlop e))"
    and "res_msu (replay_translog_op tlop e) = res_msu e"
proof -
  have "(lcp_has_processed (res_lcp (replay_translog_op tlop e)) x
           \<longleftrightarrow> lcp_has_processed (res_lcp e) x \<or> x = translog_op_seq_no tlop)
        \<and> lcp_bounded (res_lcp (replay_translog_op tlop e))
        \<and> lcp_max_seq_no (res_lcp e) \<le> lcp_max_seq_no (res_lcp (replay_translog_op tlop e))
        \<and> translog_op_seq_no tlop \<le> lcp_max_seq_no (res_lcp (replay_translog_op tlop e))
        \<and> res_msu (replay_translog_op tlop e) = res_msu e"
  proof (cases tlop)
    case (Translog_index d s t v c)
    then show ?thesis
      using replay_replica_op_lcp_facts[OF _ b,
              of "\<lparr>ro_id = d, ro_kind = Replica_index, ro_seq_no = s, ro_primary_term = t,
                  ro_origin = Origin_local_translog_recovery, ro_doc_version = v,
                  ro_content = c\<rparr>"]
      by (simp add: replay_translog_op_def origin_is_from_translog_def)
  next
    case (Translog_delete d s t v)
    then show ?thesis
      using replay_replica_op_lcp_facts[OF _ b,
              of "\<lparr>ro_id = d, ro_kind = Replica_delete, ro_seq_no = s, ro_primary_term = t,
                  ro_origin = Origin_local_translog_recovery, ro_doc_version = v,
                  ro_content = Doc_deleted\<rparr>"]
      by (simp add: replay_translog_op_def origin_is_from_translog_def)
  next
    case (Translog_no_op s t)
    then show ?thesis
      using lcp_mark_processed_bounded[OF b, of s]
      by (simp add: replay_translog_op_def lcp_mark_processed_has_processed
                    lcp_mark_processed_max_seq_no)
  qed
  then show "lcp_has_processed (res_lcp (replay_translog_op tlop e)) x
               \<longleftrightarrow> lcp_has_processed (res_lcp e) x \<or> x = translog_op_seq_no tlop"
    and "lcp_bounded (res_lcp (replay_translog_op tlop e))"
    and "lcp_max_seq_no (res_lcp e) \<le> lcp_max_seq_no (res_lcp (replay_translog_op tlop e))"
    and "translog_op_seq_no tlop \<le> lcp_max_seq_no (res_lcp (replay_translog_op tlop e))"
    and "res_msu (replay_translog_op tlop e) = res_msu e"
    by blast+
qed

subsection \<open>The shape of a translog\<close>

text \<open>
  A translog an engine writes holds finitely many operations, each before the
  location of the next append, and its synced location is one of them. A
  store's translog has synced every operation it holds.
\<close>

definition translog_next_location :: "translog \<Rightarrow> translog_location" where
  "translog_next_location tr = Translog_location (tl_generation tr) (tl_next_offset tr) 1"

definition translog_before_next :: "translog \<Rightarrow> translog_location \<Rightarrow> bool" where
  "translog_before_next tr l \<longleftrightarrow> \<not> translog_next_location tr \<le>\<^sub>t\<^sub>l l"

definition translog_bounded :: "translog \<Rightarrow> bool" where
  "translog_bounded tr \<longleftrightarrow>
     finite (dom (tl_ops tr))
     \<and> (\<forall>l \<in> dom (tl_ops tr). translog_before_next tr l)
     \<and> (\<forall>s. tl_synced tr = Some s \<longrightarrow> translog_before_next tr s)"

definition translog_closed :: "translog \<Rightarrow> bool" where
  "translog_closed tr \<longleftrightarrow> (\<forall>l \<in> dom (tl_ops tr). translog_synced_covers tr l)"

lemma translog_append_ops:
  "tl_ops (snd (translog_append op n tr)) =
     (tl_ops tr)(Translog_location (tl_generation tr) (tl_next_offset tr) n \<mapsto> op)"
  by (simp add: translog_append_def Let_def)

lemma translog_append_synced [simp]:
  "tl_synced (snd (translog_append op n tr)) = tl_synced tr"
  by (simp add: translog_append_def Let_def)

lemma translog_synced_covers_updates [simp]:
  "translog_synced_covers (translog_durable tr) l = translog_synced_covers tr l"
  "translog_synced_covers (translog_reopen tr) l = translog_synced_covers tr l"
  "translog_synced_covers (snd (translog_append op n tr)) l = translog_synced_covers tr l"
  by (simp_all add: translog_synced_covers_def translog_append_def Let_def)

lemma translog_before_next_updates [simp]:
  "translog_before_next (translog_durable tr) l = translog_before_next tr l"
  "translog_before_next (translog_sync_up_to loc tr) l = translog_before_next tr l"
  by (simp_all add: translog_before_next_def translog_next_location_def)

lemma translog_bounded_initial: "translog_bounded translog_initial"
  by (simp add: translog_bounded_def translog_initial_def)

lemma translog_next_le:
  "translog_next_location tr \<le>\<^sub>t\<^sub>l Translog_location (tl_generation tr) (tl_next_offset tr) n"
  by (simp add: translog_next_location_def translog_location_le_def)

lemma translog_bounded_fresh:
  assumes "translog_bounded tr"
  shows "tl_ops tr (Translog_location (tl_generation tr) (tl_next_offset tr) n) = None"
    and "\<not> translog_synced_covers tr (Translog_location (tl_generation tr) (tl_next_offset tr) n)"
proof -
  let ?L = "Translog_location (tl_generation tr) (tl_next_offset tr) n"
  show "tl_ops tr ?L = None"
  proof (rule ccontr)
    assume "tl_ops tr ?L \<noteq> None"
    then have "?L \<in> dom (tl_ops tr)" by blast
    with assms have "translog_before_next tr ?L" by (simp add: translog_bounded_def)
    with translog_next_le[of tr n] show False by (simp add: translog_before_next_def)
  qed
  show "\<not> translog_synced_covers tr ?L"
  proof
    assume "translog_synced_covers tr ?L"
    then obtain s where s: "tl_synced tr = Some s" and le: "?L \<le>\<^sub>t\<^sub>l s"
      by (cases "tl_synced tr") (auto simp: translog_synced_covers_def)
    from assms s have "translog_before_next tr s" by (simp add: translog_bounded_def)
    with translog_location_le_trans[OF translog_next_le le] show False
      by (simp add: translog_before_next_def)
  qed
qed

lemma translog_before_next_append:
  assumes "0 < n"
    and "translog_before_next tr l \<or> l = Translog_location (tl_generation tr) (tl_next_offset tr) n"
  shows "translog_before_next (snd (translog_append op n tr)) l"
  using assms
  by (auto simp: translog_before_next_def translog_next_location_def translog_append_def
                 translog_location_le_def Let_def)

lemma translog_bounded_append:
  assumes b: "translog_bounded tr" and n: "0 < n"
  shows "translog_bounded (snd (translog_append op n tr))"
proof -
  let ?L = "Translog_location (tl_generation tr) (tl_next_offset tr) n"
  have fin: "finite (dom (tl_ops (snd (translog_append op n tr))))"
    using b by (simp add: translog_append_ops translog_bounded_def)
  have ops: "translog_before_next (snd (translog_append op n tr)) l"
    if "l \<in> dom (tl_ops (snd (translog_append op n tr)))" for l
  proof (rule translog_before_next_append[OF n])
    from that have "l = ?L \<or> l \<in> dom (tl_ops tr)"
      by (auto simp: translog_append_ops split: if_splits)
    with b show "translog_before_next tr l \<or> l = ?L"
      by (auto simp: translog_bounded_def)
  qed
  have synced: "translog_before_next (snd (translog_append op n tr)) s"
    if "tl_synced (snd (translog_append op n tr)) = Some s" for s
  proof (rule translog_before_next_append[OF n])
    from that b show "translog_before_next tr s \<or> s = ?L"
      by (simp add: translog_bounded_def)
  qed
  show ?thesis using fin ops synced by (simp add: translog_bounded_def)
qed

lemma translog_bounded_sync:
  assumes b: "translog_bounded tr"
  shows "translog_bounded (translog_sync_up_to loc tr)"
proof -
  have "translog_before_next tr s" if "tl_synced (translog_sync_up_to loc tr) = Some s" for s
  proof (cases "\<exists>op. tl_ops tr loc = Some op")
    case True
    then have "loc \<in> dom (tl_ops tr)" by blast
    with b have loc: "translog_before_next tr loc" by (simp add: translog_bounded_def)
    show ?thesis
    proof (cases "tl_synced tr")
      case None
      with True that loc show ?thesis by (simp add: translog_sync_up_to_def)
    next
      case (Some prev)
      with b have "translog_before_next tr prev" by (simp add: translog_bounded_def)
      with Some True that loc show ?thesis
        by (simp add: translog_sync_up_to_def split: if_splits)
    qed
  next
    case False
    with that b show ?thesis by (simp add: translog_sync_up_to_def translog_bounded_def)
  qed
  then show ?thesis using b by (simp add: translog_bounded_def)
qed

lemma translog_bounded_durable:
  assumes b: "translog_bounded tr"
  shows "translog_bounded (translog_durable tr)"
proof -
  have sub: "dom (tl_ops (translog_durable tr)) \<subseteq> dom (tl_ops tr)"
    by (auto simp: translog_durable_def split: if_splits)
  then have "finite (dom (tl_ops (translog_durable tr)))"
    using b finite_subset by (auto simp: translog_bounded_def)
  then show ?thesis using b sub by (auto simp: translog_bounded_def)
qed

lemma translog_bounded_reopen:
  assumes b: "translog_bounded tr"
  shows "translog_bounded (translog_reopen tr)"
proof -
  have "translog_before_next (translog_reopen tr) l" if "translog_before_next tr l" for l
    using that
    by (auto simp: translog_before_next_def translog_next_location_def translog_location_le_def)
  then show ?thesis using b by (auto simp: translog_bounded_def)
qed

lemma translog_closed_durable: "translog_closed (translog_durable tr)"
  by (auto simp: translog_closed_def translog_durable_ops)

lemma translog_closed_reopen: "translog_closed tr \<Longrightarrow> translog_closed (translog_reopen tr)"
  by (simp add: translog_closed_def)

lemma translog_closed_sync_last:
  assumes "translog_last_location tr loc"
  shows "translog_closed (translog_sync_up_to loc tr)"
  using translog_sync_last_covers[OF assms] by (auto simp: translog_closed_def)

subsection \<open>Seqnos of a translog\<close>

definition translog_seqnos_unique :: "translog \<Rightarrow> bool" where
  "translog_seqnos_unique tr \<longleftrightarrow>
     (\<forall>l l' op op'. tl_ops tr l = Some op \<longrightarrow> tl_ops tr l' = Some op' \<longrightarrow>
        translog_op_seq_no op = translog_op_seq_no op' \<longrightarrow> l = l')"

definition translog_seqs_at_most :: "translog \<Rightarrow> seq_no \<Rightarrow> bool" where
  "translog_seqs_at_most tr m \<longleftrightarrow> (\<forall>l op. tl_ops tr l = Some op \<longrightarrow> translog_op_seq_no op \<le> m)"

lemma translog_seqnos_unique_sub:
  assumes "translog_seqnos_unique tr"
    and "\<forall>l op. tl_ops tr' l = Some op \<longrightarrow> tl_ops tr l = Some op"
  shows "translog_seqnos_unique tr'"
  using assms unfolding translog_seqnos_unique_def by blast

lemma translog_seqnos_unique_append:
  assumes u: "translog_seqnos_unique tr"
    and m: "translog_seqs_at_most tr m" and new: "m < translog_op_seq_no op"
  shows "translog_seqnos_unique (snd (translog_append op n tr))"
  unfolding translog_seqnos_unique_def translog_append_ops
proof (intro allI impI)
  let ?L = "Translog_location (tl_generation tr) (tl_next_offset tr) n"
  fix l l' op1 op2
  assume h1: "((tl_ops tr)(?L \<mapsto> op)) l = Some op1"
    and h2: "((tl_ops tr)(?L \<mapsto> op)) l' = Some op2"
    and eq: "translog_op_seq_no op1 = translog_op_seq_no op2"
  show "l = l'"
  proof (cases "l = ?L")
    case l: True
    show ?thesis
    proof (rule ccontr)
      assume "l \<noteq> l'"
      with l h1 h2 have o1: "op1 = op" and o2: "tl_ops tr l' = Some op2" by auto
      from m o2 have "translog_op_seq_no op2 \<le> m" by (simp add: translog_seqs_at_most_def)
      with new eq o1 show False by simp
    qed
  next
    case l: False
    show ?thesis
    proof (cases "l' = ?L")
      case True
      with l h1 h2 have o1: "tl_ops tr l = Some op1" and o2: "op2 = op" by auto
      from m o1 have "translog_op_seq_no op1 \<le> m" by (simp add: translog_seqs_at_most_def)
      with new eq o2 show ?thesis by simp
    next
      case False
      with l h1 h2 have "tl_ops tr l = Some op1" "tl_ops tr l' = Some op2" by auto
      with u eq show ?thesis by (auto simp: translog_seqnos_unique_def)
    qed
  qed
qed

subsection \<open>The latest operation of a document\<close>

text \<open>
  The latest operation of a document in a translog is one with the highest
  seqno among the translog's operations on it, optionally among those at or
  below a bound. A finite translog has one for every document it names.
\<close>

definition latest_upto :: "translog \<Rightarrow> document_id \<Rightarrow> seq_no \<Rightarrow> translog_operation \<Rightarrow> bool"
  where
  "latest_upto tr d b op \<longleftrightarrow>
     (\<exists>l. tl_ops tr l = Some op) \<and> translog_op_doc op = Some d \<and> translog_op_seq_no op \<le> b
     \<and> (\<forall>l' op'. tl_ops tr l' = Some op' \<longrightarrow> translog_op_doc op' = Some d \<longrightarrow>
          translog_op_seq_no op' \<le> b \<longrightarrow> translog_op_seq_no op' \<le> translog_op_seq_no op)"

definition latest_op :: "translog \<Rightarrow> document_id \<Rightarrow> translog_operation \<Rightarrow> bool" where
  "latest_op tr d op \<longleftrightarrow>
     (\<exists>l. tl_ops tr l = Some op) \<and> translog_op_doc op = Some d
     \<and> (\<forall>l' op'. tl_ops tr l' = Some op' \<longrightarrow> translog_op_doc op' = Some d \<longrightarrow>
          translog_op_seq_no op' \<le> translog_op_seq_no op)"

lemma finite_translog_latest:
  assumes fin: "finite (dom (tl_ops tr))" and l: "tl_ops tr l = Some op"
    and d: "translog_op_doc op = Some d" and p: "P op"
  shows "\<exists>l' op'. tl_ops tr l' = Some op' \<and> translog_op_doc op' = Some d \<and> P op'
           \<and> (\<forall>l'' op''. tl_ops tr l'' = Some op'' \<longrightarrow> translog_op_doc op'' = Some d \<longrightarrow>
                P op'' \<longrightarrow> translog_op_seq_no op'' \<le> translog_op_seq_no op')"
proof -
  let ?A = "{l \<in> dom (tl_ops tr).
               translog_op_doc (the (tl_ops tr l)) = Some d \<and> P (the (tl_ops tr l))}"
  let ?f = "\<lambda>l. translog_op_seq_no (the (tl_ops tr l))"
  have finA: "finite ?A" by (rule finite_subset[OF _ fin]) auto
  have inA: "l \<in> ?A" using l d p by auto
  then have ne: "?f ` ?A \<noteq> {}" by blast
  have "Max (?f ` ?A) \<in> ?f ` ?A" using finA ne by (intro Max_in) auto
  then obtain l' where eq: "Max (?f ` ?A) = ?f l'" and l': "l' \<in> ?A" by (rule imageE)
  have ge: "?f l'' \<le> ?f l'" if "l'' \<in> ?A" for l''
  proof -
    have "?f l'' \<le> Max (?f ` ?A)" using finA that by (intro Max_ge) auto
    with eq show ?thesis by simp
  qed
  from l' obtain op' where op': "tl_ops tr l' = Some op'" by auto
  show ?thesis
  proof (intro exI conjI allI impI)
    show "tl_ops tr l' = Some op'" by (rule op')
    show "translog_op_doc op' = Some d" using l' op' by simp
    show "P op'" using l' op' by simp
    fix l'' op''
    assume h: "tl_ops tr l'' = Some op''" "translog_op_doc op'' = Some d" "P op''"
    then have "l'' \<in> ?A" by auto
    then have "?f l'' \<le> ?f l'" by (rule ge)
    with op' h(1) show "translog_op_seq_no op'' \<le> translog_op_seq_no op'" by simp
  qed
qed

lemma finite_translog_latest_op:
  assumes "finite (dom (tl_ops tr))" and "tl_ops tr l = Some op"
    and "translog_op_doc op = Some d"
  shows "\<exists>op'. latest_op tr d op'"
  using finite_translog_latest[OF assms, of "\<lambda>_. True"] unfolding latest_op_def by blast

lemma latest_op_upto:
  assumes "latest_op tr d op" and "translog_op_seq_no op \<le> b"
  shows "latest_upto tr d b op"
  using assms unfolding latest_op_def latest_upto_def by blast

lemma latest_upto_op:
  assumes "latest_upto tr d b op" and "translog_seqs_at_most tr b"
  shows "latest_op tr d op"
  using assms unfolding latest_op_def latest_upto_def translog_seqs_at_most_def by blast

lemma latest_op_unique:
  assumes "translog_seqnos_unique tr" and "latest_op tr d op" and "latest_op tr d op'"
  shows "op = op'"
proof -
  from assms(2) obtain l where l: "tl_ops tr l = Some op" "translog_op_doc op = Some d"
    by (auto simp: latest_op_def)
  from assms(3) obtain l' where l': "tl_ops tr l' = Some op'" "translog_op_doc op' = Some d"
    by (auto simp: latest_op_def)
  have "translog_op_seq_no op = translog_op_seq_no op'"
    using assms(2,3) l l' unfolding latest_op_def by (meson order_antisym)
  with assms(1) l l' have "l = l'" by (auto simp: translog_seqnos_unique_def)
  with l l' show ?thesis by simp
qed

subsection \<open>What Lucene shows\<close>

text \<open>
  Lucene shows an operation of a document when it has the document's source
  and doc values of that index, or no document after that delete.
\<close>

definition lucene_shows :: "lucene_store \<Rightarrow> document_id \<Rightarrow> translog_operation \<Rightarrow> bool" where
  "lucene_shows lu d op \<longleftrightarrow>
     (case op of
        Translog_index _ s t v c \<Rightarrow>
          lucene_docs lu d = Some c
          \<and> lucene_meta lu d = Some \<lparr>ldm_seq_no = s, ldm_primary_term = t, ldm_version = v\<rparr>
      | Translog_delete _ _ _ _ \<Rightarrow> lucene_docs lu d = None \<and> lucene_meta lu d = None
      | Translog_no_op _ _ \<Rightarrow> True)"

lemma lucene_shows_cong:
  assumes "lucene_docs lu' d = lucene_docs lu d" and "lucene_meta lu' d = lucene_meta lu d"
  shows "lucene_shows lu' d op = lucene_shows lu d op"
  using assms by (simp add: lucene_shows_def split: translog_operation.splits)

text \<open>
  An engine's Lucene reflects its translog when it shows the latest
  operation of every document and has no other documents.
\<close>

definition lucene_reflects :: "lucene_store \<Rightarrow> translog \<Rightarrow> bool" where
  "lucene_reflects lu tr \<longleftrightarrow>
     (\<forall>d op. latest_op tr d op \<longrightarrow> lucene_shows lu d op)
     \<and> (\<forall>d. (\<forall>l op. tl_ops tr l = Some op \<longrightarrow> translog_op_doc op \<noteq> Some d) \<longrightarrow>
          lucene_docs lu d = None \<and> lucene_meta lu d = None)"

text \<open>
  A commit's Lucene is logged in a translog when each of its documents is an
  index operation at a synced location, and settled at its local checkpoint
  when it shows the latest operation at or below the checkpoint of every
  document whose synced operations are all at or below it.
\<close>

definition lucene_logged :: "lucene_store \<Rightarrow> translog \<Rightarrow> bool" where
  "lucene_logged lu tr \<longleftrightarrow>
     (\<forall>d m. lucene_meta lu d = Some m \<longrightarrow>
        (\<exists>l c. tl_ops tr l =
                 Some (Translog_index d (ldm_seq_no m) (ldm_primary_term m) (ldm_version m) c)
           \<and> translog_synced_covers tr l \<and> lucene_docs lu d = Some c))
     \<and> (\<forall>d. lucene_meta lu d = None \<longrightarrow> lucene_docs lu d = None)"

definition lucene_settled :: "lucene_store \<Rightarrow> translog \<Rightarrow> seq_no \<Rightarrow> bool" where
  "lucene_settled lu tr b \<longleftrightarrow>
     (\<forall>d op. latest_upto tr d b op \<longrightarrow>
        (\<forall>l' op'. tl_ops tr l' = Some op' \<longrightarrow> translog_op_doc op' = Some d \<longrightarrow>
           translog_synced_covers tr l' \<longrightarrow> translog_op_seq_no op' \<le> b) \<longrightarrow>
        lucene_shows lu d op)"

lemma lucene_reflects_same_ops:
  "tl_ops tr' = tl_ops tr \<Longrightarrow> lucene_reflects lu tr' = lucene_reflects lu tr"
  by (simp add: lucene_reflects_def latest_op_def)

lemma lucene_reflects_cong:
  assumes "lucene_docs lu' = lucene_docs lu" and "lucene_meta lu' = lucene_meta lu"
  shows "lucene_reflects lu' tr = lucene_reflects lu tr"
  using assms lucene_shows_cong[of lu' _ lu] by (simp add: lucene_reflects_def)

lemma lucene_logged_cong:
  assumes "lucene_docs lu' = lucene_docs lu" and "lucene_meta lu' = lucene_meta lu"
  shows "lucene_logged lu' tr = lucene_logged lu tr"
  using assms by (simp add: lucene_logged_def)

lemma lucene_settled_cong:
  assumes "lucene_docs lu' = lucene_docs lu" and "lucene_meta lu' = lucene_meta lu"
  shows "lucene_settled lu' tr b = lucene_settled lu tr b"
  using assms lucene_shows_cong[of lu' _ lu] by (simp add: lucene_settled_def)

lemma lucene_logged_more_synced:
  assumes "lucene_logged lu tr" and "tl_ops tr' = tl_ops tr"
    and "\<forall>l. translog_synced_covers tr l \<longrightarrow> translog_synced_covers tr' l"
  shows "lucene_logged lu tr'"
  using assms unfolding lucene_logged_def by metis

lemma lucene_settled_more_synced:
  assumes "lucene_settled lu tr b" and "tl_ops tr' = tl_ops tr"
    and "\<forall>l. translog_synced_covers tr l \<longrightarrow> translog_synced_covers tr' l"
  shows "lucene_settled lu tr' b"
  using assms unfolding lucene_settled_def latest_upto_def by metis

text \<open>
  Lucene that reflects a finite translog has each of its documents as that
  document's latest operation, so it is logged in any translog with the same
  operations that has synced them all.
\<close>

lemma lucene_reflects_logged:
  assumes r: "lucene_reflects lu tr" and fin: "finite (dom (tl_ops tr))"
    and ops: "tl_ops tr' = tl_ops tr" and closed: "translog_closed tr'"
  shows "lucene_logged lu tr'"
proof -
  have latest: "\<exists>op. latest_op tr d op \<and> lucene_shows lu d op"
    if "lucene_docs lu d \<noteq> None \<or> lucene_meta lu d \<noteq> None" for d
  proof -
    have "\<exists>l op. tl_ops tr l = Some op \<and> translog_op_doc op = Some d"
    proof (rule ccontr)
      assume "\<not> (\<exists>l op. tl_ops tr l = Some op \<and> translog_op_doc op = Some d)"
      then have "\<forall>l op. tl_ops tr l = Some op \<longrightarrow> translog_op_doc op \<noteq> Some d" by blast
      with r have "lucene_docs lu d = None \<and> lucene_meta lu d = None"
        by (simp add: lucene_reflects_def)
      with that show False by simp
    qed
    then obtain l op where "tl_ops tr l = Some op" "translog_op_doc op = Some d" by blast
    with fin obtain op' where "latest_op tr d op'" by (blast dest: finite_translog_latest_op)
    with r show ?thesis by (auto simp: lucene_reflects_def)
  qed
  have meta: "\<exists>l c. tl_ops tr' l =
                Some (Translog_index d (ldm_seq_no m) (ldm_primary_term m) (ldm_version m) c)
              \<and> translog_synced_covers tr' l \<and> lucene_docs lu d = Some c"
    if m: "lucene_meta lu d = Some m" for d m
  proof -
    from m latest obtain op where lat: "latest_op tr d op" and sh: "lucene_shows lu d op"
      by blast
    from lat obtain l where l: "tl_ops tr l = Some op" and dop: "translog_op_doc op = Some d"
      by (auto simp: latest_op_def)
    show ?thesis
    proof (cases op)
      case (Translog_index d' s t v c)
      with dop sh m have "d' = d" "lucene_docs lu d = Some c"
        "m = \<lparr>ldm_seq_no = s, ldm_primary_term = t, ldm_version = v\<rparr>"
        by (auto simp: lucene_shows_def)
      moreover have "translog_synced_covers tr' l"
        using closed l ops by (auto simp: translog_closed_def)
      ultimately show ?thesis using l ops Translog_index by auto
    next
      case (Translog_delete d' s t v)
      with sh m show ?thesis by (simp add: lucene_shows_def)
    next
      case (Translog_no_op s t)
      with dop show ?thesis by simp
    qed
  qed
  have none: "lucene_docs lu d = None" if m: "lucene_meta lu d = None" for d
  proof (rule ccontr)
    assume "lucene_docs lu d \<noteq> None"
    with latest obtain op where lat: "latest_op tr d op" and sh: "lucene_shows lu d op"
      by blast
    from lat have dop: "translog_op_doc op = Some d" by (simp add: latest_op_def)
    show False
      using sh m dop \<open>lucene_docs lu d \<noteq> None\<close>
      by (cases op) (simp_all add: lucene_shows_def)
  qed
  show ?thesis using meta none by (simp add: lucene_logged_def)
qed

subsection \<open>Consistent stores and engines\<close>

text \<open>
  A store is consistent when its translog has one operation per seqno, is
  bounded and fully synced, its local checkpoint is at most its max seqno,
  and its Lucene is logged in its translog and settled at its local
  checkpoint.

  The acting primary's engine is consistent with its store when the engine's
  translog has one operation per seqno, all at most the engine's max seqno,
  its Lucene reflects its translog, and the store's commit is logged in and
  settled against the engine's translog, whose operations at or below the
  commit's local checkpoint are all synced. A crash then leaves a consistent
  store (\<open>engine_store_ok_crash\<close>).
\<close>

definition store_consistent :: "durable_baseline \<Rightarrow> bool" where
  "store_consistent db \<longleftrightarrow>
     translog_seqnos_unique (db_translog db)
     \<and> translog_bounded (db_translog db)
     \<and> translog_closed (db_translog db)
     \<and> db_local_checkpoint db \<le> db_max_seq_no db
     \<and> lucene_logged (db_lucene db) (db_translog db)
     \<and> lucene_settled (db_lucene db) (db_translog db) (db_local_checkpoint db)"

definition engine_store_ok :: "primary_engine_state \<Rightarrow> durable_baseline \<Rightarrow> bool" where
  "engine_store_ok pes db \<longleftrightarrow>
     translog_seqnos_unique (pes_translog pes)
     \<and> translog_seqs_at_most (pes_translog pes) (lcp_max_seq_no (pes_lcp pes))
     \<and> translog_bounded (pes_translog pes)
     \<and> lcp_bounded (pes_lcp pes)
     \<and> lucene_reflects (pes_lucene pes) (pes_translog pes)
     \<and> db_local_checkpoint db \<le> db_max_seq_no db
     \<and> db_local_checkpoint db \<le> lcp_max_seq_no (pes_lcp pes)
     \<and> (\<forall>l op. tl_ops (pes_translog pes) l = Some op \<longrightarrow>
          translog_op_seq_no op \<le> db_local_checkpoint db \<longrightarrow>
          translog_synced_covers (pes_translog pes) l)
     \<and> lucene_logged (db_lucene db) (pes_translog pes)
     \<and> lucene_settled (db_lucene db) (pes_translog pes) (db_local_checkpoint db)"

lemma store_consistent_empty: "store_consistent empty_store"
  by (simp add: store_consistent_def empty_store_def translog_seqnos_unique_def
                translog_bounded_def translog_closed_def translog_initial_def
                lucene_logged_def lucene_settled_def latest_upto_def lucene_initial_def)

lemma engine_store_ok_initial: "engine_store_ok primary_engine_initial empty_store"
  by (simp add: engine_store_ok_def primary_engine_initial_def empty_store_def
                translog_seqnos_unique_def translog_seqs_at_most_def translog_bounded_def
                lcp_bounded_def lucene_reflects_def latest_op_def lucene_logged_def
                lucene_settled_def latest_upto_def lucene_initial_def translog_initial_def
                lcp_initial_def)

lemma engine_store_ok_crash:
  assumes ok: "engine_store_ok pes db"
  shows "store_consistent (store_after_crash db (pes_translog pes))"
proof -
  let ?tr = "pes_translog pes"
  let ?dt = "translog_durable ?tr"
  let ?b = "db_local_checkpoint db"
  have sub: "\<forall>l op. tl_ops ?dt l = Some op \<longrightarrow> tl_ops ?tr l = Some op"
    by (simp add: translog_durable_ops)
  have u: "translog_seqnos_unique ?dt"
    using ok sub by (blast intro: translog_seqnos_unique_sub[of ?tr] dest: engine_store_ok_def[THEN iffD1])
  have b: "translog_bounded ?dt"
    using ok by (simp add: engine_store_ok_def translog_bounded_durable)
  have cov: "translog_synced_covers ?tr l"
    if "tl_ops ?tr l = Some op" "translog_op_seq_no op \<le> ?b" for l op
    using ok that by (auto simp: engine_store_ok_def)
  have logged: "lucene_logged (db_lucene db) ?dt"
    using ok by (auto simp: engine_store_ok_def lucene_logged_def translog_durable_ops)
  have settled: "lucene_settled (db_lucene db) ?dt ?b"
    unfolding lucene_settled_def
  proof (intro allI impI)
    fix d op
    assume lat: "latest_upto ?dt d ?b op"
      and prem: "\<forall>l' op'. tl_ops ?dt l' = Some op' \<longrightarrow> translog_op_doc op' = Some d \<longrightarrow>
                   translog_synced_covers ?dt l' \<longrightarrow> translog_op_seq_no op' \<le> ?b"
    have lat': "latest_upto ?tr d ?b op"
      unfolding latest_upto_def
    proof (intro conjI allI impI)
      from lat obtain l where "tl_ops ?dt l = Some op" by (auto simp: latest_upto_def)
      then show "\<exists>l. tl_ops ?tr l = Some op" by (auto simp: translog_durable_ops)
      show "translog_op_doc op = Some d" "translog_op_seq_no op \<le> ?b"
        using lat by (simp_all add: latest_upto_def)
      fix l' op'
      assume h: "tl_ops ?tr l' = Some op'" "translog_op_doc op' = Some d"
        "translog_op_seq_no op' \<le> ?b"
      then have "tl_ops ?dt l' = Some op'" using cov by (simp add: translog_durable_ops)
      with h lat show "translog_op_seq_no op' \<le> translog_op_seq_no op"
        by (auto simp: latest_upto_def)
    qed
    have prem': "\<forall>l' op'. tl_ops ?tr l' = Some op' \<longrightarrow> translog_op_doc op' = Some d \<longrightarrow>
                   translog_synced_covers ?tr l' \<longrightarrow> translog_op_seq_no op' \<le> ?b"
      using prem by (simp add: translog_durable_ops)
    from ok lat' prem' show "lucene_shows (db_lucene db) d op"
      by (auto simp: engine_store_ok_def lucene_settled_def)
  qed
  show ?thesis
    using u b logged settled ok translog_closed_durable[of ?tr]
    by (simp add: store_consistent_def engine_store_ok_def)
qed

lemma engine_store_ok_lcp:
  assumes ok: "engine_store_ok pes db"
    and b: "lcp_bounded lcp'" and m: "lcp_max_seq_no lcp' = lcp_max_seq_no (pes_lcp pes)"
  shows "engine_store_ok (pes\<lparr>pes_lcp := lcp'\<rparr>) db"
  using ok b m by (simp add: engine_store_ok_def)

lemma fill_seq_no_gaps_lcp_max [simp]:
  "lcp_max_seq_no (fill_seq_no_gaps_lcp lcp) = lcp_max_seq_no lcp"
  by (simp add: fill_seq_no_gaps_lcp_def lcp_apply_gap_noops_def
                lcp_set_processed_checkpoint_def Let_def)

lemma engine_store_ok_persisted:
  "engine_store_ok pes db \<Longrightarrow>
   engine_store_ok (pes\<lparr>pes_lcp := lcp_mark_persisted x (pes_lcp pes)\<rparr>) db"
  by (rule engine_store_ok_lcp) (simp_all add: engine_store_ok_def)

lemma engine_store_ok_fill_gaps:
  "engine_store_ok pes db \<Longrightarrow>
   engine_store_ok (pes\<lparr>pes_lcp := fill_seq_no_gaps_lcp (pes_lcp pes)\<rparr>) db"
  by (rule engine_store_ok_lcp)
     (simp_all add: engine_store_ok_def fill_seq_no_gaps_lcp_bounded)

lemma engine_store_ok_sync:
  assumes ok: "engine_store_ok pes db"
  shows "engine_store_ok (pes\<lparr>pes_translog := translog_sync_up_to loc (pes_translog pes)\<rparr>) db"
proof -
  let ?tr = "pes_translog pes"
  let ?tr' = "translog_sync_up_to loc ?tr"
  have ops: "tl_ops ?tr' = tl_ops ?tr" by simp
  have more: "\<forall>l. translog_synced_covers ?tr l \<longrightarrow> translog_synced_covers ?tr' l"
    by (blast intro: translog_sync_keeps_covers)
  have u: "translog_seqnos_unique ?tr'" and m: "translog_seqs_at_most ?tr' (lcp_max_seq_no (pes_lcp pes))"
    using ok by (simp_all add: engine_store_ok_def translog_seqnos_unique_def translog_seqs_at_most_def)
  have b: "translog_bounded ?tr'"
    using ok by (simp add: engine_store_ok_def translog_bounded_sync)
  have r: "lucene_reflects (pes_lucene pes) ?tr'"
    using ok lucene_reflects_same_ops[OF ops] by (simp add: engine_store_ok_def)
  have logged: "lucene_logged (db_lucene db) ?tr'"
    using ok lucene_logged_more_synced[OF _ ops more] by (simp add: engine_store_ok_def)
  have settled: "lucene_settled (db_lucene db) ?tr' (db_local_checkpoint db)"
    using ok lucene_settled_more_synced[OF _ ops more] by (simp add: engine_store_ok_def)
  have cov: "\<forall>l op. tl_ops ?tr' l = Some op \<longrightarrow> translog_op_seq_no op \<le> db_local_checkpoint db \<longrightarrow>
               translog_synced_covers ?tr' l"
    using ok more by (simp add: engine_store_ok_def)
  show ?thesis
    using ok u m b r logged settled cov by (simp add: engine_store_ok_def)
qed

lemma engine_store_ok_flush:
  assumes ok: "engine_store_ok pes db" and last: "translog_last_location (pes_translog pes) loc"
  shows "engine_store_ok (pes\<lparr>pes_translog := translog_sync_up_to loc (pes_translog pes)\<rparr>)
           (primary_commit (pes\<lparr>pes_translog := translog_sync_up_to loc (pes_translog pes)\<rparr>))"
proof -
  let ?tr = "pes_translog pes"
  let ?tr' = "translog_sync_up_to loc ?tr"
  let ?pes = "pes\<lparr>pes_translog := ?tr'\<rparr>"
  let ?db = "primary_commit ?pes"
  have ok1: "engine_store_ok ?pes db" using ok by (rule engine_store_ok_sync)
  have ops: "tl_ops ?tr' = tl_ops ?tr" by simp
  have closed: "translog_closed ?tr'" using last by (rule translog_closed_sync_last)
  have fin: "finite (dom (tl_ops ?tr))" using ok by (simp add: engine_store_ok_def translog_bounded_def)
  have refl: "lucene_reflects (pes_lucene pes) ?tr" using ok by (simp add: engine_store_ok_def)
  have db_lucene: "lucene_docs (db_lucene ?db) = lucene_docs (pes_lucene pes)"
    "lucene_meta (db_lucene ?db) = lucene_meta (pes_lucene pes)"
    by (simp_all add: primary_commit_def capture_baseline_def lucene_flush_def Let_def)
  have db_fields: "db_local_checkpoint ?db = lcp_processed_checkpoint (pes_lcp pes)"
    "db_max_seq_no ?db = lcp_max_seq_no (pes_lcp pes)"
    by (simp_all add: primary_commit_def capture_baseline_def)
  have bnd: "lcp_processed_checkpoint (pes_lcp pes) \<le> lcp_max_seq_no (pes_lcp pes)"
    using ok by (simp add: engine_store_ok_def lcp_bounded_def)
  have logged: "lucene_logged (db_lucene ?db) ?tr'"
    using lucene_reflects_logged[OF refl fin ops closed] lucene_logged_cong[OF db_lucene]
    by simp
  have settled: "lucene_settled (db_lucene ?db) ?tr' (db_local_checkpoint ?db)"
    unfolding lucene_settled_def
  proof (intro allI impI)
    fix d op
    assume lat: "latest_upto ?tr' d (db_local_checkpoint ?db) op"
      and prem: "\<forall>l' op'. tl_ops ?tr' l' = Some op' \<longrightarrow> translog_op_doc op' = Some d \<longrightarrow>
                   translog_synced_covers ?tr' l' \<longrightarrow>
                   translog_op_seq_no op' \<le> db_local_checkpoint ?db"
    have "latest_op ?tr d op"
      unfolding latest_op_def
    proof (intro conjI allI impI)
      show "\<exists>l. tl_ops ?tr l = Some op" "translog_op_doc op = Some d"
        using lat by (auto simp: latest_upto_def)
      fix l' op'
      assume h: "tl_ops ?tr l' = Some op'" "translog_op_doc op' = Some d"
      then have "translog_synced_covers ?tr' l'"
        using closed by (auto simp: translog_closed_def)
      with h prem have "translog_op_seq_no op' \<le> db_local_checkpoint ?db" by simp
      with h lat show "translog_op_seq_no op' \<le> translog_op_seq_no op"
        by (auto simp: latest_upto_def)
    qed
    with refl have "lucene_shows (pes_lucene pes) d op" by (simp add: lucene_reflects_def)
    then show "lucene_shows (db_lucene ?db) d op"
      using lucene_shows_cong[of "db_lucene ?db" d "pes_lucene pes"] db_lucene by simp
  qed
  have cov: "\<forall>l op. tl_ops ?tr' l = Some op \<longrightarrow> translog_op_seq_no op \<le> db_local_checkpoint ?db \<longrightarrow>
               translog_synced_covers ?tr' l"
    using closed by (auto simp: translog_closed_def)
  show ?thesis
    using ok1 logged settled cov bnd db_fields by (simp add: engine_store_ok_def)
qed

subsection \<open>A primary write keeps the engine consistent with its store\<close>

lemma apply_primary_accept_lucene:
  "pes_lucene (snd (apply_primary_accept req pt pes)) =
     (case pwr_kind req of
        Primary_index \<Rightarrow>
          lucene_index_doc (pwr_id req) (pwr_content req)
            \<lparr>ldm_seq_no = lcp_max_seq_no (pes_lcp pes) + 1, ldm_primary_term = pt,
             ldm_version = primary_assigned_version req pes\<rparr>
            (pes_lucene pes)
      | Primary_delete \<Rightarrow> lucene_delete (pwr_id req) (pes_lucene pes))"
  by (simp add: apply_primary_accept_def lcp_generate_seq_no_def Let_def split: prod.splits)

lemma lucene_reflects_append:
  assumes r: "lucene_reflects lu tr"
    and ops: "tl_ops tr' = (tl_ops tr)(L \<mapsto> op)" and fresh: "tl_ops tr L = None"
    and doc: "translog_op_doc op = Some d"
    and newer: "\<forall>l op'. tl_ops tr l = Some op' \<longrightarrow> translog_op_seq_no op' < translog_op_seq_no op"
    and sh: "lucene_shows lu' d op"
    and other: "\<forall>d'. d' \<noteq> d \<longrightarrow>
                  lucene_docs lu' d' = lucene_docs lu d' \<and> lucene_meta lu' d' = lucene_meta lu d'"
  shows "lucene_reflects lu' tr'"
proof -
  have old: "tl_ops tr' l = Some op'" if "tl_ops tr l = Some op'" for l op'
    using that fresh ops by (cases "l = L") auto
  have latest: "lucene_shows lu' d' op'" if lat: "latest_op tr' d' op'" for d' op'
  proof -
    from lat obtain l' where l': "tl_ops tr' l' = Some op'" and d': "translog_op_doc op' = Some d'"
      by (auto simp: latest_op_def)
    show ?thesis
    proof (cases "d' = d")
      case True
      have "tl_ops tr' L = Some op" using ops by simp
      with lat True doc have le: "translog_op_seq_no op \<le> translog_op_seq_no op'"
        by (auto simp: latest_op_def)
      have "l' = L"
      proof (rule ccontr)
        assume "l' \<noteq> L"
        with l' ops have "tl_ops tr l' = Some op'" by simp
        with newer le show False by force
      qed
      with l' ops have "op' = op" by simp
      with sh True show ?thesis by simp
    next
      case False
      with d' doc have "op' \<noteq> op" by auto
      with l' ops have l'_old: "tl_ops tr l' = Some op'" by (auto split: if_splits)
      have "latest_op tr d' op'"
        unfolding latest_op_def
      proof (intro conjI allI impI)
        show "\<exists>l. tl_ops tr l = Some op'" using l'_old by blast
        show "translog_op_doc op' = Some d'" by (rule d')
        fix l'' op''
        assume "tl_ops tr l'' = Some op''" "translog_op_doc op'' = Some d'"
        with old lat show "translog_op_seq_no op'' \<le> translog_op_seq_no op'"
          by (auto simp: latest_op_def)
      qed
      with r have "lucene_shows lu d' op'" by (simp add: lucene_reflects_def)
      with other False show ?thesis using lucene_shows_cong[of lu' d' lu op'] by simp
    qed
  qed
  have none: "lucene_docs lu' d' = None \<and> lucene_meta lu' d' = None"
    if no: "\<forall>l op'. tl_ops tr' l = Some op' \<longrightarrow> translog_op_doc op' \<noteq> Some d'" for d'
  proof -
    have "tl_ops tr' L = Some op" using ops by simp
    with no doc have ne: "d' \<noteq> d" by auto
    have "\<forall>l op'. tl_ops tr l = Some op' \<longrightarrow> translog_op_doc op' \<noteq> Some d'"
      using no old by blast
    with r have "lucene_docs lu d' = None \<and> lucene_meta lu d' = None"
      by (simp add: lucene_reflects_def)
    with other ne show ?thesis by simp
  qed
  show ?thesis using latest none by (simp add: lucene_reflects_def)
qed

lemma engine_store_ok_write:
  assumes ok: "engine_store_ok pes db"
  shows "engine_store_ok (snd (apply_primary_accept req pt pes)) db"
proof -
  let ?n = "lcp_max_seq_no (pes_lcp pes) + 1"
  let ?pes' = "snd (apply_primary_accept req pt pes)"
  let ?tr = "pes_translog pes"
  let ?L = "Translog_location (tl_generation ?tr) (tl_next_offset ?tr) 1"
  let ?ver = "primary_assigned_version req pes"
  let ?op = "case pwr_kind req of
               Primary_index \<Rightarrow> Translog_index (pwr_id req) ?n pt ?ver (pwr_content req)
             | Primary_delete \<Rightarrow> Translog_delete (pwr_id req) ?n pt ?ver"
  let ?tr' = "pes_translog ?pes'"
  have tr': "?tr' = snd (translog_append ?op 1 ?tr)" by (rule apply_primary_accept_translog)
  have ops: "tl_ops ?tr' = (tl_ops ?tr)(?L \<mapsto> ?op)" by (simp add: tr' translog_append_ops)
  have cov: "translog_synced_covers ?tr' l = translog_synced_covers ?tr l" for l
    by (simp add: tr')
  have b: "translog_bounded ?tr" using ok by (simp add: engine_store_ok_def)
  have fresh: "tl_ops ?tr ?L = None" using b by (rule translog_bounded_fresh)
  have m: "translog_seqs_at_most ?tr (lcp_max_seq_no (pes_lcp pes))"
    using ok by (simp add: engine_store_ok_def)
  have seq_op: "translog_op_seq_no ?op = ?n" by (simp split: primary_write_kind.splits)
  have doc_op: "translog_op_doc ?op = Some (pwr_id req)" by (simp split: primary_write_kind.splits)
  have newer: "\<forall>l op'. tl_ops ?tr l = Some op' \<longrightarrow> translog_op_seq_no op' < translog_op_seq_no ?op"
    using m seq_op by (auto simp: translog_seqs_at_most_def)
  have old: "tl_ops ?tr' l = Some op'" if "tl_ops ?tr l = Some op'" for l op'
    using that fresh ops by (cases "l = ?L") auto
  have new_or_old: "l = ?L \<and> op' = ?op \<or> tl_ops ?tr l = Some op'"
    if "tl_ops ?tr' l = Some op'" for l op'
    using that ops by (auto split: if_splits)
  have max': "lcp_max_seq_no (pes_lcp ?pes') = ?n" by (rule apply_primary_accept_max_seq_no)
  have u: "translog_seqnos_unique ?tr'"
    unfolding tr'
    by (rule translog_seqnos_unique_append[OF _ m]) (use ok seq_op in \<open>simp_all add: engine_store_ok_def\<close>)
  have m': "translog_seqs_at_most ?tr' ?n"
    using m seq_op new_or_old unfolding translog_seqs_at_most_def by force
  have b': "translog_bounded ?tr'"
    unfolding tr' by (rule translog_bounded_append[OF b]) simp
  have lb: "lcp_bounded (pes_lcp ?pes')"
    using ok lcp_mark_processed_bounded[OF lcp_raise_max(2), of "pes_lcp pes" ?n ?n]
    by (simp add: apply_primary_accept_lcp engine_store_ok_def)
  have lu': "pes_lucene ?pes' =
               (case pwr_kind req of
                  Primary_index \<Rightarrow>
                    lucene_index_doc (pwr_id req) (pwr_content req)
                      \<lparr>ldm_seq_no = ?n, ldm_primary_term = pt, ldm_version = ?ver\<rparr>
                      (pes_lucene pes)
                | Primary_delete \<Rightarrow> lucene_delete (pwr_id req) (pes_lucene pes))"
    by (rule apply_primary_accept_lucene)
  have sh: "lucene_shows (pes_lucene ?pes') (pwr_id req) ?op"
    by (simp add: lu' lucene_shows_def lucene_index_doc_def lucene_index_def lucene_delete_def
             split: primary_write_kind.splits)
  have other: "\<forall>d'. d' \<noteq> pwr_id req \<longrightarrow>
                 lucene_docs (pes_lucene ?pes') d' = lucene_docs (pes_lucene pes) d'
                 \<and> lucene_meta (pes_lucene ?pes') d' = lucene_meta (pes_lucene pes) d'"
    by (simp add: lu' lucene_index_doc_def lucene_index_def lucene_delete_def
             split: primary_write_kind.splits)
  have r': "lucene_reflects (pes_lucene ?pes') ?tr'"
    using ok by (intro lucene_reflects_append[OF _ ops fresh doc_op newer sh other])
                (simp add: engine_store_ok_def)
  have lc: "db_local_checkpoint db \<le> lcp_max_seq_no (pes_lcp pes)"
    using ok by (simp add: engine_store_ok_def)
  have cov': "\<forall>l op'. tl_ops ?tr' l = Some op' \<longrightarrow> translog_op_seq_no op' \<le> db_local_checkpoint db \<longrightarrow>
                translog_synced_covers ?tr' l"
  proof (intro allI impI)
    fix l op'
    assume h: "tl_ops ?tr' l = Some op'" "translog_op_seq_no op' \<le> db_local_checkpoint db"
    from new_or_old[OF h(1)] show "translog_synced_covers ?tr' l"
    proof
      assume "l = ?L \<and> op' = ?op"
      with h(2) seq_op lc show ?thesis by simp
    next
      assume "tl_ops ?tr l = Some op'"
      with ok h(2) show ?thesis by (simp add: engine_store_ok_def cov)
    qed
  qed
  have logged: "lucene_logged (db_lucene db) ?tr'"
    using ok old cov unfolding engine_store_ok_def lucene_logged_def by metis
  have settled: "lucene_settled (db_lucene db) ?tr' (db_local_checkpoint db)"
    unfolding lucene_settled_def
  proof (intro allI impI)
    fix d op'
    assume lat: "latest_upto ?tr' d (db_local_checkpoint db) op'"
      and prem: "\<forall>l' op''. tl_ops ?tr' l' = Some op'' \<longrightarrow> translog_op_doc op'' = Some d \<longrightarrow>
                   translog_synced_covers ?tr' l' \<longrightarrow>
                   translog_op_seq_no op'' \<le> db_local_checkpoint db"
    from lat obtain l where l: "tl_ops ?tr' l = Some op'"
      and le: "translog_op_seq_no op' \<le> db_local_checkpoint db"
      by (auto simp: latest_upto_def)
    from new_or_old[OF l] le seq_op lc have l_old: "tl_ops ?tr l = Some op'" by auto
    have "latest_upto ?tr d (db_local_checkpoint db) op'"
      using lat l_old old unfolding latest_upto_def by blast
    moreover have "\<forall>l' op''. tl_ops ?tr l' = Some op'' \<longrightarrow> translog_op_doc op'' = Some d \<longrightarrow>
                     translog_synced_covers ?tr l' \<longrightarrow>
                     translog_op_seq_no op'' \<le> db_local_checkpoint db"
      using prem old cov by blast
    ultimately show "lucene_shows (db_lucene db) d op'"
      using ok by (simp add: engine_store_ok_def lucene_settled_def)
  qed
  show ?thesis
    using u m' b' lb r' ok lc cov' logged settled max'
    by (simp add: engine_store_ok_def)
qed

subsection \<open>The replay of a consistent store\<close>

text \<open>
  The replay applies an operation unless the version map or the commit's
  Lucene has the document at that seqno or later; then the operation is
  stale. Through the replay each document is either as in the commit, which
  supersedes every operation replayed on it so far (\<open>doc_as_commit\<close>), or at
  the replayed operation with the highest seqno so far, which supersedes the
  commit (\<open>doc_at_op\<close>).
\<close>

fun translog_op_version :: "translog_operation \<Rightarrow> live_version_value" where
  "translog_op_version (Translog_index _ s t v _) = Index_version s t v"
| "translog_op_version (Translog_delete _ s t v) = Delete_version s t v"
| "translog_op_version (Translog_no_op _ _) = undefined"

definition translog_replay_op :: "translog_operation \<Rightarrow> replica_operation" where
  "translog_replay_op tlop =
     (case tlop of
        Translog_index d s t v c \<Rightarrow>
          \<lparr>ro_id = d, ro_kind = Replica_index, ro_seq_no = s, ro_primary_term = t,
           ro_origin = Origin_local_translog_recovery, ro_doc_version = v, ro_content = c\<rparr>
      | Translog_delete d s t v \<Rightarrow>
          \<lparr>ro_id = d, ro_kind = Replica_delete, ro_seq_no = s, ro_primary_term = t,
           ro_origin = Origin_local_translog_recovery, ro_doc_version = v,
           ro_content = Doc_deleted\<rparr>
      | Translog_no_op _ _ \<Rightarrow> undefined)"

lemma translog_replay_op_doc:
  assumes "translog_op_doc tlop = Some d"
  shows "ro_id (translog_replay_op tlop) = d"
    and "ro_seq_no (translog_replay_op tlop) = translog_op_seq_no tlop"
    and "origin_is_from_translog (ro_origin (translog_replay_op tlop))"
    and "replay_translog_op tlop e = replay_replica_op (translog_replay_op tlop) e"
    and "lvv_seq_no (translog_op_version tlop) = translog_op_seq_no tlop"
proof -
  from assms obtain s t v where
    "(\<exists>c. tlop = Translog_index d s t v c) \<or> tlop = Translog_delete d s t v"
    by (cases tlop) auto
  then show "ro_id (translog_replay_op tlop) = d"
    and "ro_seq_no (translog_replay_op tlop) = translog_op_seq_no tlop"
    and "origin_is_from_translog (ro_origin (translog_replay_op tlop))"
    and "replay_translog_op tlop e = replay_replica_op (translog_replay_op tlop) e"
    and "lvv_seq_no (translog_op_version tlop) = translog_op_seq_no tlop"
    by (auto simp: translog_replay_op_def origin_is_from_translog_def replay_translog_op_def)
qed

lemma replay_translog_op_no_op:
  "translog_op_doc tlop = None \<Longrightarrow>
   res_version_map (replay_translog_op tlop e) = res_version_map e
   \<and> res_lucene (replay_translog_op tlop e) = res_lucene e"
  by (cases tlop) (simp_all add: replay_translog_op_def)

lemma replay_outcome_fresh:
  assumes "\<not> lcp_has_processed (res_lcp e) (ro_seq_no op)" and "ro_seq_no op \<le> res_msu e"
  shows "replay_outcome e op =
           (if replay_compare (res_version_map e) (res_lucene e) op = Op_stale_or_equal
            then Replica_stale else Replica_apply)"
proof -
  have "\<not> msu_allows_append_only (res_msu e) (res_lcp e)"
    using assms by (auto simp: msu_allows_append_only_def lcp_has_processed_def)
  then show ?thesis
    using assms(1) by (simp add: replay_outcome_def has_been_processed_before_def)
qed

definition doc_superseded :: "replica_engine_state \<Rightarrow> document_id \<Rightarrow> seq_no \<Rightarrow> bool" where
  "doc_superseded e d s \<longleftrightarrow>
     (\<exists>v. resolve_doc_version (res_version_map e) (res_lucene e) d = Some v \<and> s \<le> lvv_seq_no v)"

lemma replay_doc_op_effect:
  assumes doc: "translog_op_doc tlop = Some d"
    and fresh: "\<not> lcp_has_processed (res_lcp e) (translog_op_seq_no tlop)"
    and msu: "translog_op_seq_no tlop \<le> res_msu e"
  shows "doc_superseded e d (translog_op_seq_no tlop) \<Longrightarrow>
           res_version_map (replay_translog_op tlop e) = res_version_map e
           \<and> res_lucene (replay_translog_op tlop e) = res_lucene e"
    and "\<not> doc_superseded e d (translog_op_seq_no tlop) \<Longrightarrow>
           lvm_get (res_version_map (replay_translog_op tlop e)) d = Some (translog_op_version tlop)
           \<and> lucene_shows (res_lucene (replay_translog_op tlop e)) d tlop"
    and "d' \<noteq> d \<Longrightarrow>
           lvm_get (res_version_map (replay_translog_op tlop e)) d' = lvm_get (res_version_map e) d'"
proof -
  let ?op = "translog_replay_op tlop"
  note f = translog_replay_op_doc[OF doc]
  have cmp: "replay_compare (res_version_map e) (res_lucene e) ?op = Op_stale_or_equal
               \<longleftrightarrow> doc_superseded e d (translog_op_seq_no tlop)"
    by (auto simp: replay_compare_def doc_superseded_def f(1,2) split: option.splits)
  have out: "replay_outcome e ?op =
               (if doc_superseded e d (translog_op_seq_no tlop) then Replica_stale else Replica_apply)"
    using replay_outcome_fresh[of e ?op] fresh msu cmp by (simp add: f(2))
  have stale_eq: "res_version_map (replay_replica_op ?op e) = res_version_map e
                  \<and> res_lucene (replay_replica_op ?op e) = res_lucene e"
    if "replay_outcome e ?op = Replica_stale"
    using that f(3)
    by (simp add: replay_replica_op_def replica_mark_persisted_from_translog_def
                  mark_replica_seq_processed_def replica_add_to_translog_def)
  have apply_eq: "replay_replica_op ?op e = apply_replica_op ?op e"
    if "replay_outcome e ?op = Replica_apply"
    using that by (simp add: replay_replica_op_def)
  show "res_version_map (replay_translog_op tlop e) = res_version_map e
        \<and> res_lucene (replay_translog_op tlop e) = res_lucene e"
    if sup: "doc_superseded e d (translog_op_seq_no tlop)"
  proof -
    from sup out have o: "replay_outcome e ?op = Replica_stale" by simp
    show ?thesis using stale_eq[OF o] by (simp add: f(4))
  qed
  show "lvm_get (res_version_map (replay_translog_op tlop e)) d = Some (translog_op_version tlop)
        \<and> lucene_shows (res_lucene (replay_translog_op tlop e)) d tlop"
    if ns: "\<not> doc_superseded e d (translog_op_seq_no tlop)"
  proof -
    from ns out have o: "replay_outcome e ?op = Replica_apply" by simp
    have eq: "replay_translog_op tlop e = apply_replica_op ?op e"
      using apply_eq[OF o] by (simp add: f(4))
    show ?thesis
      using eq doc
      by (cases tlop)
         (simp_all add: apply_replica_op_store translog_replay_op_def lvm_get_put_same
                        lucene_shows_def lucene_index_doc_def lucene_index_def lucene_delete_def)
  qed
  show "lvm_get (res_version_map (replay_translog_op tlop e)) d' = lvm_get (res_version_map e) d'"
    if ne: "d' \<noteq> d"
  proof (cases "doc_superseded e d (translog_op_seq_no tlop)")
    case True
    with out have o: "replay_outcome e ?op = Replica_stale" by simp
    show ?thesis using stale_eq[OF o] by (simp add: f(4))
  next
    case False
    with out have o: "replay_outcome e ?op = Replica_apply" by simp
    have eq: "replay_translog_op tlop e = apply_replica_op ?op e"
      using apply_eq[OF o] by (simp add: f(4))
    show ?thesis
      using eq doc ne
      by (cases tlop)
         (simp_all add: apply_replica_op_store translog_replay_op_def lvm_get_other_updates)
  qed
qed

definition doc_as_commit ::
  "durable_baseline \<Rightarrow> translog_location set \<Rightarrow> replica_engine_state \<Rightarrow> document_id \<Rightarrow> bool"
  where
  "doc_as_commit db P e d \<longleftrightarrow>
     lvm_get (res_version_map e) d = None
     \<and> lucene_docs (res_lucene e) d = lucene_docs (db_lucene db) d
     \<and> lucene_meta (res_lucene e) d = lucene_meta (db_lucene db) d
     \<and> (\<forall>l \<in> P. \<forall>op. tl_ops (db_translog db) l = Some op \<longrightarrow> translog_op_doc op = Some d \<longrightarrow>
          (\<exists>m. lucene_meta (db_lucene db) d = Some m \<and> translog_op_seq_no op \<le> ldm_seq_no m))"

definition doc_at_op ::
  "durable_baseline \<Rightarrow> translog_location set \<Rightarrow> replica_engine_state \<Rightarrow> document_id \<Rightarrow>
     translog_location \<Rightarrow> translog_operation \<Rightarrow> bool"
  where
  "doc_at_op db P e d l op \<longleftrightarrow>
     l \<in> P \<and> tl_ops (db_translog db) l = Some op \<and> translog_op_doc op = Some d
     \<and> lvm_get (res_version_map e) d = Some (translog_op_version op)
     \<and> lucene_shows (res_lucene e) d op
     \<and> (\<forall>l' \<in> P. \<forall>op'. tl_ops (db_translog db) l' = Some op' \<longrightarrow> translog_op_doc op' = Some d \<longrightarrow>
          translog_op_seq_no op' \<le> translog_op_seq_no op)
     \<and> (\<forall>m. lucene_meta (db_lucene db) d = Some m \<longrightarrow> ldm_seq_no m \<le> translog_op_seq_no op)"

definition replay_doc_ok ::
  "durable_baseline \<Rightarrow> translog_location set \<Rightarrow> replica_engine_state \<Rightarrow> document_id \<Rightarrow> bool"
  where
  "replay_doc_ok db P e d \<longleftrightarrow> doc_as_commit db P e d \<or> (\<exists>l op. doc_at_op db P e d l op)"

lemma replay_doc_frame:
  assumes ok: "replay_doc_ok db P e d"
    and m: "lvm_get (res_version_map e') d = lvm_get (res_version_map e) d"
    and docs: "lucene_docs (res_lucene e') d = lucene_docs (res_lucene e) d"
    and meta: "lucene_meta (res_lucene e') d = lucene_meta (res_lucene e) d"
    and other: "\<forall>op. tl_ops (db_translog db) l = Some op \<longrightarrow> translog_op_doc op \<noteq> Some d"
  shows "replay_doc_ok db (insert l P) e' d"
proof -
  have sh: "lucene_shows (res_lucene e') d x = lucene_shows (res_lucene e) d x" for x
    using docs meta by (rule lucene_shows_cong)
  from ok show ?thesis
    unfolding replay_doc_ok_def
  proof (elim disjE exE)
    assume "doc_as_commit db P e d"
    then have "doc_as_commit db (insert l P) e' d"
      using m docs meta other by (auto simp: doc_as_commit_def)
    then show "doc_as_commit db (insert l P) e' d \<or> (\<exists>l' op. doc_at_op db (insert l P) e' d l' op)"
      by blast
  next
    fix l0 op0
    assume "doc_at_op db P e d l0 op0"
    then have "doc_at_op db (insert l P) e' d l0 op0"
      using m sh other by (auto simp: doc_at_op_def)
    then show "doc_as_commit db (insert l P) e' d \<or> (\<exists>l' op. doc_at_op db (insert l P) e' d l' op)"
      by blast
  qed
qed

lemma replay_doc_step_same:
  assumes ok: "replay_doc_ok db P e d"
    and l: "tl_ops (db_translog db) l = Some op" and doc: "translog_op_doc op = Some d"
    and fresh: "\<not> lcp_has_processed (res_lcp e) (translog_op_seq_no op)"
    and msu: "translog_op_seq_no op \<le> res_msu e"
  shows "replay_doc_ok db (insert l P) (replay_translog_op op e) d"
proof -
  let ?e' = "replay_translog_op op e" and ?s = "translog_op_seq_no op"
  note eff = replay_doc_op_effect[OF doc fresh msu]
  have new_at: "doc_at_op db (insert l P) ?e' d l op"
    if ns: "\<not> doc_superseded e d ?s"
      and older: "\<forall>l' \<in> P. \<forall>op'. tl_ops (db_translog db) l' = Some op' \<longrightarrow>
                    translog_op_doc op' = Some d \<longrightarrow> translog_op_seq_no op' \<le> ?s"
      and meta: "\<forall>m. lucene_meta (db_lucene db) d = Some m \<longrightarrow> ldm_seq_no m \<le> ?s"
    using eff(2)[OF ns] l doc older meta by (auto simp: doc_at_op_def)
  from ok show ?thesis
    unfolding replay_doc_ok_def
  proof (elim disjE exE)
    assume a: "doc_as_commit db P e d"
    then have res: "resolve_doc_version (res_version_map e) (res_lucene e) d =
                      lucene_version_of (db_lucene db) d"
      by (simp add: doc_as_commit_def resolve_doc_version_def lucene_version_of_def)
    show "doc_as_commit db (insert l P) ?e' d \<or> (\<exists>l' op'. doc_at_op db (insert l P) ?e' d l' op')"
    proof (cases "doc_superseded e d ?s")
      case True
      then obtain m where m: "lucene_meta (db_lucene db) d = Some m" "?s \<le> ldm_seq_no m"
        by (auto simp: doc_superseded_def res lucene_version_of_def split: option.splits)
      have "doc_as_commit db (insert l P) ?e' d"
        using a eff(1)[OF True] m l doc by (auto simp: doc_as_commit_def)
      then show ?thesis by blast
    next
      case False
      have ltm: "ldm_seq_no m < ?s" if "lucene_meta (db_lucene db) d = Some m" for m
        using False that by (auto simp: doc_superseded_def res lucene_version_of_def)
      have meta: "\<forall>m. lucene_meta (db_lucene db) d = Some m \<longrightarrow> ldm_seq_no m \<le> ?s"
        using ltm by (auto intro: less_imp_le)
      have older: "\<forall>l' \<in> P. \<forall>op'. tl_ops (db_translog db) l' = Some op' \<longrightarrow>
                     translog_op_doc op' = Some d \<longrightarrow> translog_op_seq_no op' \<le> ?s"
      proof (intro ballI allI impI)
        fix l' op'
        assume "l' \<in> P" "tl_ops (db_translog db) l' = Some op'" "translog_op_doc op' = Some d"
        with a obtain m where "lucene_meta (db_lucene db) d = Some m"
          "translog_op_seq_no op' \<le> ldm_seq_no m"
          by (auto simp: doc_as_commit_def)
        with ltm show "translog_op_seq_no op' \<le> ?s" by fastforce
      qed
      show ?thesis using new_at[OF False older meta] by blast
    qed
  next
    fix l0 op0
    assume b: "doc_at_op db P e d l0 op0"
    then have res: "resolve_doc_version (res_version_map e) (res_lucene e) d =
                      Some (translog_op_version op0)"
      and doc0: "translog_op_doc op0 = Some d"
      by (simp_all add: doc_at_op_def resolve_doc_version_def)
    have lvv0: "lvv_seq_no (translog_op_version op0) = translog_op_seq_no op0"
      by (rule translog_replay_op_doc(5)[OF doc0])
    show "doc_as_commit db (insert l P) ?e' d \<or> (\<exists>l' op'. doc_at_op db (insert l P) ?e' d l' op')"
    proof (cases "doc_superseded e d ?s")
      case True
      then have le: "?s \<le> translog_op_seq_no op0" by (simp add: doc_superseded_def res lvv0)
      have "doc_at_op db (insert l P) ?e' d l0 op0"
        using b eff(1)[OF True] le l doc by (auto simp: doc_at_op_def)
      then show ?thesis by blast
    next
      case False
      then have lt: "translog_op_seq_no op0 < ?s" by (simp add: doc_superseded_def res lvv0)
      have older: "\<forall>l' \<in> P. \<forall>op'. tl_ops (db_translog db) l' = Some op' \<longrightarrow>
                     translog_op_doc op' = Some d \<longrightarrow> translog_op_seq_no op' \<le> ?s"
        using b lt by (fastforce simp: doc_at_op_def)
      have meta: "\<forall>m. lucene_meta (db_lucene db) d = Some m \<longrightarrow> ldm_seq_no m \<le> ?s"
        using b lt by (fastforce simp: doc_at_op_def)
      show ?thesis using new_at[OF False older meta] by blast
    qed
  qed
qed

definition replay_inv ::
  "durable_baseline \<Rightarrow> seq_no \<Rightarrow> translog_location set \<Rightarrow> replica_engine_state \<Rightarrow> bool"
  where
  "replay_inv db M P e \<longleftrightarrow>
     lcp_bounded (res_lcp e)
     \<and> (\<forall>x. lcp_has_processed (res_lcp e) x \<longleftrightarrow>
          x \<le> db_local_checkpoint db
          \<or> (\<exists>l \<in> P. \<exists>op. tl_ops (db_translog db) l = Some op \<and> translog_op_seq_no op = x))
     \<and> res_msu e = M
     \<and> db_max_seq_no db \<le> lcp_max_seq_no (res_lcp e)
     \<and> (\<forall>l \<in> P. \<forall>op. tl_ops (db_translog db) l = Some op \<longrightarrow>
          translog_op_seq_no op \<le> lcp_max_seq_no (res_lcp e))
     \<and> (\<forall>d. replay_doc_ok db P e d)"

lemma replay_inv_step:
  assumes inv: "replay_inv db M P e" and u: "translog_seqnos_unique (db_translog db)"
    and l: "tl_ops (db_translog db) l = Some op" and nl: "l \<notin> P"
    and gt: "db_local_checkpoint db < translog_op_seq_no op" and le: "translog_op_seq_no op \<le> M"
  shows "replay_inv db M (insert l P) (replay_translog_op op e)"
proof -
  let ?e' = "replay_translog_op op e"
  have b: "lcp_bounded (res_lcp e)" using inv by (simp add: replay_inv_def)
  note lf = replay_translog_op_lcp_facts[OF b]
  have fresh: "\<not> lcp_has_processed (res_lcp e) (translog_op_seq_no op)"
  proof
    assume "lcp_has_processed (res_lcp e) (translog_op_seq_no op)"
    with inv gt obtain l' op' where l': "l' \<in> P" "tl_ops (db_translog db) l' = Some op'"
      "translog_op_seq_no op' = translog_op_seq_no op"
      by (auto simp: replay_inv_def)
    with u l have "l' = l" by (auto simp: translog_seqnos_unique_def)
    with l'(1) nl show False by simp
  qed
  have msu: "translog_op_seq_no op \<le> res_msu e" using inv le by (simp add: replay_inv_def)
  have docs: "\<forall>d. replay_doc_ok db (insert l P) ?e' d"
  proof
    fix d
    have ok: "replay_doc_ok db P e d" using inv by (simp add: replay_inv_def)
    show "replay_doc_ok db (insert l P) ?e' d"
    proof (cases "translog_op_doc op = Some d")
      case True
      then show ?thesis by (rule replay_doc_step_same[OF ok l _ fresh msu])
    next
      case False
      show ?thesis
      proof (rule replay_doc_frame[OF ok])
        show "lvm_get (res_version_map ?e') d = lvm_get (res_version_map e) d"
        proof (cases "translog_op_doc op")
          case None
          then show ?thesis using replay_translog_op_no_op[OF None, of e] by simp
        next
          case (Some d')
          with False have "d \<noteq> d'" by simp
          then show ?thesis by (rule replay_doc_op_effect(3)[OF Some fresh msu])
        qed
        show "lucene_docs (res_lucene ?e') d = lucene_docs (res_lucene e) d"
          "lucene_meta (res_lucene ?e') d = lucene_meta (res_lucene e) d"
          using replay_translog_op_lucene_other[OF False] by simp_all
        show "\<forall>op'. tl_ops (db_translog db) l = Some op' \<longrightarrow> translog_op_doc op' \<noteq> Some d"
          using l False by simp
      qed
    qed
  qed
  have proc: "\<forall>x. lcp_has_processed (res_lcp ?e') x \<longleftrightarrow>
                x \<le> db_local_checkpoint db
                \<or> (\<exists>l' \<in> insert l P. \<exists>op'. tl_ops (db_translog db) l' = Some op'
                     \<and> translog_op_seq_no op' = x)"
    using inv lf(1) l by (auto simp: replay_inv_def)
  have mono: "lcp_max_seq_no (res_lcp e) \<le> lcp_max_seq_no (res_lcp ?e')" by (rule lf(3))
  have mx: "db_max_seq_no db \<le> lcp_max_seq_no (res_lcp ?e')"
  proof -
    have "db_max_seq_no db \<le> lcp_max_seq_no (res_lcp e)" using inv by (simp add: replay_inv_def)
    then show ?thesis using mono by (rule order_trans)
  qed
  have seqs: "\<forall>l' \<in> insert l P. \<forall>op'. tl_ops (db_translog db) l' = Some op' \<longrightarrow>
                translog_op_seq_no op' \<le> lcp_max_seq_no (res_lcp ?e')"
  proof (intro ballI allI impI)
    fix l' op'
    assume l'P: "l' \<in> insert l P" and l': "tl_ops (db_translog db) l' = Some op'"
    show "translog_op_seq_no op' \<le> lcp_max_seq_no (res_lcp ?e')"
    proof (cases "l' = l")
      case True
      with l l' have "op' = op" by simp
      then show ?thesis using lf(4) by simp
    next
      case False
      with l'P have "l' \<in> P" by simp
      with inv l' have "translog_op_seq_no op' \<le> lcp_max_seq_no (res_lcp e)"
        by (simp add: replay_inv_def)
      then show ?thesis using mono by (rule order_trans)
    qed
  qed
  show ?thesis using lf(2) proc lf(5) inv mx seqs docs by (simp add: replay_inv_def)
qed

lemma replay_inv_fold:
  assumes "replay_inv db M P e" and u: "translog_seqnos_unique (db_translog db)"
    and "\<forall>l \<in> set Q. \<exists>op. tl_ops (db_translog db) l = Some op
           \<and> db_local_checkpoint db < translog_op_seq_no op \<and> translog_op_seq_no op \<le> M"
    and "distinct Q" and "set Q \<inter> P = {}"
  shows "replay_inv db M (set Q \<union> P) (replay_fold (db_translog db) Q e)"
  using assms(1,3-5)
proof (induction Q arbitrary: P e)
  case Nil
  then show ?case by simp
next
  case (Cons l Q)
  from Cons.prems(2) obtain op where l: "tl_ops (db_translog db) l = Some op"
    and gt: "db_local_checkpoint db < translog_op_seq_no op" and le: "translog_op_seq_no op \<le> M"
    by auto
  have nl: "l \<notin> P" using Cons.prems(4) by simp
  have step: "replay_inv db M (insert l P) (replay_translog_op op e)"
    by (rule replay_inv_step[OF Cons.prems(1) u l nl gt le])
  have "replay_inv db M (set Q \<union> insert l P)
          (replay_fold (db_translog db) Q (replay_translog_op op e))"
    by (rule Cons.IH[OF step]) (use Cons.prems(2-4) in auto)
  then show ?case using l by simp
qed

lemma fold_seq_max_ge:
  "m0 \<le> fold (\<lambda>loc m. case tl_ops tr loc of None \<Rightarrow> m
                       | Some tlop \<Rightarrow> max m (translog_op_seq_no tlop)) locs m0"
proof (induction locs arbitrary: m0)
  case Nil
  then show ?case by simp
next
  case (Cons a locs)
  let ?c = "case tl_ops tr a of None \<Rightarrow> m0 | Some tlop \<Rightarrow> max m0 (translog_op_seq_no tlop)"
  have "m0 \<le> ?c" by (simp split: option.splits)
  also have "?c \<le> fold (\<lambda>loc m. case tl_ops tr loc of None \<Rightarrow> m
                                 | Some tlop \<Rightarrow> max m (translog_op_seq_no tlop)) locs ?c"
    by (rule Cons.IH)
  finally show ?case by simp
qed

lemma fold_seq_max_ge_op:
  assumes "l \<in> set locs" and "tl_ops tr l = Some tlop"
  shows "translog_op_seq_no tlop \<le>
           fold (\<lambda>loc m. case tl_ops tr loc of None \<Rightarrow> m
                          | Some tlop \<Rightarrow> max m (translog_op_seq_no tlop)) locs m0"
  using assms
proof (induction locs arbitrary: m0)
  case Nil
  then show ?case by simp
next
  case (Cons a locs)
  let ?c = "case tl_ops tr a of None \<Rightarrow> m0 | Some tlop \<Rightarrow> max m0 (translog_op_seq_no tlop)"
  show ?case
  proof (cases "l = a")
    case True
    with Cons.prems(2) have "translog_op_seq_no tlop \<le> ?c" by simp
    also have "?c \<le> fold (\<lambda>loc m. case tl_ops tr loc of None \<Rightarrow> m
                                   | Some tlop \<Rightarrow> max m (translog_op_seq_no tlop)) locs ?c"
      by (rule fold_seq_max_ge)
    finally show ?thesis by simp
  next
    case False
    with Cons.prems(1) have "l \<in> set locs" by simp
    then have "translog_op_seq_no tlop \<le>
                 fold (\<lambda>loc m. case tl_ops tr loc of None \<Rightarrow> m
                                | Some tlop \<Rightarrow> max m (translog_op_seq_no tlop)) locs ?c"
      by (rule Cons.IH[OF _ Cons.prems(2)])
    then show ?thesis by simp
  qed
qed

lemma replay_inv_initial:
  assumes "store_consistent db"
  shows "replay_inv db (replay_max_seq_no db locs) {} (store_engine db locs)"
  using assms
  by (simp add: replay_inv_def store_consistent_def store_engine_def store_lcp_def lcp_bounded_def
                lcp_has_processed_def replay_doc_ok_def doc_as_commit_def lvm_get_def
                lvm_get_for_write_def lvm_initial_def version_lookup_empty_def)

lemma restart_engine_inv:
  assumes sc: "store_consistent db" and dl: "distinct locs"
    and sl: "set locs = store_replay_locations db"
  shows "replay_inv db (replay_max_seq_no db locs) (store_replay_locations db)
           (restart_engine db locs)"
proof -
  have u: "translog_seqnos_unique (db_translog db)" using sc by (simp add: store_consistent_def)
  have locs: "\<forall>l \<in> set locs. \<exists>op. tl_ops (db_translog db) l = Some op
                \<and> db_local_checkpoint db < translog_op_seq_no op
                \<and> translog_op_seq_no op \<le> replay_max_seq_no db locs"
  proof
    fix l
    assume l: "l \<in> set locs"
    with sl obtain op where op: "tl_ops (db_translog db) l = Some op"
      "db_local_checkpoint db < translog_op_seq_no op"
      by (auto simp: store_replay_locations_def)
    moreover have "translog_op_seq_no op \<le> replay_max_seq_no db locs"
      unfolding replay_max_seq_no_def by (rule fold_seq_max_ge_op[OF l op(1)])
    ultimately show "\<exists>op. tl_ops (db_translog db) l = Some op
                       \<and> db_local_checkpoint db < translog_op_seq_no op
                       \<and> translog_op_seq_no op \<le> replay_max_seq_no db locs"
      by blast
  qed
  have "replay_inv db (replay_max_seq_no db locs) (set locs \<union> {})
          (replay_fold (db_translog db) locs (store_engine db locs))"
    by (rule replay_inv_fold[OF replay_inv_initial[OF sc] u locs dl]) simp
  then show ?thesis using sl by (simp add: restart_engine_replay_fold)
qed

subsection \<open>What the restarted engine shows\<close>

lemma replay_final_shows:
  assumes sc: "store_consistent db"
    and inv: "replay_inv db M (store_replay_locations db) e"
    and lat: "latest_op (db_translog db) d op"
  shows "lucene_shows (res_lucene e) d op"
    and "lvm_get (res_version_map e) d = None
         \<or> lvm_get (res_version_map e) d = Some (translog_op_version op)"
proof -
  let ?T = "db_translog db" and ?L = "db_lucene db" and ?lc = "db_local_checkpoint db"
  let ?P = "store_replay_locations db"
  from lat obtain l where l: "tl_ops ?T l = Some op" and dop: "translog_op_doc op = Some d"
    and top: "\<forall>l' op'. tl_ops ?T l' = Some op' \<longrightarrow> translog_op_doc op' = Some d \<longrightarrow>
                translog_op_seq_no op' \<le> translog_op_seq_no op"
    by (auto simp: latest_op_def)
  have u: "translog_seqnos_unique ?T" and lg: "lucene_logged ?L ?T"
    and st: "lucene_settled ?L ?T ?lc"
    using sc by (simp_all add: store_consistent_def)
  have ok: "replay_doc_ok db ?P e d" using inv by (simp add: replay_inv_def)
  have same: "op' = op" if "tl_ops ?T l' = Some op'"
    "translog_op_seq_no op' = translog_op_seq_no op" for l' op'
  proof -
    from u that l have "l' = l" by (auto simp: translog_seqnos_unique_def)
    with that l show ?thesis by simp
  qed
  have "lucene_shows (res_lucene e) d op
        \<and> (lvm_get (res_version_map e) d = None
           \<or> lvm_get (res_version_map e) d = Some (translog_op_version op))"
  proof (cases "?lc < translog_op_seq_no op")
    case True
    then have lP: "l \<in> ?P" using l by (auto simp: store_replay_locations_def)
    from ok show ?thesis
      unfolding replay_doc_ok_def
    proof (elim disjE exE)
      assume a: "doc_as_commit db ?P e d"
      then obtain m where m: "lucene_meta ?L d = Some m" "translog_op_seq_no op \<le> ldm_seq_no m"
        using lP l dop by (auto simp: doc_as_commit_def)
      from lg m(1) have "\<exists>l' c. tl_ops ?T l' =
               Some (Translog_index d (ldm_seq_no m) (ldm_primary_term m) (ldm_version m) c)
             \<and> translog_synced_covers ?T l' \<and> lucene_docs ?L d = Some c"
        unfolding lucene_logged_def by blast
      then obtain l' c where
        l': "tl_ops ?T l' =
               Some (Translog_index d (ldm_seq_no m) (ldm_primary_term m) (ldm_version m) c)"
        and dc: "lucene_docs ?L d = Some c"
        by blast
      have "ldm_seq_no m \<le> translog_op_seq_no op" using top l' by fastforce
      with m(2) have "ldm_seq_no m = translog_op_seq_no op" by simp
      with l' same have opeq:
        "op = Translog_index d (ldm_seq_no m) (ldm_primary_term m) (ldm_version m) c"
        by fastforce
      have "lucene_shows ?L d op" using m(1) dc opeq by (cases m) (simp add: lucene_shows_def)
      then have "lucene_shows (res_lucene e) d op"
        using a lucene_shows_cong[of "res_lucene e" d ?L op] by (simp add: doc_as_commit_def)
      then show ?thesis using a by (simp add: doc_as_commit_def)
    next
      fix l0 op0
      assume b: "doc_at_op db ?P e d l0 op0"
      then have l0: "tl_ops ?T l0 = Some op0" "translog_op_doc op0 = Some d"
        and le: "translog_op_seq_no op \<le> translog_op_seq_no op0"
        using lP l dop by (auto simp: doc_at_op_def)
      have "translog_op_seq_no op0 \<le> translog_op_seq_no op" using top l0 by blast
      with le have "translog_op_seq_no op0 = translog_op_seq_no op" by simp
      with l0(1) have "op0 = op" by (rule same)
      then show ?thesis using b by (simp add: doc_at_op_def)
    qed
  next
    case False
    have noP: "translog_op_doc op' \<noteq> Some d" if "l' \<in> ?P" "tl_ops ?T l' = Some op'" for l' op'
    proof
      assume "translog_op_doc op' = Some d"
      with top that(2) have "translog_op_seq_no op' \<le> translog_op_seq_no op" by blast
      moreover from that have "?lc < translog_op_seq_no op'"
        by (auto simp: store_replay_locations_def)
      ultimately show False using False by simp
    qed
    have a: "doc_as_commit db ?P e d"
      using ok noP by (auto simp: replay_doc_ok_def doc_at_op_def)
    have lat_up: "latest_upto ?T d ?lc op" using lat False by (simp add: latest_op_upto)
    have prem: "\<forall>l' op'. tl_ops ?T l' = Some op' \<longrightarrow> translog_op_doc op' = Some d \<longrightarrow>
                  translog_synced_covers ?T l' \<longrightarrow> translog_op_seq_no op' \<le> ?lc"
      using top False by force
    have "lucene_shows ?L d op" using st lat_up prem unfolding lucene_settled_def by blast
    then show ?thesis
      using a lucene_shows_cong[of "res_lucene e" d ?L op] by (simp add: doc_as_commit_def)
  qed
  then show "lucene_shows (res_lucene e) d op"
    and "lvm_get (res_version_map e) d = None
         \<or> lvm_get (res_version_map e) d = Some (translog_op_version op)"
    by blast+
qed

lemma replay_final_no_doc:
  assumes sc: "store_consistent db" and inv: "replay_inv db M P e"
    and no: "\<forall>l op. tl_ops (db_translog db) l = Some op \<longrightarrow> translog_op_doc op \<noteq> Some d"
  shows "lucene_docs (res_lucene e) d = None" and "lucene_meta (res_lucene e) d = None"
    and "lvm_get (res_version_map e) d = None"
proof -
  have ok: "replay_doc_ok db P e d" using inv by (simp add: replay_inv_def)
  then have a: "doc_as_commit db P e d" using no by (auto simp: replay_doc_ok_def doc_at_op_def)
  have lg: "lucene_logged (db_lucene db) (db_translog db)" using sc by (simp add: store_consistent_def)
  have meta: "lucene_meta (db_lucene db) d = None"
  proof (rule ccontr)
    assume "lucene_meta (db_lucene db) d \<noteq> None"
    then obtain m where "lucene_meta (db_lucene db) d = Some m" by blast
    with lg have "\<exists>l c. tl_ops (db_translog db) l =
        Some (Translog_index d (ldm_seq_no m) (ldm_primary_term m) (ldm_version m) c)"
      unfolding lucene_logged_def by blast
    with no show False by fastforce
  qed
  have docs: "lucene_docs (db_lucene db) d = None" using lg meta by (simp add: lucene_logged_def)
  show "lucene_docs (res_lucene e) d = None" "lucene_meta (res_lucene e) d = None"
    "lvm_get (res_version_map e) d = None"
    using a meta docs by (simp_all add: doc_as_commit_def)
qed

lemma restart_engine_reflects:
  assumes sc: "store_consistent db" and dl: "distinct locs"
    and sl: "set locs = store_replay_locations db"
  shows "lucene_reflects (res_lucene (restart_engine db locs)) (db_translog db)"
  using replay_final_shows(1)[OF sc restart_engine_inv[OF sc dl sl]]
    replay_final_no_doc(1,2)[OF sc restart_engine_inv[OF sc dl sl]]
  unfolding lucene_reflects_def by blast

lemma restart_engine_seqs:
  assumes sc: "store_consistent db" and dl: "distinct locs"
    and sl: "set locs = store_replay_locations db"
    and l: "tl_ops (db_translog db) l = Some op"
  shows "translog_op_seq_no op \<le> lcp_max_seq_no (res_lcp (restart_engine db locs))"
proof (cases "db_local_checkpoint db < translog_op_seq_no op")
  case True
  then have "l \<in> store_replay_locations db" using l by (auto simp: store_replay_locations_def)
  then show ?thesis using restart_engine_inv[OF sc dl sl] l by (auto simp: replay_inv_def)
next
  case False
  have "db_local_checkpoint db \<le> db_max_seq_no db" using sc by (simp add: store_consistent_def)
  moreover have "db_max_seq_no db \<le> lcp_max_seq_no (res_lcp (restart_engine db locs))"
    using restart_engine_inv[OF sc dl sl] by (simp add: replay_inv_def)
  ultimately show ?thesis using False by simp
qed

lemma restarted_primary_fields:
  "pes_version_map (restarted_primary db locs) = res_version_map (restart_engine db locs)"
  "pes_lucene (restarted_primary db locs) = res_lucene (restart_engine db locs)"
  "pes_lcp (restarted_primary db locs) = res_lcp (restart_engine db locs)"
  "pes_translog (restarted_primary db locs) = translog_reopen (db_translog db)"
  by (simp_all add: restarted_primary_def engine_of_replica_def restart_engine_replay_fold
                    replay_fold_translog store_engine_def)

lemma restart_engine_store_ok:
  assumes sc: "store_consistent db" and dl: "distinct locs"
    and sl: "set locs = store_replay_locations db"
  shows "engine_store_ok
           ((restarted_primary db locs)\<lparr>
              pes_lcp := fill_seq_no_gaps_lcp (pes_lcp (restarted_primary db locs))\<rparr>)
           (primary_commit (restarted_primary db locs))"
proof -
  let ?T = "db_translog db" and ?e = "restart_engine db locs" and ?p = "restarted_primary db locs"
  let ?c = "primary_commit ?p"
  note p = restarted_primary_fields[of db locs]
  have inv: "replay_inv db (replay_max_seq_no db locs) (store_replay_locations db) ?e"
    by (rule restart_engine_inv[OF sc dl sl])
  have u: "translog_seqnos_unique ?T" and b: "translog_bounded ?T" and cl: "translog_closed ?T"
    using sc by (simp_all add: store_consistent_def)
  have lb: "lcp_bounded (res_lcp ?e)" using inv by (simp add: replay_inv_def)
  have refl: "lucene_reflects (res_lucene ?e) ?T" by (rule restart_engine_reflects[OF sc dl sl])
  have ops: "tl_ops (translog_reopen ?T) = tl_ops ?T" by simp
  have u': "translog_seqnos_unique (translog_reopen ?T)"
    using u by (simp add: translog_seqnos_unique_def)
  have m': "translog_seqs_at_most (translog_reopen ?T) (lcp_max_seq_no (res_lcp ?e))"
    using restart_engine_seqs[OF sc dl sl] by (auto simp: translog_seqs_at_most_def)
  have b': "translog_bounded (translog_reopen ?T)" using b by (rule translog_bounded_reopen)
  have cl': "translog_closed (translog_reopen ?T)" using cl by (rule translog_closed_reopen)
  have fin: "finite (dom (tl_ops ?T))" using b by (simp add: translog_bounded_def)
  have refl': "lucene_reflects (res_lucene ?e) (translog_reopen ?T)"
    using refl lucene_reflects_same_ops[OF ops] by simp
  have c_lucene: "lucene_docs (db_lucene ?c) = lucene_docs (res_lucene ?e)"
    "lucene_meta (db_lucene ?c) = lucene_meta (res_lucene ?e)"
    by (simp_all add: primary_commit_def capture_baseline_def lucene_flush_def Let_def p)
  have c_fields: "db_local_checkpoint ?c = lcp_processed_checkpoint (res_lcp ?e)"
    "db_max_seq_no ?c = lcp_max_seq_no (res_lcp ?e)"
    by (simp_all add: primary_commit_def capture_baseline_def p)
  have bnd: "lcp_processed_checkpoint (res_lcp ?e) \<le> lcp_max_seq_no (res_lcp ?e)"
    using lb by (simp add: lcp_bounded_def)
  have logged: "lucene_logged (db_lucene ?c) (translog_reopen ?T)"
    using lucene_reflects_logged[OF refl fin ops cl'] lucene_logged_cong[OF c_lucene] by simp
  have settled: "lucene_settled (db_lucene ?c) (translog_reopen ?T) (db_local_checkpoint ?c)"
    unfolding lucene_settled_def
  proof (intro allI impI)
    fix d op
    assume lat: "latest_upto (translog_reopen ?T) d (db_local_checkpoint ?c) op"
      and prem: "\<forall>l' op'. tl_ops (translog_reopen ?T) l' = Some op' \<longrightarrow>
                   translog_op_doc op' = Some d \<longrightarrow>
                   translog_synced_covers (translog_reopen ?T) l' \<longrightarrow>
                   translog_op_seq_no op' \<le> db_local_checkpoint ?c"
    have "latest_op ?T d op"
      unfolding latest_op_def
    proof (intro conjI allI impI)
      show "\<exists>l. tl_ops ?T l = Some op" "translog_op_doc op = Some d"
        using lat by (auto simp: latest_upto_def)
      fix l' op'
      assume h: "tl_ops ?T l' = Some op'" "translog_op_doc op' = Some d"
      have "translog_synced_covers (translog_reopen ?T) l'"
        using cl h(1) by (auto simp: translog_closed_def)
      with h prem have "translog_op_seq_no op' \<le> db_local_checkpoint ?c" by simp
      with h lat show "translog_op_seq_no op' \<le> translog_op_seq_no op"
        by (auto simp: latest_upto_def)
    qed
    with refl have "lucene_shows (res_lucene ?e) d op" by (simp add: lucene_reflects_def)
    then show "lucene_shows (db_lucene ?c) d op"
      using lucene_shows_cong[of "db_lucene ?c" d "res_lucene ?e"] c_lucene by simp
  qed
  have cov: "\<forall>l op. tl_ops (translog_reopen ?T) l = Some op \<longrightarrow>
               translog_op_seq_no op \<le> db_local_checkpoint ?c \<longrightarrow>
               translog_synced_covers (translog_reopen ?T) l"
    using cl by (auto simp: translog_closed_def)
  show ?thesis
    using u' m' b' fill_seq_no_gaps_lcp_bounded[OF lb] refl' bnd c_fields cov logged settled p
    by (simp add: engine_store_ok_def)
qed

subsection \<open>The writes a restart keeps\<close>

definition translog_op_get_result :: "translog_operation \<Rightarrow> realtime_get_result" where
  "translog_op_get_result op =
     (case op of Translog_index _ _ _ _ c \<Rightarrow> Realtime_from_internal c | _ \<Rightarrow> Realtime_not_found)"

lemma realtime_get_shows:
  assumes "lucene_shows (pes_lucene pes) d op" and "translog_op_doc op = Some d"
    and "lvm_get (pes_version_map pes) d = None
         \<or> lvm_get (pes_version_map pes) d = Some (translog_op_version op)"
  shows "primary_realtime_get pes d = translog_op_get_result op"
  using assms
  by (cases op)
     (auto simp: primary_realtime_get_def internal_searcher_get_def lucene_shows_def
                 is_delete_version_def translog_op_get_result_def)

lemma receipt_translog_op_simps:
  "translog_op_doc (receipt_translog_op w) = Some (wr_id w)"
  "translog_op_seq_no (receipt_translog_op w) = wr_seq_no w"
  "translog_op_get_result (receipt_translog_op w) = write_get_result w"
  by (simp_all add: receipt_translog_op_def translog_op_of_replica_op_def
                    replica_op_of_receipt_def translog_op_get_result_def write_get_result_def
               split: primary_write_kind.splits)

lemma receipt_translog_op_shows:
  "lucene_shows lu (wr_id w) (receipt_translog_op w) \<Longrightarrow>
   lucene_docs lu (wr_id w) = write_search_result w"
  by (simp add: receipt_translog_op_def translog_op_of_replica_op_def replica_op_of_receipt_def
                lucene_shows_def write_search_result_def
           split: primary_write_kind.splits)

lemma receipt_translog_op_seq_term:
  "receipt_translog_op w = receipt_translog_op w' \<Longrightarrow>
   wr_seq_no w = wr_seq_no w' \<and> wr_term w = wr_term w'"
  by (simp add: receipt_translog_op_def translog_op_of_replica_op_def replica_op_of_receipt_def
           split: primary_write_kind.splits)

text \<open>
  A write of the history whose operation is in a consistent store is shown
  after a restart from that store: the realtime get and Lucene return it, or
  a later write of the same id whose operation is in the store too.
\<close>

lemma restart_kept_shown:
  assumes sc: "store_consistent db" and dl: "distinct locs"
    and sl: "set locs = store_replay_locations db"
    and prov: "translog_in_history H (db_translog db)" and hu: "history_unique H"
    and w: "w \<in> H" and has: "store_has_op db (receipt_translog_op w)"
  shows "\<exists>w' \<in> H. store_has_op db (receipt_translog_op w') \<and> wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> primary_realtime_get (restarted_primary db locs) (wr_id w) = write_get_result w'
           \<and> lucene_docs (pes_lucene (restarted_primary db locs)) (wr_id w) = write_search_result w'"
proof -
  let ?T = "db_translog db" and ?e = "restart_engine db locs"
  from has obtain lw where lw: "tl_ops ?T lw = Some (receipt_translog_op w)"
    by (auto simp: store_has_op_def)
  have fin: "finite (dom (tl_ops ?T))" and u: "translog_seqnos_unique ?T"
    using sc by (simp_all add: store_consistent_def translog_bounded_def)
  obtain op' where lat: "latest_op ?T (wr_id w) op'"
    using finite_translog_latest_op[OF fin lw] by (auto simp: receipt_translog_op_simps)
  from lat obtain l' where l': "tl_ops ?T l' = Some op'"
    and dop: "translog_op_doc op' = Some (wr_id w)"
    and top: "\<forall>l op. tl_ops ?T l = Some op \<longrightarrow> translog_op_doc op = Some (wr_id w) \<longrightarrow>
                translog_op_seq_no op \<le> translog_op_seq_no op'"
    by (auto simp: latest_op_def)
  from prov l' dop obtain w' where w': "w' \<in> H" and opw': "op' = receipt_translog_op w'"
    by (fastforce simp: translog_in_history_def)
  have id': "wr_id w' = wr_id w" using dop opw' by (simp add: receipt_translog_op_simps)
  have le: "wr_seq_no w \<le> wr_seq_no w'"
    using top lw opw' by (fastforce simp: receipt_translog_op_simps)
  have ord: "w' = w \<or> wr_seq_no w < wr_seq_no w'"
  proof (cases "wr_seq_no w = wr_seq_no w'")
    case True
    then have "translog_op_seq_no (receipt_translog_op w) = translog_op_seq_no op'"
      by (simp add: opw' receipt_translog_op_simps)
    with u lw l' have "lw = l'" by (auto simp: translog_seqnos_unique_def)
    with lw l' opw' have "receipt_translog_op w = receipt_translog_op w'" by simp
    then have "wr_seq_no w = wr_seq_no w' \<and> wr_term w = wr_term w'"
      by (rule receipt_translog_op_seq_term)
    with hu w w' have "w = w'" by (auto simp: history_unique_def)
    then show ?thesis by simp
  next
    case False
    with le show ?thesis by simp
  qed
  have inv: "replay_inv db (replay_max_seq_no db locs) (store_replay_locations db) ?e"
    by (rule restart_engine_inv[OF sc dl sl])
  note fs = replay_final_shows[OF sc inv lat]
  note p = restarted_primary_fields[of db locs]
  have get: "primary_realtime_get (restarted_primary db locs) (wr_id w) = write_get_result w'"
    using realtime_get_shows[of "restarted_primary db locs" "wr_id w" op'] fs dop p
    by (simp add: opw' receipt_translog_op_simps)
  have docs: "lucene_docs (pes_lucene (restarted_primary db locs)) (wr_id w) = write_search_result w'"
    using receipt_translog_op_shows[of "res_lucene ?e" w'] fs(1) id' p by (simp add: opw')
  have hasw': "store_has_op db (receipt_translog_op w')"
    using l' opw' by (auto simp: store_has_op_def)
  show ?thesis using w' hasw' id' ord get docs by blast
qed

subsection \<open>The stores of the copy's own line\<close>

text \<open>
  The own line is the run of copies that have each been the acting primary
  since the last store recovery, each restarted from the store it wrote. A
  store of the line is consistent while its copy is down, and matches the
  running engine while its copy is the acting primary. A copy leaves the line
  when a peer recovery or a relocation fills its engine or its store from
  another copy, and when another copy takes over the primary.
\<close>

definition system_own_stores_ok :: "system_state \<Rightarrow> bool" where
  "system_own_stores_ok st \<longleftrightarrow>
     (\<forall>aid \<in> sys_own_stores st.
        (aid \<in> sys_crashed_copies st \<longrightarrow> store_consistent (sys_stores st aid))
        \<and> (aid \<notin> sys_crashed_copies st \<longrightarrow>
             sys_primary_aid st = Some aid
             \<and> engine_store_ok (sys_primary st) (sys_stores st aid)))"

lemma system_own_stores_okI:
  assumes "\<And>x. x \<in> sys_own_stores st \<Longrightarrow> x \<in> sys_crashed_copies st \<Longrightarrow>
             store_consistent (sys_stores st x)"
    and "\<And>x. x \<in> sys_own_stores st \<Longrightarrow> x \<notin> sys_crashed_copies st \<Longrightarrow>
           sys_primary_aid st = Some x \<and> engine_store_ok (sys_primary st) (sys_stores st x)"
  shows "system_own_stores_ok st"
  using assms by (auto simp: system_own_stores_ok_def)

lemma system_own_stores_okD:
  assumes "system_own_stores_ok st" and "x \<in> sys_own_stores st"
  shows "x \<in> sys_crashed_copies st \<Longrightarrow> store_consistent (sys_stores st x)"
    and "x \<notin> sys_crashed_copies st \<Longrightarrow>
           sys_primary_aid st = Some x \<and> engine_store_ok (sys_primary st) (sys_stores st x)"
  using assms by (auto simp: system_own_stores_ok_def)

lemma system_own_stores_ok_frame:
  assumes inv: "system_own_stores_ok st"
    and own: "sys_own_stores st' \<subseteq> sys_own_stores st"
    and crs: "sys_crashed_copies st' = sys_crashed_copies st"
    and pa: "sys_primary_aid st' = sys_primary_aid st"
    and sto: "\<And>x. x \<in> sys_own_stores st' \<Longrightarrow> x \<in> sys_crashed_copies st \<Longrightarrow>
                sys_stores st' x = sys_stores st x"
    and eng: "\<And>x. x \<in> sys_own_stores st' \<Longrightarrow> sys_primary_aid st = Some x \<Longrightarrow>
                engine_store_ok (sys_primary st) (sys_stores st x) \<Longrightarrow>
                engine_store_ok (sys_primary st') (sys_stores st' x)"
  shows "system_own_stores_ok st'"
proof (rule system_own_stores_okI)
  fix x
  assume x: "x \<in> sys_own_stores st'" and c: "x \<in> sys_crashed_copies st'"
  have xo: "x \<in> sys_own_stores st" using x own by blast
  have c0: "x \<in> sys_crashed_copies st" using c crs by simp
  show "store_consistent (sys_stores st' x)"
    using system_own_stores_okD(1)[OF inv xo c0] sto[OF x c0] by simp
next
  fix x
  assume x: "x \<in> sys_own_stores st'" and c: "x \<notin> sys_crashed_copies st'"
  have xo: "x \<in> sys_own_stores st" using x own by blast
  have c0: "x \<notin> sys_crashed_copies st" using c crs by simp
  have "sys_primary_aid st = Some x \<and> engine_store_ok (sys_primary st) (sys_stores st x)"
    by (rule system_own_stores_okD(2)[OF inv xo c0])
  then show "sys_primary_aid st' = Some x \<and> engine_store_ok (sys_primary st') (sys_stores st' x)"
    using eng[OF x] pa by simp
qed

lemma system_own_stores_ok_initial:
  "system_own_stores_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_own_stores_ok_def system_initial_def)

lemma system_apply_replica_permit_preserves_kept_fields:
  "sys_own_stores (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_own_stores st"
  "sys_kept_writes (snd (system_apply_replica_permit aid op_term gcp msu_marker st)) =
     sys_kept_writes st"
  by (simp_all add: system_apply_replica_permit_def Let_def split: prod.splits)

lemma system_step_preserves_own_stores_ok:
  assumes inv: "system_own_stores_ok st" and cr: "system_crashed_ok st"
    and step: "system_step st st'"
  shows "system_own_stores_ok st'"
  using step inv
proof (cases rule: system_step.cases)
  case (sys_primary_write_locked req pt)
  have st': "st' = system_apply_primary_write req pt st" using sys_primary_write_locked by simp
  have prim: "engine_store_ok (sys_primary st') db" if ok: "engine_store_ok (sys_primary st) db" for db
  proof (cases "primary_write_ok (sys_primary st) req")
    case True
    then show ?thesis
      using st' engine_store_ok_write[OF ok, of req pt] by (simp add: system_apply_primary_write_accept)
  next
    case False
    then show ?thesis using st' ok by (simp add: system_apply_primary_write_reject)
  qed
  show ?thesis
    by (rule system_own_stores_ok_frame[OF inv])
       (use st' prim in \<open>simp_all add: system_apply_primary_write_preserves_crash_fields
                                       system_apply_primary_write_preserves_allocation_fields\<close>)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have st': "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  show ?thesis
    by (rule system_own_stores_ok_frame[OF inv])
       (use st' in \<open>simp_all add: system_apply_replica_permit_preserves_kept_fields
                                  system_apply_replica_permit_preserves_crash_fields
                                  system_apply_replica_permit_preserves_allocation_fields\<close>)
next
  case (sys_primary_flush p loc)
  have pc: "p \<notin> sys_crashed_copies st" using cr sys_primary_flush by (simp add: system_crashed_ok_def)
  show ?thesis
  proof (rule system_own_stores_ok_frame[OF inv])
    fix x
    assume "x \<in> sys_own_stores st'" and "x \<in> sys_crashed_copies st"
    then show "sys_stores st' x = sys_stores st x" using pc sys_primary_flush by auto
  next
    fix x
    assume "x \<in> sys_own_stores st'" and pa: "sys_primary_aid st = Some x"
      and ok: "engine_store_ok (sys_primary st) (sys_stores st x)"
    have xp: "x = p" using pa sys_primary_flush by simp
    let ?pes = "sys_primary st"
    let ?s = "?pes\<lparr>pes_translog := translog_sync_up_to loc (pes_translog ?pes)\<rparr>"
    have last: "translog_last_location (pes_translog ?pes) loc" using sys_primary_flush by simp
    have "engine_store_ok ?s (primary_commit ?s)"
      using engine_store_ok_flush[OF ok[unfolded xp] last] .
    then have "engine_store_ok
                 (?s\<lparr>pes_lcp := lcp_mark_persisted (lcp_processed_checkpoint (pes_lcp ?pes))
                                  (pes_lcp ?s)\<rparr>) (primary_commit ?s)"
      by (rule engine_store_ok_persisted)
    then show "engine_store_ok (sys_primary st') (sys_stores st' x)"
      using sys_primary_flush xp by simp
  qed (use sys_primary_flush in simp_all)
next
  case (sys_primary_translog_sync loc)
  show ?thesis
  proof (rule system_own_stores_ok_frame[OF inv])
    fix x
    assume "x \<in> sys_own_stores st'" and ok: "engine_store_ok (sys_primary st) (sys_stores st x)"
    let ?pes = "sys_primary st"
    let ?s = "?pes\<lparr>pes_translog := translog_sync_up_to loc (pes_translog ?pes)\<rparr>"
    have "engine_store_ok ?s (sys_stores st x)" using ok by (rule engine_store_ok_sync)
    then have "engine_store_ok
                 (?s\<lparr>pes_lcp := lcp_mark_persisted (lcp_processed_checkpoint (pes_lcp ?pes))
                                  (pes_lcp ?s)\<rparr>) (sys_stores st x)"
      by (rule engine_store_ok_persisted)
    then show "engine_store_ok (sys_primary st') (sys_stores st' x)"
      using sys_primary_translog_sync by simp
  qed (use sys_primary_translog_sync in simp_all)
next
  case (sys_after_write_sync w awa loc)
  show ?thesis
  proof (rule system_own_stores_ok_frame[OF inv])
    fix x
    assume "x \<in> sys_own_stores st'" and ok: "engine_store_ok (sys_primary st) (sys_stores st x)"
    let ?pes = "sys_primary st"
    let ?s = "?pes\<lparr>pes_translog := translog_sync_up_to loc (pes_translog ?pes)\<rparr>"
    have "engine_store_ok ?s (sys_stores st x)"
      using engine_store_ok_sync[OF ok, of loc] by simp
    then have "engine_store_ok
                 (?s\<lparr>pes_lcp := lcp_mark_persisted (lcp_processed_checkpoint (pes_lcp ?pes))
                                  (pes_lcp ?s)\<rparr>) (sys_stores st x)"
      by (rule engine_store_ok_persisted)
    then show "engine_store_ok (sys_primary st') (sys_stores st' x)"
      using sys_after_write_sync by simp
  qed (use sys_after_write_sync in simp_all)
next
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  show ?thesis
  proof (rule system_own_stores_ok_frame[OF inv])
    fix x
    assume "x \<in> sys_own_stores st'" and ok: "engine_store_ok (sys_primary st) (sys_stores st x)"
    then show "engine_store_ok (sys_primary st') (sys_stores st' x)"
      using engine_store_ok_fill_gaps[OF ok] sys_promotion_activate by simp
  qed (use sys_promotion_activate in simp_all)
next
  case (sys_recovery_initiate_tracking aid rr tracker')
  show ?thesis
  proof (rule system_own_stores_ok_frame[OF inv])
    fix x
    assume "x \<in> sys_own_stores st'" and "x \<in> sys_crashed_copies st"
    then show "sys_stores st' x = sys_stores st x" using sys_recovery_initiate_tracking by auto
  next
    fix x
    assume x: "x \<in> sys_own_stores st'" and ok: "engine_store_ok (sys_primary st) (sys_stores st x)"
    have "x \<noteq> aid" using x sys_recovery_initiate_tracking by simp
    then show "engine_store_ok (sys_primary st') (sys_stores st' x)"
      using ok sys_recovery_initiate_tracking by simp
  qed (use sys_recovery_initiate_tracking in auto)
next
  case (sys_crash_primary p)
  have pc: "p \<notin> sys_crashed_copies st" using cr sys_crash_primary by (simp add: system_crashed_ok_def)
  show ?thesis
  proof (rule system_own_stores_okI)
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<in> sys_crashed_copies st'"
    have xo: "x \<in> sys_own_stores st" using x sys_crash_primary by simp
    show "store_consistent (sys_stores st' x)"
    proof (cases "x = p")
      case True
      have "sys_primary_aid st = Some p \<and> engine_store_ok (sys_primary st) (sys_stores st p)"
        using system_own_stores_okD(2)[OF inv xo] pc True by simp
      then show ?thesis using engine_store_ok_crash sys_crash_primary True by simp
    next
      case False
      then have c0: "x \<in> sys_crashed_copies st" using c sys_crash_primary by simp
      then show ?thesis
        using system_own_stores_okD(1)[OF inv xo c0] sys_crash_primary False by simp
    qed
  next
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<notin> sys_crashed_copies st'"
    have xo: "x \<in> sys_own_stores st" using x sys_crash_primary by simp
    have xp: "x \<noteq> p" and c0: "x \<notin> sys_crashed_copies st" using c sys_crash_primary by simp_all
    have "sys_primary_aid st = Some x" using system_own_stores_okD(2)[OF inv xo c0] by simp
    with xp sys_crash_primary have False by simp
    then show "sys_primary_aid st' = Some x \<and> engine_store_ok (sys_primary st') (sys_stores st' x)" ..
  qed
next
  case (sys_crash_replica r)
  have rn: "r \<notin> sys_own_stores st"
  proof
    assume "r \<in> sys_own_stores st"
    then have "sys_primary_aid st = Some r"
      using system_own_stores_okD(2)[OF inv] sys_crash_replica by simp
    with sys_crash_replica show False by simp
  qed
  show ?thesis
  proof (rule system_own_stores_okI)
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<in> sys_crashed_copies st'"
    have xo: "x \<in> sys_own_stores st" using x sys_crash_replica by simp
    have xr: "x \<noteq> r" using xo rn by blast
    have c0: "x \<in> sys_crashed_copies st" using c xr sys_crash_replica by simp
    show "store_consistent (sys_stores st' x)"
      using system_own_stores_okD(1)[OF inv xo c0] xr sys_crash_replica by simp
  next
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<notin> sys_crashed_copies st'"
    have xo: "x \<in> sys_own_stores st" using x sys_crash_replica by simp
    have xr: "x \<noteq> r" using xo rn by blast
    have c0: "x \<notin> sys_crashed_copies st" using c sys_crash_replica by simp
    show "sys_primary_aid st' = Some x \<and> engine_store_ok (sys_primary st') (sys_stores st' x)"
      using system_own_stores_okD(2)[OF inv xo c0] xr sys_crash_replica by simp
  qed
next
  case (sys_start_promotion aid)
  show ?thesis
  proof (rule system_own_stores_okI)
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<in> sys_crashed_copies st'"
    have xo: "x \<in> sys_own_stores st"
      using x sys_start_promotion by (simp add: system_hand_over_primary_def)
    show "store_consistent (sys_stores st' x)"
    proof (cases "x \<in> sys_crashed_copies st")
      case True
      have "sys_primary_aid st \<noteq> Some x" using cr True by (auto simp: system_crashed_ok_def)
      then have "sys_stores st' x = sys_stores st x"
        using sys_start_promotion
        by (auto simp: system_hand_over_primary_def closed_primary_stores_def split: option.splits)
      then show ?thesis using system_own_stores_okD(1)[OF inv xo True] by simp
    next
      case False
      then have pa: "sys_primary_aid st = Some x"
        and ok: "engine_store_ok (sys_primary st) (sys_stores st x)"
        using system_own_stores_okD(2)[OF inv xo] by simp_all
      have "sys_stores st' x = store_after_crash (sys_stores st x) (pes_translog (sys_primary st))"
        using sys_start_promotion pa
        by (simp add: system_hand_over_primary_def closed_primary_stores_def)
      then show ?thesis using engine_store_ok_crash[OF ok] by simp
    qed
  next
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<notin> sys_crashed_copies st'"
    have xo: "x \<in> sys_own_stores st"
      using x sys_start_promotion by (simp add: system_hand_over_primary_def)
    have "x \<in> sys_crashed_copies st \<or> sys_primary_aid st = Some x"
      using system_own_stores_okD(2)[OF inv xo] by blast
    then have "x \<in> sys_crashed_copies st'"
      using sys_start_promotion by (auto simp: system_hand_over_primary_def closed_primary_copies_def)
    with c show "sys_primary_aid st' = Some x \<and> engine_store_ok (sys_primary st') (sys_stores st' x)"
      by simp
  qed
next
  case (sys_recover_from_store aid)
  show ?thesis
  proof (rule system_own_stores_okI)
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<in> sys_crashed_copies st'"
    have c0: "x \<in> sys_crashed_copies st"
      using c sys_recover_from_store by (simp add: system_recover_from_store_def)
    then have xa: "x \<noteq> aid" using sys_recover_from_store by auto
    have xo: "x \<in> sys_own_stores st"
      using x xa sys_recover_from_store by (simp add: system_recover_from_store_def)
    have "sys_stores st' x = sys_stores st x"
      using xa sys_recover_from_store by (simp add: system_recover_from_store_def)
    then show "store_consistent (sys_stores st' x)"
      using system_own_stores_okD(1)[OF inv xo c0] by simp
  next
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<notin> sys_crashed_copies st'"
    show "sys_primary_aid st' = Some x \<and> engine_store_ok (sys_primary st') (sys_stores st' x)"
    proof (cases "x = aid")
      case True
      then show ?thesis
        using sys_recover_from_store engine_store_ok_initial
        by (simp add: system_recover_from_store_def)
    next
      case False
      with x sys_recover_from_store have xo: "x \<in> sys_own_stores st"
        and xn: "sys_primary_aid st \<noteq> Some x"
        by (auto simp: system_recover_from_store_def)
      have c0: "x \<notin> sys_crashed_copies st"
        using c sys_recover_from_store by (simp add: system_recover_from_store_def)
      have False using system_own_stores_okD(2)[OF inv xo c0] xn by simp
      then show ?thesis ..
    qed
  qed
next
  case (sys_restart_from_store aid locs)
  have ac: "aid \<in> sys_crashed_copies st" and dl: "distinct locs"
    and sl: "set locs = store_replay_locations (sys_stores st aid)"
    and pn: "sys_primary_aid st = None"
    using sys_restart_from_store by simp_all
  show ?thesis
  proof (rule system_own_stores_okI)
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<in> sys_crashed_copies st'"
    have xa: "x \<noteq> aid" and c0: "x \<in> sys_crashed_copies st"
      using c sys_restart_from_store by (auto simp: system_restart_from_store_def)
    have xo: "x \<in> sys_own_stores st"
      using x sys_restart_from_store by (simp add: system_restart_from_store_def)
    have "sys_stores st' x = sys_stores st x"
      using xa sys_restart_from_store by (simp add: system_restart_from_store_def)
    then show "store_consistent (sys_stores st' x)"
      using system_own_stores_okD(1)[OF inv xo c0] by simp
  next
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<notin> sys_crashed_copies st'"
    have xo: "x \<in> sys_own_stores st"
      using x sys_restart_from_store by (simp add: system_restart_from_store_def)
    show "sys_primary_aid st' = Some x \<and> engine_store_ok (sys_primary st') (sys_stores st' x)"
    proof (cases "x = aid")
      case True
      have sc: "store_consistent (sys_stores st aid)"
        using system_own_stores_okD(1)[OF inv xo[unfolded True] ac] .
      show ?thesis
        using restart_engine_store_ok[OF sc dl sl] True sys_restart_from_store
        by (simp add: system_restart_from_store_def)
    next
      case False
      then have c0: "x \<notin> sys_crashed_copies st"
        using c sys_restart_from_store by (simp add: system_restart_from_store_def)
      have "sys_primary_aid st = Some x" using system_own_stores_okD(2)[OF inv xo c0] by simp
      with pn have False by simp
      then show ?thesis ..
    qed
  qed
next
  case (sys_relocation_complete_handoff rel source)
  show ?thesis
  proof (rule system_own_stores_okI)
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<in> sys_crashed_copies st'"
    have xo: "x \<in> sys_own_stores st" and c0: "x \<in> sys_crashed_copies st"
      using x c sys_relocation_complete_handoff
      by (simp_all add: system_complete_relocation_handoff_def)
    show "store_consistent (sys_stores st' x)"
      using system_own_stores_okD(1)[OF inv xo c0] sys_relocation_complete_handoff
      by (simp add: system_complete_relocation_handoff_def)
  next
    fix x
    assume x: "x \<in> sys_own_stores st'" and c: "x \<notin> sys_crashed_copies st'"
    have xo: "x \<in> sys_own_stores st" and c0: "x \<notin> sys_crashed_copies st"
      and xs: "x \<noteq> source"
      using x c sys_relocation_complete_handoff
      by (simp_all add: system_complete_relocation_handoff_def)
    have "sys_primary_aid st = Some x" using system_own_stores_okD(2)[OF inv xo c0] by simp
    with xs sys_relocation_complete_handoff have False by simp
    then show "sys_primary_aid st' = Some x \<and> engine_store_ok (sys_primary st') (sys_stores st' x)" ..
  qed
qed (simp_all add: system_own_stores_ok_def system_set_cs_observer_def)

lemma system_reachable_own_stores_ok:
  "system_reachable st \<Longrightarrow> system_own_stores_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_own_stores_ok_initial)
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_own_stores_ok system_reachable_crashed_ok by blast
qed

subsection \<open>Realtime GET of the kept writes\<close>

text \<open>
  A kept write reads back by realtime GET as itself or as a later write to
  its id, among the kept and the accepted writes, until the engine is next
  replaced.
\<close>

definition system_kept_writes_ok :: "system_state \<Rightarrow> bool" where
  "system_kept_writes_ok st \<longleftrightarrow>
     (\<forall>w \<in> sys_kept_writes st.
        wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary st))
        \<and> (\<exists>w' \<in> sys_kept_writes st \<union> sys_accepted_writes st.
             wr_id w' = wr_id w
             \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
             \<and> system_realtime_get st (wr_id w) = write_get_result w'))"

lemma system_kept_writes_ok_initial:
  "system_kept_writes_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_kept_writes_ok_def system_initial_def)

lemma system_apply_primary_write_preserves_kept_writes:
  assumes inv: "system_kept_writes_ok st"
    and fresh: "primary_append_only_fresh req (sys_primary st)"
  shows "system_kept_writes_ok (system_apply_primary_write req pt st)"
proof (cases "primary_write_ok (sys_primary st) req")
  case False
  then show ?thesis
    using inv
    by (simp add: system_kept_writes_ok_def system_realtime_get_def
                  system_apply_primary_write_reject system_apply_primary_write_preserves_crash_fields)
next
  case True
  let ?st' = "system_apply_primary_write req pt st"
  let ?n = "lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
  let ?wn = "write_receipt_of req pt ?n (primary_assigned_version req (sys_primary st))"
  have prim: "sys_primary ?st' = snd (apply_primary_accept req pt (sys_primary st))"
    and acc: "sys_accepted_writes ?st' = insert ?wn (sys_accepted_writes st)"
    using True by (rule system_apply_primary_write_accept)+
  have kept: "sys_kept_writes ?st' = sys_kept_writes st"
    by (rule system_apply_primary_write_preserves_crash_fields)
  have max': "lcp_max_seq_no (pes_lcp (sys_primary ?st')) = ?n"
    using prim apply_primary_accept_max_seq_no by simp
  have get_self: "system_realtime_get ?st' (wr_id ?wn) = write_get_result ?wn"
    using prim apply_primary_accept_realtime_get_self[OF fresh, of pt]
    by (simp add: system_realtime_get_def write_get_result_def write_receipt_of_def
             split: primary_write_kind.splits)
  have get_other: "system_realtime_get ?st' d = system_realtime_get st d"
    if "d \<noteq> pwr_id req" for d
    using prim apply_primary_accept_realtime_get_other[OF that, of pt "sys_primary st"]
    by (simp add: system_realtime_get_def)
  have id_wn: "wr_id ?wn = pwr_id req" and seq_wn: "wr_seq_no ?wn = ?n"
    by (simp_all add: write_receipt_of_def)
  show ?thesis
    unfolding system_kept_writes_ok_def
  proof
    fix w
    assume "w \<in> sys_kept_writes ?st'"
    then have w_in: "w \<in> sys_kept_writes st" using kept by simp
    with inv have le: "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
      and ex: "\<exists>w' \<in> sys_kept_writes st \<union> sys_accepted_writes st.
                 wr_id w' = wr_id w \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
                 \<and> system_realtime_get st (wr_id w) = write_get_result w'"
      unfolding system_kept_writes_ok_def by blast+
    have le': "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary ?st'))" using le max' by simp
    show "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary ?st'))
          \<and> (\<exists>w' \<in> sys_kept_writes ?st' \<union> sys_accepted_writes ?st'.
               wr_id w' = wr_id w \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
               \<and> system_realtime_get ?st' (wr_id w) = write_get_result w')"
    proof (cases "wr_id w = pwr_id req")
      case True
      have "?wn \<in> sys_kept_writes ?st' \<union> sys_accepted_writes ?st'" using acc by simp
      moreover have "wr_seq_no w < wr_seq_no ?wn" using le seq_wn by simp
      moreover have "system_realtime_get ?st' (wr_id w) = write_get_result ?wn"
        using True id_wn get_self by simp
      ultimately show ?thesis using le' True id_wn by auto
    next
      case False
      from ex obtain w' where w': "w' \<in> sys_kept_writes st \<union> sys_accepted_writes st"
        "wr_id w' = wr_id w" "w' = w \<or> wr_seq_no w < wr_seq_no w'"
        "system_realtime_get st (wr_id w) = write_get_result w'"
        by blast
      have "w' \<in> sys_kept_writes ?st' \<union> sys_accepted_writes ?st'" using acc kept w'(1) by auto
      moreover have "system_realtime_get ?st' (wr_id w) = write_get_result w'"
        using get_other[OF False] w'(4) by simp
      ultimately show ?thesis using le' w'(2,3) by auto
    qed
  qed
qed

lemma system_restart_kept_shown:
  assumes own: "system_own_stores_ok st" and prov: "system_provenance_ok st"
    and ht: "system_history_terms_ok st"
    and aid: "aid \<in> sys_own_stores st" and cr: "aid \<in> sys_crashed_copies st"
    and dl: "distinct locs" and sl: "set locs = store_replay_locations (sys_stores st aid)"
    and w: "w \<in> restart_kept_writes aid st"
  shows "\<exists>w' \<in> restart_kept_writes aid st. wr_id w' = wr_id w
           \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
           \<and> primary_realtime_get (restarted_primary (sys_stores st aid) locs) (wr_id w) =
               write_get_result w'
           \<and> lucene_docs (pes_lucene (restarted_primary (sys_stores st aid) locs)) (wr_id w) =
               write_search_result w'"
proof -
  let ?db = "sys_stores st aid"
  have sc: "store_consistent ?db" by (rule system_own_stores_okD(1)[OF own aid cr])
  have tr: "translog_in_history (sys_history st) (db_translog ?db)"
    using prov by (simp add: system_provenance_ok_def store_in_history_def)
  have hu: "history_unique (sys_history st)" using ht by (simp add: system_history_terms_ok_def)
  from w aid have wH: "w \<in> sys_history st" and has: "store_has_op ?db (receipt_translog_op w)"
    by (simp_all add: restart_kept_writes_def)
  from restart_kept_shown[OF sc dl sl tr hu wH has] obtain w' where
    w': "w' \<in> sys_history st" "store_has_op ?db (receipt_translog_op w')" "wr_id w' = wr_id w"
      "w' = w \<or> wr_seq_no w < wr_seq_no w'"
      "primary_realtime_get (restarted_primary ?db locs) (wr_id w) = write_get_result w'"
      "lucene_docs (pes_lucene (restarted_primary ?db locs)) (wr_id w) = write_search_result w'"
    by blast
  have "w' \<in> restart_kept_writes aid st" using w'(1,2) aid by (simp add: restart_kept_writes_def)
  with w'(3-6) show ?thesis by blast
qed

lemma system_step_preserves_kept_writes:
  assumes inv: "system_kept_writes_ok st" and own: "system_own_stores_ok st"
    and prov: "system_provenance_ok st" and ht: "system_history_terms_ok st"
    and step: "system_step st st'"
  shows "system_kept_writes_ok st'"
  using step inv
proof (cases rule: system_step.cases)
  case (sys_primary_write_locked req pt)
  then show ?thesis using inv by (simp add: system_apply_primary_write_preserves_kept_writes)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using inv
    by (simp add: system_kept_writes_ok_def system_realtime_get_def
                  system_apply_replica_permit_preserves_receipts
                  system_apply_replica_permit_preserves_kept_fields)
next
  case (sys_restart_from_store aid locs)
  let ?db = "sys_stores st aid" and ?p = "restarted_primary (sys_stores st aid) locs"
  have cr: "aid \<in> sys_crashed_copies st" and dl: "distinct locs"
    and sl: "set locs = store_replay_locations ?db"
    using sys_restart_from_store by simp_all
  have K': "sys_kept_writes st' = restart_kept_writes aid st"
    and A': "sys_accepted_writes st' = {}"
    and max': "lcp_max_seq_no (pes_lcp (sys_primary st')) =
                 lcp_max_seq_no (res_lcp (restart_engine ?db locs))"
    using sys_restart_from_store
    by (simp_all add: system_restart_from_store_def restarted_primary_fields)
  have get': "system_realtime_get st' d = primary_realtime_get ?p d" for d
    using sys_restart_from_store
    by (simp add: system_restart_from_store_def system_realtime_get_def)
  show ?thesis
    unfolding system_kept_writes_ok_def
  proof
    fix w
    assume "w \<in> sys_kept_writes st'"
    then have w: "w \<in> restart_kept_writes aid st" using K' by simp
    then have aid_own: "aid \<in> sys_own_stores st"
      and has: "store_has_op ?db (receipt_translog_op w)"
      by (simp_all add: restart_kept_writes_def split: if_splits)
    from has obtain l where l: "tl_ops (db_translog ?db) l = Some (receipt_translog_op w)"
      by (auto simp: store_has_op_def)
    have sc: "store_consistent ?db" by (rule system_own_stores_okD(1)[OF own aid_own cr])
    have le: "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))"
      using restart_engine_seqs[OF sc dl sl l] max' by (simp add: receipt_translog_op_simps)
    obtain w' where w': "w' \<in> restart_kept_writes aid st" "wr_id w' = wr_id w"
      "w' = w \<or> wr_seq_no w < wr_seq_no w'"
      "primary_realtime_get ?p (wr_id w) = write_get_result w'"
      using system_restart_kept_shown[OF own prov ht aid_own cr dl sl w] by blast
    have "w' \<in> sys_kept_writes st' \<union> sys_accepted_writes st'" using w'(1) K' by simp
    moreover have "system_realtime_get st' (wr_id w) = write_get_result w'"
      using get' w'(4) by simp
    ultimately show "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))
          \<and> (\<exists>w' \<in> sys_kept_writes st' \<union> sys_accepted_writes st'.
               wr_id w' = wr_id w \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
               \<and> system_realtime_get st' (wr_id w) = write_get_result w')"
      using le w'(2,3) by blast
  qed
next
  case (sys_start_promotion aid)
  let ?res = "sys_replicas st aid"
  have K': "sys_kept_writes st' = takeover_kept_writes aid st"
    and A': "sys_accepted_writes st' = {}"
    and max': "lcp_max_seq_no (pes_lcp (sys_primary st')) = lcp_max_seq_no (res_lcp ?res)"
    using sys_start_promotion
    by (simp_all add: system_hand_over_primary_def engine_of_replica_def)
  have get': "system_realtime_get st' d = primary_realtime_get (engine_of_replica ?res) d" for d
    using sys_start_promotion
    by (simp add: system_hand_over_primary_def system_realtime_get_def)
  show ?thesis
    unfolding system_kept_writes_ok_def
  proof
    fix w
    assume "w \<in> sys_kept_writes st'"
    then have w: "w \<in> takeover_kept_writes aid st" using K' by simp
    obtain w' where w': "w' \<in> takeover_kept_writes aid st" "wr_id w' = wr_id w"
      "w' = w \<or> wr_seq_no w < wr_seq_no w'"
      "wr_seq_no w' \<le> lcp_max_seq_no (res_lcp ?res)"
      "primary_realtime_get (engine_of_replica ?res) (wr_id w) = write_get_result w'"
      using takeover_kept_writes_witness[OF w] by blast
    have le: "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))"
      using w'(3,4) max' by auto
    have "w' \<in> sys_kept_writes st' \<union> sys_accepted_writes st'" using w'(1) K' by simp
    moreover have "system_realtime_get st' (wr_id w) = write_get_result w'"
      using get' w'(5) by simp
    ultimately show "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))
          \<and> (\<exists>w' \<in> sys_kept_writes st' \<union> sys_accepted_writes st'.
               wr_id w' = wr_id w \<and> (w' = w \<or> wr_seq_no w < wr_seq_no w')
               \<and> system_realtime_get st' (wr_id w) = write_get_result w')"
      using le w'(2,3) by blast
  qed
qed (simp_all add: system_kept_writes_ok_def system_realtime_get_def
                   system_set_cs_observer_def
                   system_complete_relocation_handoff_def system_recover_from_store_def)

lemma system_reachable_kept_writes_ok:
  "system_reachable st \<Longrightarrow> system_kept_writes_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_kept_writes_ok_initial)
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_kept_writes system_reachable_own_stores_ok
      system_reachable_provenance_ok system_reachable_history_terms_ok
    by blast
qed

subsection \<open>Search of the kept writes\<close>

text \<open>
  The restarted engine's searchers open on the replayed Lucene store, so the
  first refresh after the restart, the shard's post-recovery refresh, shows
  each kept write or a later write to its id.
\<close>

definition system_kept_search_ok :: "system_state \<Rightarrow> bool" where
  "system_kept_search_ok st \<longleftrightarrow>
     search_receipts_ok (rls_searcher (sys_listeners st))
       (sys_kept_writes st \<union> sys_accepted_writes st)
       ({w \<in> sys_kept_writes st. searcher_refreshed (rls_searcher (sys_listeners st))}
        \<union> sys_refreshed_writes st)"

lemma searcher_refreshed_refresh [simp]:
  "searcher_refreshed (engine_refresh_external_tracked esh)"
  by (simp add: searcher_refreshed_def engine_refresh_external_tracked_def
                engine_refresh_external_def lucene_refresh_def Let_def)

lemma system_kept_search_ok_initial:
  "system_kept_search_ok (system_initial required initial_gcp term initial_cs)"
  using search_receipts_initial
  by (simp add: system_kept_search_ok_def system_initial_def refresh_listeners_initial_def)

lemma system_kept_search_same:
  assumes "system_kept_search_ok st"
    and "rls_searcher (sys_listeners st') = rls_searcher (sys_listeners st)"
    and "sys_kept_writes st' = sys_kept_writes st"
    and "sys_accepted_writes st' = sys_accepted_writes st"
    and "sys_refreshed_writes st' = sys_refreshed_writes st"
  shows "system_kept_search_ok st'"
  using assms(1) unfolding system_kept_search_ok_def by (simp only: assms(2-5))

lemma system_kept_search_refreshed:
  assumes inv: "system_kept_search_ok st"
    and "rls_searcher (sys_listeners st') =
           engine_refresh_external_tracked (rls_searcher (sys_listeners st))"
    and "sys_kept_writes st' = sys_kept_writes st"
    and "sys_accepted_writes st' = sys_accepted_writes st"
    and "sys_refreshed_writes st' = sys_accepted_writes st"
  shows "system_kept_search_ok st'"
proof -
  have "search_receipts_ok (rls_searcher (sys_listeners st))
          (sys_kept_writes st \<union> sys_accepted_writes st)
          ({w \<in> sys_kept_writes st. searcher_refreshed (rls_searcher (sys_listeners st))}
           \<union> sys_refreshed_writes st)"
    using inv by (simp only: system_kept_search_ok_def)
  then have "search_receipts_ok (engine_refresh_external_tracked (rls_searcher (sys_listeners st)))
               (sys_kept_writes st \<union> sys_accepted_writes st)
               (sys_kept_writes st \<union> sys_accepted_writes st)"
    by (rule search_receipts_refresh)
  then show ?thesis using assms(2-5) by (simp add: system_kept_search_ok_def)
qed

lemma system_apply_primary_write_preserves_kept_search:
  assumes inv: "system_kept_search_ok st"
    and wr: "system_write_receipts_ok st" and kw: "system_kept_writes_ok st"
  shows "system_kept_search_ok (system_apply_primary_write req pt st)"
proof (cases "primary_write_ok (sys_primary st) req")
  case False
  then show ?thesis
    using inv
    by (simp add: system_kept_search_ok_def system_apply_primary_write_reject
                  system_apply_primary_write_preserves_receipt_fields
                  system_apply_primary_write_preserves_crash_fields)
next
  case True
  let ?st' = "system_apply_primary_write req pt st"
  let ?n = "lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
  let ?wn = "write_receipt_of req pt ?n (primary_assigned_version req (sys_primary st))"
  let ?esh = "rls_searcher (sys_listeners st)"
  let ?KA = "sys_kept_writes st \<union> sys_accepted_writes st"
  let ?R = "{w \<in> sys_kept_writes st. searcher_refreshed ?esh} \<union> sys_refreshed_writes st"
  have acc: "sys_accepted_writes ?st' = insert ?wn (sys_accepted_writes st)"
    and srch: "rls_searcher (sys_listeners ?st') =
                 (case pwr_kind req of
                    Primary_index \<Rightarrow> engine_index_tracked (pwr_id req) (pwr_content req) ?esh
                  | Primary_delete \<Rightarrow> engine_delete_tracked (pwr_id req) ?esh)"
    using True by (rule system_apply_primary_write_accept)+
  have ref: "searcher_refreshed (rls_searcher (sys_listeners ?st')) = searcher_refreshed ?esh"
    unfolding srch
    by (cases "pwr_kind req")
       (simp_all add: searcher_refreshed_def engine_index_tracked_fields
                      engine_delete_tracked_fields)
  have fresh: "\<forall>w \<in> ?KA. wr_seq_no w < wr_seq_no ?wn"
  proof
    fix w
    assume "w \<in> ?KA"
    then have "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
      using wr kw unfolding system_write_receipts_ok_def system_kept_writes_ok_def by blast
    then show "wr_seq_no w < wr_seq_no ?wn" by (simp add: write_receipt_of_def)
  qed
  have base: "search_receipts_ok ?esh ?KA ?R" using inv by (simp add: system_kept_search_ok_def)
  have "search_receipts_ok (rls_searcher (sys_listeners ?st')) (insert ?wn ?KA) ?R"
  proof (cases "pwr_kind req")
    case Primary_index
    show ?thesis
      unfolding srch Primary_index primary_write_kind.case
      by (rule search_receipts_write[OF base fresh])
         (simp_all add: engine_index_tracked_fields write_search_result_def
                        write_receipt_of_def Primary_index)
  next
    case Primary_delete
    show ?thesis
      unfolding srch Primary_delete primary_write_kind.case
      by (rule search_receipts_write[OF base fresh])
         (simp_all add: engine_delete_tracked_fields write_search_result_def
                        write_receipt_of_def Primary_delete)
  qed
  then show ?thesis
    using acc ref
    by (simp add: system_kept_search_ok_def system_apply_primary_write_preserves_receipt_fields
                  system_apply_primary_write_preserves_crash_fields)
qed

lemma system_step_preserves_kept_search:
  assumes inv: "system_kept_search_ok st"
    and wr: "system_write_receipts_ok st" and kw: "system_kept_writes_ok st"
    and own: "system_own_stores_ok st" and prov: "system_provenance_ok st"
    and ht: "system_history_terms_ok st"
    and step: "system_step st st'"
  shows "system_kept_search_ok st'"
  using step inv
proof (cases rule: system_step.cases)
  case sys_public_shard_refresh
  show ?thesis
  proof (cases "rls_allowed (sys_listeners st)")
    case True
    show ?thesis
      by (rule system_kept_search_refreshed[OF inv])
         (use sys_public_shard_refresh True in
            \<open>simp_all add: rls_searcher_public_shard_refresh public_shard_refresh_preserves_allowed\<close>)
  next
    case False
    show ?thesis
      by (rule system_kept_search_same[OF inv])
         (use sys_public_shard_refresh False in
            \<open>auto simp: rls_searcher_public_shard_refresh public_shard_refresh_preserves_allowed\<close>)
  qed
next
  case sys_primary_post_recovery
  show ?thesis
    by (rule system_kept_search_refreshed[OF inv])
       (use sys_primary_post_recovery in
          \<open>simp_all add: rls_searcher_public_shard_refresh public_shard_refresh_preserves_allowed\<close>)
next
  case (sys_force_refresh_wait_until max_listeners)
  show ?thesis
  proof (cases "rls_allowed (sys_listeners st)
                \<and> \<not> length (rls_listeners (sys_listeners st)) < max_listeners")
    case True
    show ?thesis
      by (rule system_kept_search_refreshed[OF inv])
         (use sys_force_refresh_wait_until True in
            \<open>simp_all add: rls_searcher_force_refresh_for_wait_until
                           force_refresh_preserves_allowed\<close>)
  next
    case False
    show ?thesis
      by (rule system_kept_search_same[OF inv])
         (use sys_force_refresh_wait_until False in
            \<open>auto simp: rls_searcher_force_refresh_for_wait_until force_refresh_preserves_allowed\<close>)
  qed
next
  case (sys_after_write_refresh_immediate w awa loc)
  show ?thesis
  proof (cases "rls_allowed (sys_listeners st)")
    case True
    show ?thesis
      by (rule system_kept_search_refreshed[OF inv])
         (use sys_after_write_refresh_immediate True in
            \<open>simp_all add: rls_searcher_post_write_refresh rls_allowed_post_write_refresh\<close>)
  next
    case False
    show ?thesis
      by (rule system_kept_search_same[OF inv])
         (use sys_after_write_refresh_immediate False in
            \<open>auto simp: rls_searcher_post_write_refresh rls_allowed_post_write_refresh\<close>)
  qed
next
  case (sys_primary_write_locked req pt)
  then show ?thesis
    using inv wr kw by (simp add: system_apply_primary_write_preserves_kept_search)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  then show ?thesis
    using inv
    by (simp add: system_kept_search_ok_def system_apply_replica_permit_preserves_receipts
                  system_apply_replica_permit_preserves_listeners
                  system_apply_replica_permit_preserves_kept_fields)
next
  case (sys_crash_primary p)
  then show ?thesis
    using search_receipts_initial
    by (simp add: system_kept_search_ok_def refresh_listeners_initial_def)
next
  case (sys_start_promotion aid)
  let ?K = "takeover_kept_writes aid st"
  let ?lu = "res_lucene (sys_replicas st aid)"
  have K: "\<forall>w \<in> ?K. receipt_superseded ?K w \<or> lucene_docs ?lu (wr_id w) = write_search_result w"
  proof
    fix w
    assume w: "w \<in> ?K"
    obtain w' where "w' \<in> ?K" "wr_id w' = wr_id w" "w' = w \<or> wr_seq_no w < wr_seq_no w'"
      "lucene_docs ?lu (wr_id w) = write_search_result w'"
      using takeover_kept_writes_witness[OF w] by blast
    then show "receipt_superseded ?K w \<or> lucene_docs ?lu (wr_id w) = write_search_result w"
      by (auto simp: receipt_superseded_def)
  qed
  show ?thesis
    using sys_start_promotion K
    by (simp add: system_kept_search_ok_def search_receipts_ok_def system_hand_over_primary_def
                  restart_searcher_fields)
next
  case (sys_recover_from_store aid)
  then show ?thesis
    using search_receipts_initial
    by (simp add: system_kept_search_ok_def system_recover_from_store_def
                  refresh_listeners_initial_def)
next
  case (sys_restart_from_store aid locs)
  let ?p = "restarted_primary (sys_stores st aid) locs"
  let ?K = "restart_kept_writes aid st"
  have cr: "aid \<in> sys_crashed_copies st" and dl: "distinct locs"
    and sl: "set locs = store_replay_locations (sys_stores st aid)"
    using sys_restart_from_store by simp_all
  have acc: "\<forall>w \<in> ?K. receipt_superseded ?K w
                       \<or> lucene_docs (pes_lucene ?p) (wr_id w) = write_search_result w"
  proof
    fix w
    assume w: "w \<in> ?K"
    then have aid_own: "aid \<in> sys_own_stores st"
      by (simp add: restart_kept_writes_def split: if_splits)
    obtain w' where w': "w' \<in> ?K" "wr_id w' = wr_id w" "w' = w \<or> wr_seq_no w < wr_seq_no w'"
      "lucene_docs (pes_lucene ?p) (wr_id w) = write_search_result w'"
      using system_restart_kept_shown[OF own prov ht aid_own cr dl sl w] by blast
    show "receipt_superseded ?K w \<or> lucene_docs (pes_lucene ?p) (wr_id w) = write_search_result w"
      using w' by (auto simp: receipt_superseded_def)
  qed
  then show ?thesis
    using sys_restart_from_store
    by (simp add: system_kept_search_ok_def system_restart_from_store_def search_receipts_ok_def
                  restart_searcher_def refresh_listeners_initial_def searcher_refreshed_def)
qed (simp_all add: system_kept_search_ok_def system_set_cs_observer_def
                   system_complete_relocation_handoff_def)

lemma system_reachable_kept_search_ok:
  "system_reachable st \<Longrightarrow> system_kept_search_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def by (auto simp: system_kept_search_ok_initial)
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_kept_search system_reachable_write_receipts_ok
      system_reachable_kept_writes_ok system_reachable_own_stores_ok
      system_reachable_provenance_ok system_reachable_history_terms_ok
    by blast
qed

subsection \<open>Finite translogs\<close>

text \<open>
  M105: every translog of the primary engine, of a replica engine and of a
  store holds finitely many operations, as a Java translog holds one
  operation per append (\<^verbatim>\<open>TranslogWriter.add\<close>). A step appends at most one
  operation; the others copy, sync, filter or reopen a translog. So the
  operations a restart replays form a finite set on every reachable state.
  M106: each of these translogs is bounded (\<open>translog_bounded\<close>): its
  operations and its synced location lie below its next location, so an
  append never lands on a location that holds an operation.
\<close>

definition translog_finite :: "translog \<Rightarrow> bool" where
  "translog_finite tr \<longleftrightarrow> finite (dom (tl_ops tr))"

definition system_translogs_finite :: "system_state \<Rightarrow> bool" where
  "system_translogs_finite st \<longleftrightarrow>
     translog_finite (pes_translog (sys_primary st))
     \<and> (\<forall>aid. translog_finite (res_translog (sys_replicas st aid)))
     \<and> (\<forall>aid. translog_finite (db_translog (sys_stores st aid)))"

definition system_translogs_bounded :: "system_state \<Rightarrow> bool" where
  "system_translogs_bounded st \<longleftrightarrow>
     translog_bounded (pes_translog (sys_primary st))
     \<and> (\<forall>aid. translog_bounded (res_translog (sys_replicas st aid)))
     \<and> (\<forall>aid. translog_bounded (db_translog (sys_stores st aid)))"

lemma system_translogs_bounded_finite:
  "system_translogs_bounded st \<Longrightarrow> system_translogs_finite st"
  by (simp add: system_translogs_bounded_def system_translogs_finite_def translog_bounded_def
                translog_finite_def)

lemma translog_finite_fields:
  "pes_translog primary_engine_initial = translog_initial"
  "res_translog replica_engine_initial = translog_initial"
  "db_translog empty_store = translog_initial"
  "pes_translog (engine_of_replica e) = res_translog e"
  "res_translog (replica_engine_of_primary pes gcp tr) = tr"
  "db_translog (primary_commit pes) = translog_durable (pes_translog pes)"
  by (simp_all add: primary_engine_initial_def replica_engine_initial_def empty_store_def
                    engine_of_replica_def replica_engine_of_primary_def primary_commit_def
                    capture_baseline_def)

lemma translog_bounded_replica:
  assumes "translog_bounded (res_translog e)"
  shows "translog_bounded (res_translog (replica_add_to_translog op e))"
    and "translog_bounded (res_translog (snd (replica_apply_step op e)))"
    and "translog_bounded (res_translog (replica_sync_translog loc e))"
  using assms
  by (simp_all add: replica_add_to_translog_def replica_apply_step_translog
                    replica_sync_translog_def translog_bounded_append translog_bounded_sync)

lemma system_translogs_bounded_initial:
  "system_translogs_bounded (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_translogs_bounded_def system_initial_def translog_finite_fields
                translog_bounded_initial)

lemma system_step_preserves_translogs_bounded:
  assumes inv: "system_translogs_bounded st" and step: "system_step st st'"
  shows "system_translogs_bounded st'"
proof -
  have eng: "translog_bounded (pes_translog (sys_primary st))"
    and rep: "\<And>aid. translog_bounded (res_translog (sys_replicas st aid))"
    and sto: "\<And>aid. translog_bounded (db_translog (sys_stores st aid))"
    using inv by (simp_all add: system_translogs_bounded_def)
  note f = translog_finite_fields translog_bounded_replica translog_bounded_durable
    translog_bounded_sync translog_bounded_reopen translog_bounded_initial
  show ?thesis
    using step
  proof (cases rule: system_step.cases)
    case (sys_recovery_initiate_tracking aid rr tracker')
    then show ?thesis using eng rep sto by (simp add: system_translogs_bounded_def f)
  next
    case (sys_start_promotion aid)
    have "translog_bounded (db_translog (closed_primary_stores st q))" for q
      using sto eng translog_bounded_durable
      by (auto simp: closed_primary_stores_def split: option.split)
    then show ?thesis
      using sys_start_promotion rep
      by (simp add: system_translogs_bounded_def system_hand_over_primary_def f)
  next
    case (sys_relocation_complete_handoff rel source)
    then show ?thesis
      using eng rep sto
      by (simp add: system_translogs_bounded_def system_complete_relocation_handoff_def f)
  next
    case (sys_recover_from_store aid)
    then show ?thesis
      using rep sto by (simp add: system_translogs_bounded_def system_recover_from_store_def f)
  next
    case (sys_restart_from_store aid locs)
    then show ?thesis
      using rep sto
      by (simp add: system_translogs_bounded_def system_restart_from_store_def f
                    restarted_primary_fields)
  next
    case (sys_primary_flush p loc)
    then show ?thesis using eng rep sto by (simp add: system_translogs_bounded_def f)
  next
    case (sys_primary_translog_sync loc)
    then show ?thesis using eng rep sto by (simp add: system_translogs_bounded_def f)
  next
    case (sys_after_write_sync w awa loc)
    then show ?thesis using eng rep sto by (simp add: system_translogs_bounded_def f)
  next
    case (sys_crash_primary p)
    then show ?thesis using eng rep sto by (simp add: system_translogs_bounded_def f)
  next
    case (sys_crash_replica r)
    then show ?thesis using eng rep sto by (simp add: system_translogs_bounded_def f)
  next
    case (sys_primary_write_locked req pt)
    then have st': "st' = system_apply_primary_write req pt st" by simp
    have "translog_bounded (pes_translog (sys_primary st'))"
    proof (cases "primary_write_ok (sys_primary st) req")
      case True
      then show ?thesis
        using translog_bounded_append[OF eng]
        by (simp add: st' system_apply_primary_write_accept apply_primary_accept_translog)
    next
      case False
      then show ?thesis using eng by (simp add: st' system_apply_primary_write_reject)
    qed
    then show ?thesis
      using rep sto
      by (simp add: st' system_translogs_bounded_def
                    system_apply_primary_write_preserves_crash_fields)
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    then show ?thesis
      using eng rep sto
      by (simp add: system_translogs_bounded_def system_apply_replica_permit_def Let_def
               split: prod.splits)
  next
    case (sys_replica_write w rop aid needs_refresh)
    then show ?thesis using eng rep sto by (simp add: system_translogs_bounded_def f)
  next
    case (sys_replica_translog_sync aid loc)
    then show ?thesis using eng rep sto by (simp add: system_translogs_bounded_def f)
  next
    case (sys_replica_after_write_sync aid w awa loc)
    then show ?thesis using eng rep sto by (simp add: system_translogs_bounded_def f)
  qed (use eng rep sto in \<open>simp_all add: system_translogs_bounded_def system_set_cs_observer_def
                                        f\<close>)
qed

lemma system_reachable_translogs_bounded:
  "system_reachable st \<Longrightarrow> system_translogs_bounded st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_translogs_bounded_initial by auto
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_translogs_bounded by blast
qed

lemma system_reachable_translogs_finite:
  "system_reachable st \<Longrightarrow> system_translogs_finite st"
  by (rule system_translogs_bounded_finite[OF system_reachable_translogs_bounded])

lemma reachable_store_replay_finite:
  assumes "system_reachable st"
  shows "finite (store_replay_locations (sys_stores st aid))"
proof -
  have "finite (dom (tl_ops (db_translog (sys_stores st aid))))"
    using system_reachable_translogs_finite[OF assms]
    by (simp add: system_translogs_finite_def translog_finite_def)
  moreover have "store_replay_locations (sys_stores st aid) \<subseteq>
                   dom (tl_ops (db_translog (sys_stores st aid)))"
    by (auto simp: store_replay_locations_def)
  ultimately show ?thesis using finite_subset by blast
qed

subsection \<open>The primary's after-write actions (M106, FIDELITY_GAPS A7)\<close>

text \<open>
  An after-write action of the primary belongs to an accepted write. Its
  location holds the write's operation in the primary's translog, and once a
  REQUEST action's sync has finished without failure that location is synced.
  An acked write's action has finished: the response waits for it
  (\<^verbatim>\<open>TransportWriteAction.java:442-457\<close>).
\<close>

definition primary_write_logged ::
  "primary_engine_state \<Rightarrow> write_receipt \<Rightarrow> after_write_action \<Rightarrow> bool"
  where
  "primary_write_logged pes w awa \<longleftrightarrow>
     (\<exists>loc. awa_location awa = Some loc
        \<and> tl_ops (pes_translog pes) loc = Some (receipt_translog_op w)
        \<and> (awa_durability awa = Durability_request \<and> \<not> awa_sync_pending awa
             \<and> \<not> awa_sync_failed awa
           \<longrightarrow> translog_synced_covers (pes_translog pes) loc))"

definition system_primary_after_writes_ok :: "system_state \<Rightarrow> bool" where
  "system_primary_after_writes_ok st \<longleftrightarrow>
     (\<forall>w awa. sys_primary_after_writes st w = Some awa \<longrightarrow>
        w \<in> sys_accepted_writes st
        \<and> primary_write_logged (sys_primary st) w awa
        \<and> (w \<in> sys_acked_writes st \<longrightarrow> after_write_may_respond awa))"

lemma system_primary_after_writes_okD:
  assumes "system_primary_after_writes_ok st" and "sys_primary_after_writes st w = Some awa"
  shows "w \<in> sys_accepted_writes st"
    and "primary_write_logged (sys_primary st) w awa"
    and "w \<in> sys_acked_writes st \<Longrightarrow> after_write_may_respond awa"
  using assms by (auto simp: system_primary_after_writes_ok_def)

lemma primary_write_logged_mono:
  assumes "primary_write_logged pes w awa"
    and "\<And>l op. tl_ops (pes_translog pes) l = Some op \<Longrightarrow> tl_ops (pes_translog pes') l = Some op"
    and "\<And>l. translog_synced_covers (pes_translog pes) l \<Longrightarrow>
             translog_synced_covers (pes_translog pes') l"
  shows "primary_write_logged pes' w awa"
  using assms unfolding primary_write_logged_def by blast

lemma system_primary_after_writes_ok_frame:
  assumes inv: "system_primary_after_writes_ok st"
    and aw: "sys_primary_after_writes st' = sys_primary_after_writes st"
    and acc: "sys_accepted_writes st \<subseteq> sys_accepted_writes st'"
    and ack: "sys_acked_writes st' = sys_acked_writes st"
    and ops: "\<And>l op. tl_ops (pes_translog (sys_primary st)) l = Some op \<Longrightarrow>
                tl_ops (pes_translog (sys_primary st')) l = Some op"
    and cov: "\<And>l. translog_synced_covers (pes_translog (sys_primary st)) l \<Longrightarrow>
                translog_synced_covers (pes_translog (sys_primary st')) l"
  shows "system_primary_after_writes_ok st'"
  unfolding system_primary_after_writes_ok_def
proof (intro allI impI)
  fix w awa
  assume "sys_primary_after_writes st' w = Some awa"
  then have a: "sys_primary_after_writes st w = Some awa" using aw by simp
  have d: "w \<in> sys_accepted_writes st" "primary_write_logged (sys_primary st) w awa"
    "w \<in> sys_acked_writes st \<Longrightarrow> after_write_may_respond awa"
    using system_primary_after_writes_okD[OF inv a] by blast+
  show "w \<in> sys_accepted_writes st' \<and> primary_write_logged (sys_primary st') w awa
        \<and> (w \<in> sys_acked_writes st' \<longrightarrow> after_write_may_respond awa)"
    using d acc ack primary_write_logged_mono[OF d(2) ops cov] by auto
qed

text \<open>A step that changes one write's action, and may sync the primary's translog.\<close>

lemma system_primary_after_writes_ok_update:
  assumes inv: "system_primary_after_writes_ok st"
    and aw': "sys_primary_after_writes st' = (sys_primary_after_writes st)(w \<mapsto> awa')"
    and aw: "sys_primary_after_writes st w = Some awa"
    and acc: "sys_accepted_writes st' = sys_accepted_writes st"
    and ack: "sys_acked_writes st' = sys_acked_writes st"
    and ops: "\<And>l op. tl_ops (pes_translog (sys_primary st)) l = Some op \<Longrightarrow>
                tl_ops (pes_translog (sys_primary st')) l = Some op"
    and cov: "\<And>l. translog_synced_covers (pes_translog (sys_primary st)) l \<Longrightarrow>
                translog_synced_covers (pes_translog (sys_primary st')) l"
    and logged: "primary_write_logged (sys_primary st) w awa \<Longrightarrow>
                   primary_write_logged (sys_primary st') w awa'"
    and resp: "w \<in> sys_acked_writes st \<Longrightarrow> after_write_may_respond awa \<Longrightarrow>
                 after_write_may_respond awa'"
  shows "system_primary_after_writes_ok st'"
  unfolding system_primary_after_writes_ok_def
proof (intro allI impI)
  fix w' b
  assume a: "sys_primary_after_writes st' w' = Some b"
  show "w' \<in> sys_accepted_writes st' \<and> primary_write_logged (sys_primary st') w' b
        \<and> (w' \<in> sys_acked_writes st' \<longrightarrow> after_write_may_respond b)"
  proof (cases "w' = w")
    case True
    then have b: "b = awa'" using a aw' by simp
    have d: "w \<in> sys_accepted_writes st" "primary_write_logged (sys_primary st) w awa"
      "w \<in> sys_acked_writes st \<Longrightarrow> after_write_may_respond awa"
      using system_primary_after_writes_okD[OF inv aw] by blast+
    show ?thesis using True b d acc ack logged resp by auto
  next
    case False
    then have b: "sys_primary_after_writes st w' = Some b" using a aw' by simp
    have d: "w' \<in> sys_accepted_writes st" "primary_write_logged (sys_primary st) w' b"
      "w' \<in> sys_acked_writes st \<Longrightarrow> after_write_may_respond b"
      using system_primary_after_writes_okD[OF inv b] by blast+
    show ?thesis using d acc ack primary_write_logged_mono[OF d(2) ops cov] by auto
  qed
qed

lemma after_write_may_respond_flags:
  assumes "after_write_may_respond awa"
  shows "\<not> awa_sync_pending awa" and "\<not> awa_refresh_pending awa"
    and "\<not> awa_sync_failed awa"
  using assms
  by (auto simp: after_write_may_respond_def after_write_pending_count_def split: if_splits)

lemma system_primary_after_writes_ok_initial:
  "system_primary_after_writes_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_primary_after_writes_ok_def system_initial_def)

lemma system_step_preserves_primary_after_writes_ok:
  assumes inv: "system_primary_after_writes_ok st"
    and bnd: "system_translogs_bounded st"
    and step: "system_step st st'"
  shows "system_primary_after_writes_ok st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_after_write_start w loc needs_refresh)
  let ?awa = "after_write_initial (sys_durability st) (Some loc) needs_refresh
                (pes_translog (sys_primary st))"
  have logged: "primary_write_logged (sys_primary st) w ?awa"
    using sys_after_write_start
    by (cases "sys_durability st")
       (simp_all add: primary_write_logged_def after_write_initial_def needs_request_sync_def)
  show ?thesis
    unfolding system_primary_after_writes_ok_def
  proof (intro allI impI)
    fix w' b
    assume a: "sys_primary_after_writes st' w' = Some b"
    show "w' \<in> sys_accepted_writes st' \<and> primary_write_logged (sys_primary st') w' b
          \<and> (w' \<in> sys_acked_writes st' \<longrightarrow> after_write_may_respond b)"
    proof (cases "w' = w")
      case True
      with a sys_after_write_start have "b = ?awa" by simp
      with True logged sys_after_write_start show ?thesis by simp
    next
      case False
      with a sys_after_write_start have b: "sys_primary_after_writes st w' = Some b" by simp
      have d: "w' \<in> sys_accepted_writes st" "primary_write_logged (sys_primary st) w' b"
        "w' \<in> sys_acked_writes st \<Longrightarrow> after_write_may_respond b"
        using system_primary_after_writes_okD[OF inv b] by blast+
      with sys_after_write_start show ?thesis by auto
    qed
  qed
next
  case (sys_after_write_finish_core w awa)
  show ?thesis
  proof (rule system_primary_after_writes_ok_update[OF inv _ sys_after_write_finish_core(2)])
    show "primary_write_logged (sys_primary st') w (after_write_finish_core awa)"
      if "primary_write_logged (sys_primary st) w awa"
      using that sys_after_write_finish_core
      by (simp add: primary_write_logged_def after_write_finish_core_def)
    show "after_write_may_respond (after_write_finish_core awa)"
      if "after_write_may_respond awa"
      using that
      by (simp add: after_write_may_respond_def after_write_pending_count_def
                    after_write_finish_core_def)
  qed (use sys_after_write_finish_core in simp_all)
next
  case (sys_after_write_sync w awa loc)
  let ?tr = "pes_translog (sys_primary st)"
  show ?thesis
  proof (rule system_primary_after_writes_ok_update[OF inv _ sys_after_write_sync(3)])
    show "primary_write_logged (sys_primary st') w (sync_after_write awa)"
      if "primary_write_logged (sys_primary st) w awa"
    proof -
      from that sys_after_write_sync have op: "tl_ops ?tr loc = Some (receipt_translog_op w)"
        by (auto simp: primary_write_logged_def)
      have "translog_synced_covers (translog_sync_up_to loc ?tr) loc"
        using op by (rule translog_sync_up_to_covers)
      with op sys_after_write_sync show ?thesis
        by (simp add: primary_write_logged_def sync_after_write_def)
    qed
    show "after_write_may_respond (sync_after_write awa)"
      if "w \<in> sys_acked_writes st" and "after_write_may_respond awa"
      using after_write_may_respond_flags(1)[OF that(2)] sys_after_write_sync by simp
  qed (use sys_after_write_sync translog_sync_keeps_covers in simp_all)
next
  case (sys_after_write_sync_fail w awa)
  show ?thesis
  proof (rule system_primary_after_writes_ok_update[OF inv _ sys_after_write_sync_fail(2)])
    show "primary_write_logged (sys_primary st') w (sync_after_write_fail awa)"
      if "primary_write_logged (sys_primary st) w awa"
      using that sys_after_write_sync_fail
      by (auto simp: primary_write_logged_def sync_after_write_fail_def)
    show "after_write_may_respond (sync_after_write_fail awa)"
      if "w \<in> sys_acked_writes st" and "after_write_may_respond awa"
      using after_write_may_respond_flags(1)[OF that(2)] sys_after_write_sync_fail by simp
  qed (use sys_after_write_sync_fail in simp_all)
next
  case (sys_after_write_refresh_immediate w awa loc)
  show ?thesis
  proof (rule system_primary_after_writes_ok_update[OF inv _ sys_after_write_refresh_immediate(2)])
    show "primary_write_logged (sys_primary st') w (after_write_finish_refresh awa)"
      if "primary_write_logged (sys_primary st) w awa"
      using that sys_after_write_refresh_immediate
      by (simp add: primary_write_logged_def after_write_finish_refresh_def)
    show "after_write_may_respond (after_write_finish_refresh awa)"
      if "w \<in> sys_acked_writes st" and "after_write_may_respond awa"
      using after_write_may_respond_flags(2)[OF that(2)] sys_after_write_refresh_immediate
      by simp
  qed (use sys_after_write_refresh_immediate in simp_all)
next
  case (sys_after_write_refresh_wait_until w awa)
  show ?thesis
  proof (rule system_primary_after_writes_ok_update[OF inv _ sys_after_write_refresh_wait_until(2)])
    show "primary_write_logged (sys_primary st') w (after_write_finish_refresh awa)"
      if "primary_write_logged (sys_primary st) w awa"
      using that sys_after_write_refresh_wait_until
      by (simp add: primary_write_logged_def after_write_finish_refresh_def)
    show "after_write_may_respond (after_write_finish_refresh awa)"
      if "w \<in> sys_acked_writes st" and "after_write_may_respond awa"
      using after_write_may_respond_flags(2)[OF that(2)] sys_after_write_refresh_wait_until
      by simp
  qed (use sys_after_write_refresh_wait_until in simp_all)
next
  case (sys_after_write_refresh_fail w awa)
  show ?thesis
  proof (rule system_primary_after_writes_ok_update[OF inv _ sys_after_write_refresh_fail(2)])
    show "primary_write_logged (sys_primary st') w (after_write_fail_refresh awa)"
      if "primary_write_logged (sys_primary st) w awa"
      using that sys_after_write_refresh_fail
      by (simp add: primary_write_logged_def after_write_fail_refresh_def)
    show "after_write_may_respond (after_write_fail_refresh awa)"
      if "w \<in> sys_acked_writes st" and "after_write_may_respond awa"
      using after_write_may_respond_flags(2)[OF that(2)] sys_after_write_refresh_fail by simp
  qed (use sys_after_write_refresh_fail in simp_all)
next
  case (sys_ack_write w)
  show ?thesis
    unfolding system_primary_after_writes_ok_def
  proof (intro allI impI)
    fix w' b
    assume a: "sys_primary_after_writes st' w' = Some b"
    then have b: "sys_primary_after_writes st w' = Some b" using sys_ack_write by simp
    have d: "w' \<in> sys_accepted_writes st" "primary_write_logged (sys_primary st) w' b"
      "w' \<in> sys_acked_writes st \<Longrightarrow> after_write_may_respond b"
      using system_primary_after_writes_okD[OF inv b] by blast+
    have "after_write_may_respond b" if "w' = w"
      using sys_ack_write b that by (auto simp: system_ack_ok_def split: option.splits)
    with d sys_ack_write show "w' \<in> sys_accepted_writes st' \<and> primary_write_logged (sys_primary st') w' b
          \<and> (w' \<in> sys_acked_writes st' \<longrightarrow> after_write_may_respond b)"
      by auto
  qed
next
  case (sys_primary_write_locked req pt)
  then have st': "st' = system_apply_primary_write req pt st" by simp
  let ?tr = "pes_translog (sys_primary st)"
  have eng: "translog_bounded ?tr" using bnd by (simp add: system_translogs_bounded_def)
  show ?thesis
  proof (rule system_primary_after_writes_ok_frame[OF inv])
    show "sys_primary_after_writes st' = sys_primary_after_writes st"
      by (simp add: st' system_apply_primary_write_preserves_after_write)
    show "sys_acked_writes st' = sys_acked_writes st"
      by (simp add: st' system_apply_primary_write_preserves_receipt_fields)
    show "sys_accepted_writes st \<subseteq> sys_accepted_writes st'"
      by (cases "primary_write_ok (sys_primary st) req")
         (auto simp: st' system_apply_primary_write_accept system_apply_primary_write_reject)
    show "tl_ops (pes_translog (sys_primary st')) l = Some op"
      if "tl_ops ?tr l = Some op" for l op
    proof (cases "primary_write_ok (sys_primary st) req")
      case True
      have "l \<noteq> Translog_location (tl_generation ?tr) (tl_next_offset ?tr) 1"
        using that translog_bounded_fresh(1)[OF eng, of 1] by auto
      with that True show ?thesis
        by (simp add: st' system_apply_primary_write_accept apply_primary_accept_translog
                      translog_append_ops)
    next
      case False
      with that show ?thesis by (simp add: st' system_apply_primary_write_reject)
    qed
    show "translog_synced_covers (pes_translog (sys_primary st')) l"
      if "translog_synced_covers ?tr l" for l
      using that
      by (cases "primary_write_ok (sys_primary st) req")
         (simp_all add: st' system_apply_primary_write_accept apply_primary_accept_translog
                        system_apply_primary_write_reject)
  qed
next
  case (sys_primary_flush p loc)
  show ?thesis
    by (rule system_primary_after_writes_ok_frame[OF inv])
       (use sys_primary_flush translog_sync_keeps_covers in simp_all)
next
  case (sys_primary_translog_sync loc)
  show ?thesis
    by (rule system_primary_after_writes_ok_frame[OF inv])
       (use sys_primary_translog_sync translog_sync_keeps_covers in simp_all)
next
  case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
  show ?thesis
    by (rule system_primary_after_writes_ok_frame[OF inv])
       (use sys_promotion_activate in simp_all)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have st': "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  have "sys_primary_after_writes st' = sys_primary_after_writes st"
    by (simp add: st' system_apply_replica_permit_def Let_def split: prod.splits)
  then show ?thesis
    using inv
    by (simp add: system_primary_after_writes_ok_def st'
                  system_apply_replica_permit_preserves_receipts)
qed (use inv in \<open>simp_all add: system_primary_after_writes_ok_def system_set_cs_observer_def
                               system_hand_over_primary_def system_recover_from_store_def
                               system_restart_from_store_def
                               system_complete_relocation_handoff_def\<close>)

lemma system_reachable_primary_after_writes_ok:
  "system_reachable st \<Longrightarrow> system_primary_after_writes_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_primary_after_writes_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_primary_after_writes_ok system_reachable_translogs_bounded
    by blast
qed

text \<open>
  An acked write whose primary action was built under REQUEST has its
  location synced in the primary's translog.
\<close>

lemma reachable_acked_request_primary_synced:
  assumes r: "system_reachable st" and acked: "w \<in> sys_acked_writes st"
    and awa: "sys_primary_after_writes st w = Some awa"
    and req: "awa_durability awa = Durability_request"
  shows "\<exists>loc. awa_location awa = Some loc
           \<and> tl_ops (pes_translog (sys_primary st)) loc = Some (receipt_translog_op w)
           \<and> translog_synced_covers (pes_translog (sys_primary st)) loc"
proof -
  have inv: "system_primary_after_writes_ok st"
    by (rule system_reachable_primary_after_writes_ok[OF r])
  have may: "after_write_may_respond awa"
    by (rule system_primary_after_writes_okD(3)[OF inv awa acked])
  have "primary_write_logged (sys_primary st) w awa"
    by (rule system_primary_after_writes_okD(2)[OF inv awa])
  with req after_write_may_respond_flags(1,3)[OF may] show ?thesis
    by (auto simp: primary_write_logged_def)
qed

subsection \<open>Refresh policies (M107, FIDELITY_GAPS A8)\<close>

text \<open>
  While reads are allowed, a write whose refresh policy is IMMEDIATE or
  WAIT_UNTIL is refreshed once its primary action has finished its refresh
  without failing, and so once it is acked. An IMMEDIATE action refreshes the
  external reader; a WAIT_UNTIL action finishes only once the write is
  refreshed, or while reads are not allowed. The post-recovery refresh that
  allows reads refreshes every accepted write. Every engine change drops the
  actions and the acks.
\<close>

definition system_refresh_policies_ok :: "system_state \<Rightarrow> bool" where
  "system_refresh_policies_ok st \<longleftrightarrow>
     (\<forall>w awa. sys_primary_after_writes st w = Some awa \<longrightarrow>
        wr_refresh_policy w \<noteq> Refresh_none \<longrightarrow>
        \<not> awa_refresh_pending awa \<longrightarrow> \<not> awa_refresh_failed awa \<longrightarrow>
        rls_allowed (sys_listeners st) \<longrightarrow> w \<in> sys_refreshed_writes st)
     \<and> (\<forall>w \<in> sys_acked_writes st. wr_refresh_policy w \<noteq> Refresh_none \<longrightarrow>
          rls_allowed (sys_listeners st) \<longrightarrow> w \<in> sys_refreshed_writes st)"

lemma system_refresh_policies_ok_initial:
  "system_refresh_policies_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_refresh_policies_ok_def system_initial_def)

lemma after_write_may_respond_refresh_done:
  assumes "after_write_may_respond awa"
  shows "\<not> awa_refresh_pending awa" and "\<not> awa_refresh_failed awa"
  using assms
  by (auto simp: after_write_may_respond_def after_write_pending_count_def split: if_splits)

text \<open>A step that refreshes every accepted write and keeps the actions and the acks.\<close>

lemma system_refresh_policies_ok_refreshed_all:
  assumes pa: "system_primary_after_writes_ok st"
    and wr: "system_write_receipts_ok st"
    and aw: "sys_primary_after_writes st' = sys_primary_after_writes st"
    and ack: "sys_acked_writes st' = sys_acked_writes st"
    and refreshed: "sys_refreshed_writes st' = sys_accepted_writes st"
  shows "system_refresh_policies_ok st'"
proof -
  have "w \<in> sys_accepted_writes st" if "sys_primary_after_writes st w = Some awa" for w awa
    using system_primary_after_writes_okD(1)[OF pa that] .
  moreover have "sys_acked_writes st \<subseteq> sys_accepted_writes st"
    using wr by (simp add: system_write_receipts_ok_def)
  ultimately show ?thesis
    using aw ack refreshed unfolding system_refresh_policies_ok_def by auto
qed

lemma system_step_preserves_refresh_policies_ok:
  assumes inv: "system_refresh_policies_ok st"
    and pa: "system_primary_after_writes_ok st"
    and wr: "system_write_receipts_ok st"
    and step: "system_step st st'"
  shows "system_refresh_policies_ok st'"
  using step
proof (cases rule: system_step.cases)
  case (sys_after_write_start w loc needs_refresh)
  then show ?thesis
    using inv
    by (auto simp: system_refresh_policies_ok_def after_write_initial_def split: if_splits)
next
  case (sys_after_write_finish_core w awa)
  then show ?thesis
    using inv
    by (auto simp: system_refresh_policies_ok_def after_write_finish_core_def split: if_splits)
next
  case (sys_after_write_sync w awa loc)
  then show ?thesis
    using inv
    by (auto simp: system_refresh_policies_ok_def sync_after_write_def
             split: if_splits option.splits)
next
  case (sys_after_write_sync_fail w awa)
  then show ?thesis
    using inv
    by (auto simp: system_refresh_policies_ok_def sync_after_write_fail_def split: if_splits)
next
  case (sys_after_write_refresh_immediate w awa loc)
  show ?thesis
  proof (cases "rls_allowed (sys_listeners st)")
    case True
    have acc: "w' \<in> sys_accepted_writes st" if "sys_primary_after_writes st w' = Some b" for w' b
      using system_primary_after_writes_okD(1)[OF pa that] .
    have "sys_acked_writes st \<subseteq> sys_accepted_writes st"
      using wr by (simp add: system_write_receipts_ok_def)
    with acc True sys_after_write_refresh_immediate show ?thesis
      by (auto simp: system_refresh_policies_ok_def rls_allowed_post_write_refresh
               split: if_splits)
  next
    case False
    with sys_after_write_refresh_immediate show ?thesis
      by (simp add: system_refresh_policies_ok_def rls_allowed_post_write_refresh)
  qed
next
  case (sys_after_write_refresh_wait_until w awa)
  then show ?thesis
    using inv
    by (auto simp: system_refresh_policies_ok_def after_write_finish_refresh_def split: if_splits)
next
  case (sys_after_write_refresh_fail w awa)
  then show ?thesis
    using inv
    by (auto simp: system_refresh_policies_ok_def after_write_fail_refresh_def split: if_splits)
next
  case (sys_ack_write w)
  have new: "w \<in> sys_refreshed_writes st"
    if pol: "wr_refresh_policy w \<noteq> Refresh_none" and al: "rls_allowed (sys_listeners st)"
  proof (cases "sys_primary_after_writes st w")
    case None
    with sys_ack_write(2) pol show ?thesis by (auto simp: system_ack_ok_def)
  next
    case (Some awa)
    with sys_ack_write(2) have "after_write_may_respond awa"
      by (simp add: system_ack_ok_def split: option.splits)
    with Some inv pol al show ?thesis
      using after_write_may_respond_refresh_done[of awa]
      by (auto simp: system_refresh_policies_ok_def)
  qed
  show ?thesis
    using inv new sys_ack_write(1) by (auto simp: system_refresh_policies_ok_def)
next
  case sys_public_shard_refresh
  show ?thesis
  proof (cases "rls_allowed (sys_listeners st)")
    case True
    show ?thesis
      by (rule system_refresh_policies_ok_refreshed_all[OF pa wr])
         (use sys_public_shard_refresh True in simp_all)
  next
    case False
    with inv sys_public_shard_refresh show ?thesis
      by (simp add: system_refresh_policies_ok_def public_shard_refresh_preserves_allowed)
  qed
next
  case sys_primary_post_recovery
  show ?thesis
    by (rule system_refresh_policies_ok_refreshed_all[OF pa wr])
       (use sys_primary_post_recovery in simp_all)
next
  case (sys_force_refresh_wait_until max_listeners)
  show ?thesis
  proof (cases "rls_allowed (sys_listeners st)
                \<and> \<not> length (rls_listeners (sys_listeners st)) < max_listeners")
    case True
    show ?thesis
      by (rule system_refresh_policies_ok_refreshed_all[OF pa wr])
         (use sys_force_refresh_wait_until True in simp_all)
  next
    case False
    with inv sys_force_refresh_wait_until show ?thesis
      by (simp add: system_refresh_policies_ok_def force_refresh_preserves_allowed)
  qed
next
  case (sys_primary_write_locked req pt)
  then show ?thesis
    using inv
    by (simp add: system_refresh_policies_ok_def system_apply_primary_write_preserves_after_write
                  system_apply_primary_write_preserves_receipt_fields
                  system_apply_primary_write_preserves_allowed)
next
  case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
  then have st': "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
    by (metis snd_conv)
  have "sys_primary_after_writes st' = sys_primary_after_writes st"
    by (simp add: st' system_apply_replica_permit_def Let_def split: prod.splits)
  then show ?thesis
    using inv
    by (simp add: system_refresh_policies_ok_def st'
                  system_apply_replica_permit_preserves_receipts
                  system_apply_replica_permit_preserves_listeners)
qed (use inv in \<open>simp_all add: system_refresh_policies_ok_def system_set_cs_observer_def
                               system_hand_over_primary_def system_recover_from_store_def
                               system_restart_from_store_def
                               system_complete_relocation_handoff_def\<close>)

lemma system_reachable_refresh_policies_ok:
  "system_reachable st \<Longrightarrow> system_refresh_policies_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_refresh_policies_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_refresh_policies_ok system_reachable_primary_after_writes_ok
          system_reachable_write_receipts_ok
    by blast
qed

lemma reachable_acked_refresh_policy_refreshed:
  assumes "system_reachable st" and "w \<in> sys_acked_writes st"
    and "wr_refresh_policy w \<noteq> Refresh_none" and "rls_allowed (sys_listeners st)"
  shows "w \<in> sys_refreshed_writes st"
  using system_reachable_refresh_policies_ok[OF assms(1)] assms(2-4)
  by (auto simp: system_refresh_policies_ok_def)

end
