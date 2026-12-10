theory Failover
  imports Restart_Durability
begin

section \<open>The max seqno of updates across replication\<close>

text \<open>
  M109 (FIDELITY_GAPS A9, B3's replica half). A copy appends an index
  operation to Lucene without looking for an older copy of its document when
  its max seqno of updates and deletes is at or below its processed
  checkpoint (\<^verbatim>\<open>InternalEngine.planIndexingAsNonPrimary\<close>,
  \<^verbatim>\<open>InternalEngine.java:2172-2205\<close>). The primary sends the value it holds after
  the write with each of the write's replica requests
  (\<^verbatim>\<open>ReplicationOperation.java:187\<close>, \<^verbatim>\<open>:359\<close>), and the copy first advances its
  own to it (\<^verbatim>\<open>IndexShard.java:4575-4576\<close>). \<^verbatim>\<open>Engine.java:2670-2703\<close> argues
  from two invariants for each operation O sent with value MSU(O): (I1) no
  operation on O's document has a seqno above MSU(O) and below O's; (I2) if
  MSU(O) is below O's seqno, the latest earlier operation on O's document, if
  any, is a delete. This theory proves both for the writes the primary
  replicates in its line (since the last primary change), and the two
  conclusions the javadoc draws for a copy.
\<close>

subsection \<open>Seqno bounds\<close>

text \<open>
  Every engine's and store's max seqno is at least \<^verbatim>\<open>NO_OPS_PERFORMED\<close>, so the
  primary assigns seqnos of at least 0 (asserted at \<^verbatim>\<open>InternalEngine.java:1396\<close>).
\<close>

lemma mark_replica_seq_processed_max:
  "lcp_max_seq_no (res_lcp (mark_replica_seq_processed s e)) =
     max (lcp_max_seq_no (res_lcp e)) s"
  by (simp add: mark_replica_seq_processed_def lcp_mark_processed_max_seq_no Let_def)

lemma replica_apply_step_max:
  "x \<le> lcp_max_seq_no (res_lcp e) \<Longrightarrow>
     x \<le> lcp_max_seq_no (res_lcp (snd (replica_apply_step op e)))"
  by (auto simp: replica_apply_step_def apply_replica_op_lcp
                 replica_mark_persisted_from_translog_def replica_add_to_translog_def
                 mark_replica_seq_processed_max
           split: replica_apply_outcome.split)

lemma replica_apply_step_msu:
  "res_msu (snd (replica_apply_step op e)) = res_msu e"
  by (simp add: replica_apply_step_def apply_replica_op_def
                replica_mark_persisted_from_translog_def replica_add_to_translog_def
                mark_replica_seq_processed_def Let_def
           split: replica_apply_outcome.split)

lemma replay_translog_op_max:
  "x \<le> lcp_max_seq_no (res_lcp e) \<Longrightarrow>
     x \<le> lcp_max_seq_no (res_lcp (replay_translog_op tlop e))"
  by (cases tlop)
     (auto simp: replay_translog_op_def replay_replica_op_def apply_replica_op_lcp
                 replica_mark_persisted_from_translog_def replica_add_to_translog_def
                 mark_replica_seq_processed_max lcp_mark_processed_max_seq_no
           split: replica_apply_outcome.split)

lemma replay_fold_max:
  "x \<le> lcp_max_seq_no (res_lcp e) \<Longrightarrow>
     x \<le> lcp_max_seq_no (res_lcp (replay_fold tr locs e))"
  by (induction locs arbitrary: e) (auto simp: replay_translog_op_max split: option.splits)

lemma restarted_primary_max:
  "db_max_seq_no db \<le> lcp_max_seq_no (pes_lcp (restarted_primary db locs))"
  using replay_fold_max[of "db_max_seq_no db" "store_engine db locs" "db_translog db" locs]
  by (simp add: restarted_primary_fields restart_engine_replay_fold store_engine_def
                store_lcp_def)

lemma seq_no_bound_fields:
  "lcp_max_seq_no (pes_lcp primary_engine_initial) = no_ops_performed"
  "lcp_max_seq_no (res_lcp replica_engine_initial) = no_ops_performed"
  "db_max_seq_no empty_store = no_ops_performed"
  "lcp_max_seq_no (pes_lcp (engine_of_replica e)) = lcp_max_seq_no (res_lcp e)"
  "lcp_max_seq_no (res_lcp (replica_engine_of_primary pes gcp tr)) =
     lcp_max_seq_no (pes_lcp pes)"
  "db_max_seq_no (primary_commit pes) = lcp_max_seq_no (pes_lcp pes)"
  "lcp_max_seq_no (res_lcp (replica_sync_translog loc e)) = lcp_max_seq_no (res_lcp e)"
  by (simp_all add: primary_engine_initial_def replica_engine_initial_def empty_store_def
                    engine_of_replica_def replica_engine_of_primary_def primary_commit_def
                    capture_baseline_def replica_sync_translog_def lcp_initial_def)

definition system_seq_no_bounds_ok :: "system_state \<Rightarrow> bool" where
  "system_seq_no_bounds_ok st \<longleftrightarrow>
     no_ops_performed \<le> lcp_max_seq_no (pes_lcp (sys_primary st))
     \<and> (\<forall>aid. no_ops_performed \<le> lcp_max_seq_no (res_lcp (sys_replicas st aid)))
     \<and> (\<forall>aid. no_ops_performed \<le> db_max_seq_no (sys_stores st aid))
     \<and> (\<forall>w \<in> sys_accepted_writes st. 0 \<le> wr_seq_no w)"

lemma system_seq_no_bounds_initial:
  "system_seq_no_bounds_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_seq_no_bounds_ok_def system_initial_def seq_no_bound_fields)

lemma system_step_preserves_seq_no_bounds:
  assumes inv: "system_seq_no_bounds_ok st" and step: "system_step st st'"
  shows "system_seq_no_bounds_ok st'"
proof -
  have eng: "no_ops_performed \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
    and rep: "\<And>aid. no_ops_performed \<le> lcp_max_seq_no (res_lcp (sys_replicas st aid))"
    and sto: "\<And>aid. no_ops_performed \<le> db_max_seq_no (sys_stores st aid)"
    and acc: "\<And>w. w \<in> sys_accepted_writes st \<Longrightarrow> 0 \<le> wr_seq_no w"
    using inv by (simp_all add: system_seq_no_bounds_ok_def)
  note f = seq_no_bound_fields
  show ?thesis
    using step
  proof (cases rule: system_step.cases)
    case (sys_recovery_initiate_tracking aid rr tracker')
    then show ?thesis using eng rep sto acc by (simp add: system_seq_no_bounds_ok_def f)
  next
    case (sys_start_promotion aid)
    have "no_ops_performed \<le> db_max_seq_no (closed_primary_stores st q)" for q
      using sto by (auto simp: closed_primary_stores_def split: option.split)
    then show ?thesis
      using sys_start_promotion rep
      by (simp add: system_seq_no_bounds_ok_def system_hand_over_primary_def f)
  next
    case (sys_relocation_complete_handoff rel source)
    then show ?thesis
      using eng rep sto acc
      by (simp add: system_seq_no_bounds_ok_def system_complete_relocation_handoff_def f)
  next
    case (sys_recover_from_store aid)
    then show ?thesis
      using rep sto by (simp add: system_seq_no_bounds_ok_def system_recover_from_store_def f)
  next
    case (sys_restart_from_store aid locs)
    have "no_ops_performed \<le> lcp_max_seq_no (pes_lcp (restarted_primary (sys_stores st aid) locs))"
      using sto[of aid] restarted_primary_max[of "sys_stores st aid" locs] by simp
    then show ?thesis
      using sys_restart_from_store rep sto
      by (simp add: system_seq_no_bounds_ok_def system_restart_from_store_def f)
  next
    case (sys_primary_write_locked req pt)
    then have st': "st' = system_apply_primary_write req pt st" by simp
    show ?thesis
    proof (cases "primary_write_ok (sys_primary st) req")
      case True
      have "no_ops_performed \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))"
        using eng True
        by (simp add: st' system_apply_primary_write_accept apply_primary_accept_max_seq_no)
      moreover have "\<forall>w \<in> sys_accepted_writes st'. 0 \<le> wr_seq_no w"
        using eng acc True
        by (auto simp: st' system_apply_primary_write_accept write_receipt_of_def
                       no_ops_performed_def)
      ultimately show ?thesis
        using rep sto
        by (simp add: system_seq_no_bounds_ok_def st'
                      system_apply_primary_write_preserves_crash_fields)
    next
      case False
      then show ?thesis
        using inv
        by (simp add: system_seq_no_bounds_ok_def st' system_apply_primary_write_reject
                      system_apply_primary_write_preserves_crash_fields)
    qed
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    then show ?thesis
      using eng rep sto acc
      by (simp add: system_seq_no_bounds_ok_def system_apply_replica_permit_def Let_def
               split: prod.splits)
  next
    case (sys_replica_write w rop aid needs_refresh)
    then show ?thesis
      using eng rep sto acc by (simp add: system_seq_no_bounds_ok_def f replica_apply_step_max)
  qed (use eng rep sto acc in \<open>simp_all add: system_seq_no_bounds_ok_def system_set_cs_observer_def
                                            f\<close>)
qed

lemma system_reachable_seq_no_bounds:
  "system_reachable st \<Longrightarrow> system_seq_no_bounds_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_seq_no_bounds_initial by auto
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_seq_no_bounds by blast
qed

lemma accepted_writes_finite:
  assumes "system_seq_no_bounds_ok st" and "system_write_receipts_ok st"
    and "system_occ_history_ok st"
  shows "finite (sys_accepted_writes st)"
proof -
  let ?A = "sys_accepted_writes st"
  have inj: "inj_on wr_seq_no ?A"
    using assms(3) by (auto simp: inj_on_def system_occ_history_ok_def)
  have "wr_seq_no ` ?A \<subseteq> {0 .. lcp_max_seq_no (pes_lcp (sys_primary st))}"
    using assms(1,2) by (auto simp: system_seq_no_bounds_ok_def system_write_receipts_ok_def)
  then have "finite (wr_seq_no ` ?A)" by (rule finite_subset) simp
  then show ?thesis using inj by (rule finite_imageD)
qed

lemma last_accepted_write_exists:
  assumes "finite A" and "w \<in> A"
  shows "\<exists>wl. last_accepted_write A wl \<and> wr_id wl = wr_id w"
proof -
  let ?S = "{w' \<in> A. wr_id w' = wr_id w}"
  have fin: "finite (wr_seq_no ` ?S)" by (rule finite_imageI) (use assms(1) in auto)
  have ne: "wr_seq_no ` ?S \<noteq> {}" using assms(2) by auto
  obtain wl where wl: "wl \<in> ?S" "wr_seq_no wl = Max (wr_seq_no ` ?S)"
    using Max_in[OF fin ne] by auto
  have "\<forall>w' \<in> A. wr_id w' = wr_id wl \<longrightarrow> wr_seq_no w' \<le> wr_seq_no wl"
    using wl Max_ge[OF fin] by auto
  then show ?thesis using wl by (auto simp: last_accepted_write_def)
qed

subsection \<open>Writes that advance the primary's max seqno of updates\<close>

text \<open>
  A write advances the primary's max seqno of updates and deletes when it is
  a delete or when its document was live on the primary just before it
  (\<open>primary_advances_msu\<close>). In the primary's line that is: the latest
  earlier write on the document is an index, or, with no earlier write in the
  line, the version the line started from is live.
\<close>

definition earlier_writes :: "write_receipt set \<Rightarrow> write_receipt \<Rightarrow> write_receipt set" where
  "earlier_writes A w = {w' \<in> A. wr_id w' = wr_id w \<and> wr_seq_no w' < wr_seq_no w}"

definition latest_earlier_write ::
  "write_receipt set \<Rightarrow> write_receipt \<Rightarrow> write_receipt \<Rightarrow> bool"
  where
  "latest_earlier_write A w w' \<longleftrightarrow>
     w' \<in> earlier_writes A w \<and> (\<forall>w'' \<in> earlier_writes A w. wr_seq_no w'' \<le> wr_seq_no w')"

definition live_before ::
  "(document_id \<Rightarrow> live_version_value option) \<Rightarrow> write_receipt set \<Rightarrow> write_receipt \<Rightarrow> bool"
  where
  "live_before R A w \<longleftrightarrow>
     (if earlier_writes A w = {} then version_is_live (R (wr_id w))
      else \<exists>w'. latest_earlier_write A w w' \<and> wr_kind w' = Primary_index)"

definition advances_msu ::
  "(document_id \<Rightarrow> live_version_value option) \<Rightarrow> write_receipt set \<Rightarrow> write_receipt \<Rightarrow> bool"
  where
  "advances_msu R A w \<longleftrightarrow> wr_kind w = Primary_delete \<or> live_before R A w"

lemma earlier_writes_insert_later:
  assumes "\<forall>w'' \<in> A. wr_seq_no w'' < wr_seq_no wn" and "w \<in> A"
  shows "earlier_writes (insert wn A) w = earlier_writes A w"
  using assms by (auto simp: earlier_writes_def)

lemma advances_msu_insert_later:
  assumes "\<forall>w'' \<in> A. wr_seq_no w'' < wr_seq_no wn" and "w \<in> A"
  shows "advances_msu R (insert wn A) w = advances_msu R A w"
  using earlier_writes_insert_later[OF assms]
  by (simp add: advances_msu_def live_before_def latest_earlier_write_def)

lemma earlier_writes_of_new:
  assumes "\<forall>w'' \<in> A. wr_seq_no w'' < wr_seq_no wn"
  shows "earlier_writes (insert wn A) wn = {w' \<in> A. wr_id w' = wr_id wn}"
  using assms by (auto simp: earlier_writes_def)

lemma latest_earlier_write_of_new:
  assumes "\<forall>w'' \<in> A. wr_seq_no w'' < wr_seq_no wn"
    and "last_accepted_write A wl" and "wr_id wl = wr_id wn"
  shows "latest_earlier_write (insert wn A) wn wl"
  using assms earlier_writes_of_new[OF assms(1)]
  by (auto simp: latest_earlier_write_def last_accepted_write_def)

text \<open>
  The primary's current version of a document, which decides whether a new
  write advances the max seqno of updates, is live exactly when the
  document is live before the write in the line.
\<close>

lemma current_version_live_before:
  assumes occ: "system_occ_history_ok st" and fin: "finite (sys_accepted_writes st)"
    and later: "\<forall>w'' \<in> sys_accepted_writes st. wr_seq_no w'' < wr_seq_no wn"
  shows "version_is_live (primary_current_version (sys_primary st) (wr_id wn)) \<longleftrightarrow>
           live_before (sys_restored_versions st) (insert wn (sys_accepted_writes st)) wn"
proof -
  let ?A = "sys_accepted_writes st"
  have E: "earlier_writes (insert wn ?A) wn = {w' \<in> ?A. wr_id w' = wr_id wn}"
    using later by (rule earlier_writes_of_new)
  show ?thesis
  proof (cases "\<exists>w' \<in> ?A. wr_id w' = wr_id wn")
    case False
    then have "primary_current_version (sys_primary st) (wr_id wn) =
                 sys_restored_versions st (wr_id wn)"
      using occ by (auto simp: system_occ_history_ok_def system_current_version_def)
    moreover have "earlier_writes (insert wn ?A) wn = {}" using E False by auto
    ultimately show ?thesis by (simp add: live_before_def)
  next
    case True
    then obtain w0 where w0: "w0 \<in> ?A" "wr_id w0 = wr_id wn" by blast
    obtain wl where wl: "last_accepted_write ?A wl" "wr_id wl = wr_id wn"
      using last_accepted_write_exists[OF fin w0(1)] w0(2) by auto
    have cur: "primary_current_version (sys_primary st) (wr_id wn) = Some (receipt_version wl)"
      using occ wl by (auto simp: system_occ_history_ok_def system_current_version_def)
    have ne: "earlier_writes (insert wn ?A) wn \<noteq> {}" using E w0 by auto
    have latest: "latest_earlier_write (insert wn ?A) wn w' \<longleftrightarrow> w' = wl" for w'
    proof
      assume l: "latest_earlier_write (insert wn ?A) wn w'"
      then have w'A: "w' \<in> ?A" "wr_id w' = wr_id wn"
        using E by (auto simp: latest_earlier_write_def)
      have "wl \<in> earlier_writes (insert wn ?A) wn"
        using E wl by (auto simp: last_accepted_write_def)
      then have "wr_seq_no wl \<le> wr_seq_no w'" using l by (auto simp: latest_earlier_write_def)
      moreover have "wr_seq_no w' \<le> wr_seq_no wl"
        using wl w'A by (auto simp: last_accepted_write_def)
      ultimately have "wr_seq_no w' = wr_seq_no wl" by simp
      then show "w' = wl"
        using occ w'A(1) wl(1) by (auto simp: system_occ_history_ok_def last_accepted_write_def)
    next
      assume "w' = wl"
      then show "latest_earlier_write (insert wn ?A) wn w'"
        using latest_earlier_write_of_new[OF later wl] by simp
    qed
    show ?thesis
      using cur ne latest
      by (auto simp: live_before_def version_is_live_def receipt_version_def
                     is_delete_version_def
               split: primary_write_kind.splits)
  qed
qed

subsection \<open>The invariant\<close>

text \<open>
  The primary's max seqno of updates covers every write in its line that has
  a later write on the same document, and every write that advanced it. Each
  replication operation carries a value no greater than the primary's that
  covers the same writes up to its own, and a copy that has applied a write in
  the line holds at least the value the write was sent with.
\<close>

definition system_rop_msus :: "system_state \<Rightarrow> write_receipt \<Rightarrow> seq_no option" where
  "system_rop_msus st w = map_option rop_msu (sys_replications st w)"

definition system_msu_ok :: "system_state \<Rightarrow> bool" where
  "system_msu_ok st \<longleftrightarrow>
     (\<forall>w \<in> sys_accepted_writes st.
        (\<forall>w' \<in> earlier_writes (sys_accepted_writes st) w.
           wr_seq_no w' \<le> pes_msu (sys_primary st))
        \<and> (advances_msu (sys_restored_versions st) (sys_accepted_writes st) w \<longrightarrow>
             wr_seq_no w \<le> pes_msu (sys_primary st)))
     \<and> (\<forall>w m. system_rop_msus st w = Some m \<longrightarrow>
          m \<le> pes_msu (sys_primary st)
          \<and> (\<forall>w' \<in> earlier_writes (sys_accepted_writes st) w. wr_seq_no w' \<le> m)
          \<and> (advances_msu (sys_restored_versions st) (sys_accepted_writes st) w \<longrightarrow>
               wr_seq_no w \<le> m))
     \<and> (\<forall>aid w m. sys_replica_after_writes st aid w \<noteq> None \<longrightarrow>
          system_rop_msus st w = Some m \<longrightarrow> 0 \<le> m \<longrightarrow>
          m \<le> res_msu (sys_replicas st aid))"

lemma system_rop_msus_Some:
  "sys_replications st w = Some rop \<Longrightarrow> system_rop_msus st w = Some (rop_msu rop)"
  by (simp add: system_rop_msus_def)

lemma system_msu_ok_cong:
  assumes "sys_accepted_writes b = sys_accepted_writes a"
    and "sys_restored_versions b = sys_restored_versions a"
    and "system_rop_msus b = system_rop_msus a"
    and "\<And>aid w. (sys_replica_after_writes b aid w = None) =
                   (sys_replica_after_writes a aid w = None)"
    and "pes_msu (sys_primary b) = pes_msu (sys_primary a)"
    and "\<And>aid. res_msu (sys_replicas b aid) = res_msu (sys_replicas a aid)"
  shows "system_msu_ok b = system_msu_ok a"
  using assms by (simp add: system_msu_ok_def)

lemma system_msu_ok_initial:
  "system_msu_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_msu_ok_def system_initial_def system_rop_msus_def)

lemma replica_permit_msu_mono:
  "rps_msu st \<le> rps_msu (snd (acquire_replica_permit_with_effects op_term gcp msu_marker st))"
  by (auto simp: acquire_replica_permit_with_effects_def advance_msu_from_primary_def
                 update_global_checkpoint_on_replica_def advance_msu_monotone
           split: option.split prod.split bool.split)

lemma system_step_preserves_msu_ok:
  assumes inv: "system_msu_ok st"
    and bounds: "system_seq_no_bounds_ok st"
    and wr: "system_write_receipts_ok st"
    and occ: "system_occ_history_ok st"
    and raw: "system_replica_after_writes_ok st"
    and step: "system_step st st'"
  shows "system_msu_ok st'"
proof -
  let ?A = "sys_accepted_writes st"
  let ?R = "sys_restored_versions st"
  let ?msu = "pes_msu (sys_primary st)"
  have P1: "\<And>w w'. w \<in> ?A \<Longrightarrow> w' \<in> earlier_writes ?A w \<Longrightarrow> wr_seq_no w' \<le> ?msu"
    and P2: "\<And>w. w \<in> ?A \<Longrightarrow> advances_msu ?R ?A w \<Longrightarrow> wr_seq_no w \<le> ?msu"
    and R0: "\<And>w m. system_rop_msus st w = Some m \<Longrightarrow> m \<le> ?msu"
    and R1: "\<And>w m w'. system_rop_msus st w = Some m \<Longrightarrow> w' \<in> earlier_writes ?A w \<Longrightarrow>
               wr_seq_no w' \<le> m"
    and R2: "\<And>w m. system_rop_msus st w = Some m \<Longrightarrow> advances_msu ?R ?A w \<Longrightarrow>
               wr_seq_no w \<le> m"
    and Q: "\<And>aid w m. sys_replica_after_writes st aid w \<noteq> None \<Longrightarrow>
              system_rop_msus st w = Some m \<Longrightarrow> 0 \<le> m \<Longrightarrow>
              m \<le> res_msu (sys_replicas st aid)"
    using inv by (simp_all add: system_msu_ok_def)
  have dom: "\<And>w m. system_rop_msus st w = Some m \<Longrightarrow> w \<in> ?A"
    using wr by (auto simp: system_rop_msus_def system_write_receipts_ok_def)
  show ?thesis
    using step
  proof (cases rule: system_step.cases)
    case (sys_primary_write_locked req pt)
    then have st': "st' = system_apply_primary_write req pt st" by simp
    have rops: "system_rop_msus st' = system_rop_msus st"
      by (simp add: st' system_rop_msus_def system_apply_primary_write_preserves_replication
                    fun_eq_iff)
    have restored: "sys_restored_versions st' = ?R"
      and aw: "sys_replica_after_writes st' = sys_replica_after_writes st"
      and reps: "sys_replicas st' = sys_replicas st"
      by (simp_all add: st' system_apply_primary_write_preserves_receipt_fields
                        system_apply_primary_write_preserves_replica_after_writes)
    show ?thesis
    proof (cases "primary_write_ok (sys_primary st) req")
      case False
      have accR: "sys_accepted_writes st' = ?A" and primR: "sys_primary st' = sys_primary st"
        using False by (simp_all add: st' system_apply_primary_write_reject)
      have "system_msu_ok st' = system_msu_ok st"
        by (rule system_msu_ok_cong) (simp_all add: accR primR rops restored aw reps)
      then show ?thesis using inv by simp
    next
      case True
      let ?pes = "sys_primary st"
      let ?n = "lcp_max_seq_no (pes_lcp ?pes) + 1"
      let ?wn = "write_receipt_of req pt ?n (primary_assigned_version req ?pes)"
      let ?mode = "fst (primary_auto_id_step req (pes_auto_id ?pes))"
      let ?msu' = "pes_msu (sys_primary st')"
      have prim: "sys_primary st' = snd (apply_primary_accept req pt ?pes)"
        and acc: "sys_accepted_writes st' = insert ?wn ?A"
        using True by (simp_all add: st' system_apply_primary_write_accept)
      have msu': "?msu' = (if primary_advances_msu req ?mode ?pes
                           then advance_msu_on_update_or_delete ?n ?msu else ?msu)"
        using prim by (simp add: apply_primary_accept_msu)
      have n0: "0 \<le> ?n"
        using bounds by (simp add: system_seq_no_bounds_ok_def no_ops_performed_def)
      have later: "\<forall>w'' \<in> ?A. wr_seq_no w'' < wr_seq_no ?wn"
        using wr by (auto simp: system_write_receipts_ok_def write_receipt_of_def)
      have id_wn: "wr_id ?wn = pwr_id req" and seq_wn: "wr_seq_no ?wn = ?n"
        and kind_wn: "wr_kind ?wn = pwr_kind req"
        by (simp_all add: write_receipt_of_def)
      have mono: "?msu \<le> ?msu'"
        using msu' by (simp add: advance_msu_on_update_or_delete_def advance_msu_monotone)
      have fin: "finite ?A" by (rule accepted_writes_finite[OF bounds wr occ])
      have live: "version_is_live (primary_current_version ?pes (pwr_id req)) \<longleftrightarrow>
                    live_before ?R (insert ?wn ?A) ?wn"
        using current_version_live_before[OF occ fin later] id_wn by simp
      have fresh: "primary_append_only_fresh req ?pes" using sys_primary_write_locked by simp
      have add_not_live: "\<not> version_is_live (primary_current_version ?pes (pwr_id req))"
        if "?mode = Some Lucene_add_document"
        using fresh that
        by (simp add: primary_append_only_fresh_def primary_current_version_def
                      resolve_doc_version_def lucene_version_of_def version_is_live_def)
      have wn_ok: "(\<forall>w' \<in> earlier_writes (insert ?wn ?A) ?wn. wr_seq_no w' \<le> ?msu')
                   \<and> (advances_msu ?R (insert ?wn ?A) ?wn \<longrightarrow> wr_seq_no ?wn \<le> ?msu')"
      proof (cases "primary_advances_msu req ?mode ?pes")
        case True
        then have "?n \<le> ?msu'"
          using msu' n0
          by (simp add: advance_msu_on_update_or_delete_def advance_max_seq_no_of_updates_def
                        is_assigned_seq_no_def)
        moreover have "\<forall>w' \<in> earlier_writes (insert ?wn ?A) ?wn. wr_seq_no w' < ?n"
          using seq_wn by (auto simp: earlier_writes_def)
        ultimately show ?thesis using seq_wn by fastforce
      next
        case False
        have kind: "pwr_kind req = Primary_index"
          using False by (cases "pwr_kind req") (auto simp: primary_advances_msu_def)
        have nl: "\<not> version_is_live (primary_current_version ?pes (pwr_id req))"
          using False add_not_live by (auto simp: primary_advances_msu_def)
        have eq: "?msu' = ?msu" using msu' False by simp
        have nlb: "\<not> live_before ?R (insert ?wn ?A) ?wn" using nl live by simp
        have "\<forall>w' \<in> earlier_writes (insert ?wn ?A) ?wn. wr_seq_no w' \<le> ?msu"
        proof
          fix w'
          assume w': "w' \<in> earlier_writes (insert ?wn ?A) ?wn"
          then have ne: "earlier_writes (insert ?wn ?A) ?wn \<noteq> {}" by auto
          have w'A: "w' \<in> ?A" "wr_id w' = pwr_id req"
            using w' earlier_writes_of_new[OF later] id_wn by auto
          obtain wl where wl: "last_accepted_write ?A wl" "wr_id wl = pwr_id req"
            using last_accepted_write_exists[OF fin w'A(1)] w'A(2) by auto
          have lat: "latest_earlier_write (insert ?wn ?A) ?wn wl"
            using latest_earlier_write_of_new[OF later wl(1)] wl(2) id_wn by simp
          have "wr_kind wl \<noteq> Primary_index" using nlb ne lat by (auto simp: live_before_def)
          then have "wr_kind wl = Primary_delete" by (cases "wr_kind wl") auto
          then have "wr_seq_no wl \<le> ?msu"
            using P2[of wl] wl(1) by (simp add: last_accepted_write_def advances_msu_def)
          moreover have "wr_seq_no w' \<le> wr_seq_no wl"
            using wl w'A by (auto simp: last_accepted_write_def)
          ultimately show "wr_seq_no w' \<le> ?msu" by simp
        qed
        then show ?thesis using eq nlb kind kind_wn by (simp add: advances_msu_def)
      qed
      have c1: "\<forall>w \<in> sys_accepted_writes st'.
                  (\<forall>w' \<in> earlier_writes (sys_accepted_writes st') w. wr_seq_no w' \<le> ?msu')
                  \<and> (advances_msu (sys_restored_versions st') (sys_accepted_writes st') w \<longrightarrow>
                       wr_seq_no w \<le> ?msu')"
      proof
        fix w
        assume "w \<in> sys_accepted_writes st'"
        then have "w = ?wn \<or> w \<in> ?A" using acc by simp
        then show "(\<forall>w' \<in> earlier_writes (sys_accepted_writes st') w. wr_seq_no w' \<le> ?msu')
                   \<and> (advances_msu (sys_restored_versions st') (sys_accepted_writes st') w \<longrightarrow>
                        wr_seq_no w \<le> ?msu')"
        proof
          assume "w = ?wn"
          then show ?thesis using wn_ok acc restored by simp
        next
          assume wA: "w \<in> ?A"
          have e: "earlier_writes (insert ?wn ?A) w = earlier_writes ?A w"
            by (rule earlier_writes_insert_later[OF later wA])
          have a: "advances_msu ?R (insert ?wn ?A) w = advances_msu ?R ?A w"
            by (rule advances_msu_insert_later[OF later wA])
          show ?thesis using P1[OF wA] P2[OF wA] e a mono acc restored by fastforce
        qed
      qed
      have c2: "\<forall>w m. system_rop_msus st' w = Some m \<longrightarrow>
                  m \<le> ?msu'
                  \<and> (\<forall>w' \<in> earlier_writes (sys_accepted_writes st') w. wr_seq_no w' \<le> m)
                  \<and> (advances_msu (sys_restored_versions st') (sys_accepted_writes st') w \<longrightarrow>
                       wr_seq_no w \<le> m)"
      proof (intro allI impI)
        fix w m
        assume "system_rop_msus st' w = Some m"
        then have r: "system_rop_msus st w = Some m" using rops by simp
        have wA: "w \<in> ?A" using dom[OF r] .
        have e: "earlier_writes (insert ?wn ?A) w = earlier_writes ?A w"
          by (rule earlier_writes_insert_later[OF later wA])
        have a: "advances_msu ?R (insert ?wn ?A) w = advances_msu ?R ?A w"
          by (rule advances_msu_insert_later[OF later wA])
        show "m \<le> ?msu'
              \<and> (\<forall>w' \<in> earlier_writes (sys_accepted_writes st') w. wr_seq_no w' \<le> m)
              \<and> (advances_msu (sys_restored_versions st') (sys_accepted_writes st') w \<longrightarrow>
                   wr_seq_no w \<le> m)"
          using R0[OF r] R1[OF r] R2[OF r] e a mono acc restored by fastforce
      qed
      have c3: "\<forall>aid w m. sys_replica_after_writes st' aid w \<noteq> None \<longrightarrow>
                  system_rop_msus st' w = Some m \<longrightarrow> 0 \<le> m \<longrightarrow>
                  m \<le> res_msu (sys_replicas st' aid)"
        using Q by (simp add: rops aw reps)
      show ?thesis using c1 c2 c3 by (simp add: system_msu_ok_def)
    qed
  next
    case (sys_mark_primary_applied w)
    have rops: "system_rop_msus st' = (system_rop_msus st)(w \<mapsto> ?msu)"
      using sys_mark_primary_applied
      by (simp add: system_rop_msus_def fun_eq_iff mark_primary_applied_fields)
    have frame: "sys_accepted_writes st' = ?A" "sys_restored_versions st' = ?R"
      "sys_replica_after_writes st' = sys_replica_after_writes st"
      "sys_primary st' = sys_primary st" "sys_replicas st' = sys_replicas st"
      using sys_mark_primary_applied by simp_all
    have no_aw: "sys_replica_after_writes st aid w = None" for aid
    proof (rule ccontr)
      assume "sys_replica_after_writes st aid w \<noteq> None"
      then obtain awa where "sys_replica_after_writes st aid w = Some awa" by auto
      then have "w \<in> dom (sys_replications st)" by (rule system_replica_after_writes_okD(1)[OF raw])
      then show False using sys_mark_primary_applied by auto
    qed
    have wA: "w \<in> ?A" using sys_mark_primary_applied by simp
    show ?thesis
      unfolding system_msu_ok_def frame rops
      using P1 P2 R0 R1 R2 Q no_aw wA by auto
  next
    case (sys_replica_respond_success w rop aid awa rop')
    have "rop_msu rop' = rop_msu rop"
      using sys_replica_respond_success by (meson copy_steps_keep_group(5))
    then have "system_msu_ok st' = system_msu_ok st"
      using sys_replica_respond_success
      by (intro system_msu_ok_cong) (auto simp: system_rop_msus_def fun_eq_iff)
    then show ?thesis using inv by simp
  next
    case (sys_replication_record_failure w rop aid rop')
    have "rop_msu rop' = rop_msu rop"
      using sys_replication_record_failure by (meson copy_steps_keep_group(5))
    then have "system_msu_ok st' = system_msu_ok st"
      using sys_replication_record_failure
      by (intro system_msu_ok_cong) (auto simp: system_rop_msus_def fun_eq_iff)
    then show ?thesis using inv by simp
  next
    case (sys_replication_no_longer_primary w rop aid rop')
    have "rop_msu rop' = rop_msu rop"
      using sys_replication_no_longer_primary by (meson copy_steps_keep_group(5))
    then have "system_msu_ok st' = system_msu_ok st"
      using sys_replication_no_longer_primary
      by (intro system_msu_ok_cong) (auto simp: system_rop_msus_def fun_eq_iff)
    then show ?thesis using inv by simp
  next
    case (sys_replication_complete_mark_stale w rop aid rop')
    have "rop_msu rop' = rop_msu rop"
      using sys_replication_complete_mark_stale by (meson copy_steps_keep_group(5))
    then have "system_msu_ok st' = system_msu_ok st"
      using sys_replication_complete_mark_stale
      by (intro system_msu_ok_cong) (auto simp: system_rop_msus_def fun_eq_iff)
    then show ?thesis using inv by simp
  next
    case (sys_replication_complete_fail_shard w rop aid rop')
    have "rop_msu rop' = rop_msu rop"
      using sys_replication_complete_fail_shard by (meson copy_steps_keep_group(5))
    then have "system_msu_ok st' = system_msu_ok st"
      using sys_replication_complete_fail_shard
      by (intro system_msu_ok_cong) (auto simp: system_rop_msus_def fun_eq_iff)
    then show ?thesis using inv by simp
  next
    case (sys_replica_write w rop aid needs_refresh)
    let ?e = "sys_replicas st aid"
    have rops: "system_rop_msus st' = system_rop_msus st"
      using sys_replica_write by (simp add: system_rop_msus_def fun_eq_iff)
    have frame: "sys_accepted_writes st' = ?A" "sys_restored_versions st' = ?R"
      "sys_primary st' = sys_primary st"
      using sys_replica_write by simp_all
    have msu_aid: "res_msu (sys_replicas st' aid) =
                     advance_max_seq_no_of_updates (rop_msu rop) (res_msu ?e)"
      using sys_replica_write by (simp add: replica_apply_step_msu)
    have msu_other: "sys_replicas st' a = sys_replicas st a" if "a \<noteq> aid" for a
      using sys_replica_write that by simp
    have aw: "sys_replica_after_writes st' a w0 \<noteq> None \<longleftrightarrow>
                sys_replica_after_writes st a w0 \<noteq> None \<or> (a = aid \<and> w0 = w)" for a w0
      using sys_replica_write by auto
    have c3: "\<forall>a w0 m. sys_replica_after_writes st' a w0 \<noteq> None \<longrightarrow>
                system_rop_msus st' w0 = Some m \<longrightarrow> 0 \<le> m \<longrightarrow>
                m \<le> res_msu (sys_replicas st' a)"
    proof (intro allI impI)
      fix a w0 m
      assume a1: "sys_replica_after_writes st' a w0 \<noteq> None"
        and a2: "system_rop_msus st' w0 = Some m" and a3: "0 \<le> m"
      have r: "system_rop_msus st w0 = Some m" using a2 rops by simp
      show "m \<le> res_msu (sys_replicas st' a)"
      proof (cases "a = aid")
        case False
        then show ?thesis
          using a1 r a3 Q[of a w0 m] msu_other[OF False] aw[of a w0] by auto
      next
        case True
        have ge: "res_msu ?e \<le> res_msu (sys_replicas st' aid)"
          using msu_aid advance_msu_monotone by simp
        show ?thesis
        proof (cases "w0 = w")
          case True
          then have "m = rop_msu rop"
            using r system_rop_msus_Some[of st w rop] sys_replica_write by simp
          then show ?thesis
            using a3 msu_aid \<open>a = aid\<close>
            by (simp add: advance_max_seq_no_of_updates_def is_assigned_seq_no_def)
        next
          case False
          then have "sys_replica_after_writes st aid w0 \<noteq> None"
            using a1 aw[of a w0] \<open>a = aid\<close> by auto
          then have "m \<le> res_msu ?e" using Q r a3 by blast
          then show ?thesis using ge \<open>a = aid\<close> by simp
        qed
      qed
    qed
    show ?thesis
      unfolding system_msu_ok_def frame rops
      using P1 P2 R0 R1 R2 c3[unfolded rops] by simp
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have st'0: "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    obtain outcome' rps' where acq:
      "acquire_replica_permit_with_effects op_term gcp msu_marker
         (system_replica_permit_view aid st) = (outcome', rps')"
      by (cases "acquire_replica_permit_with_effects op_term gcp msu_marker
                   (system_replica_permit_view aid st)") auto
    have st'1: "st' = st\<lparr>sys_permits := rps_permits rps',
                         sys_replicas := (sys_replicas st)(aid := (sys_replicas st aid)\<lparr>
                           res_msu := rps_msu rps',
                           res_global_checkpoint := rps_global_checkpoint rps'\<rparr>)\<rparr>"
      using st'0 acq by (simp add: system_apply_replica_permit_def)
    have ge: "res_msu (sys_replicas st aid) \<le> rps_msu rps'"
      using replica_permit_msu_mono[of "system_replica_permit_view aid st" op_term gcp msu_marker]
            acq
      by (simp add: system_replica_permit_view_def)
    have c3: "\<forall>a w0 m. sys_replica_after_writes st' a w0 \<noteq> None \<longrightarrow>
                system_rop_msus st' w0 = Some m \<longrightarrow> 0 \<le> m \<longrightarrow>
                m \<le> res_msu (sys_replicas st' a)"
    proof (intro allI impI)
      fix a w0 m
      assume "sys_replica_after_writes st' a w0 \<noteq> None"
        and "system_rop_msus st' w0 = Some m" and "0 \<le> m"
      then have "m \<le> res_msu (sys_replicas st a)"
        using Q by (simp add: st'1 system_rop_msus_def)
      then show "m \<le> res_msu (sys_replicas st' a)" using ge by (auto simp: st'1)
    qed
    show ?thesis
      using P1 P2 R0 R1 R2 c3
      by (simp add: system_msu_ok_def st'1 system_rop_msus_def)
  next
    case (sys_recovery_initiate_tracking aid rr tracker')
    then show ?thesis
      using P1 P2 R0 R1 R2 Q
      by (auto simp: system_msu_ok_def system_rop_msus_def replica_engine_of_primary_def)
  next
    case (sys_relocation_complete_handoff rel source)
    then show ?thesis
      using P1 P2 R0 R1 R2 Q
      by (auto simp: system_msu_ok_def system_rop_msus_def replica_engine_of_primary_def
                     system_complete_relocation_handoff_def)
  next
    case (sys_replica_translog_sync aid loc)
    then show ?thesis
      using P1 P2 R0 R1 R2 Q
      by (auto simp: system_msu_ok_def system_rop_msus_def replica_sync_translog_def)
  next
    case (sys_replica_after_write_sync aid w awa loc)
    have "system_msu_ok st' = system_msu_ok st"
      using sys_replica_after_write_sync
      by (intro system_msu_ok_cong) (auto simp: system_rop_msus_def replica_sync_translog_def)
    then show ?thesis using inv by simp
  next
    case (sys_replica_after_write_sync_fail aid w awa)
    have "system_msu_ok st' = system_msu_ok st"
      using sys_replica_after_write_sync_fail
      by (intro system_msu_ok_cong) (auto simp: system_rop_msus_def)
    then show ?thesis using inv by simp
  next
    case (sys_replica_after_write_refresh aid w awa)
    have "system_msu_ok st' = system_msu_ok st"
      using sys_replica_after_write_refresh
      by (intro system_msu_ok_cong) (auto simp: system_rop_msus_def)
    then show ?thesis using inv by simp
  next
    case (sys_replica_after_write_refresh_fail aid w awa)
    have "system_msu_ok st' = system_msu_ok st"
      using sys_replica_after_write_refresh_fail
      by (intro system_msu_ok_cong) (auto simp: system_rop_msus_def)
    then show ?thesis using inv by simp
  qed (use inv in \<open>simp_all add: system_msu_ok_def system_rop_msus_def system_set_cs_observer_def
                                  system_hand_over_primary_def system_recover_from_store_def
                                  system_restart_from_store_def\<close>)
qed

lemma system_reachable_msu_ok:
  "system_reachable st \<Longrightarrow> system_msu_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_msu_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_msu_ok system_reachable_seq_no_bounds
          system_reachable_write_receipts_ok system_reachable_occ_history_ok
          system_reachable_replica_after_writes_ok
    by blast
qed

subsection \<open>I1 and I2 for replicated writes\<close>

theorem replicated_write_msu_covers_earlier_writes:
  assumes reach: "system_reachable st"
    and rop: "sys_replications st w = Some rop"
    and w': "w' \<in> sys_accepted_writes st" "wr_id w' = wr_id w" "wr_seq_no w' < wr_seq_no w"
  shows "wr_seq_no w' \<le> rop_msu rop"
  using system_reachable_msu_ok[OF reach] system_rop_msus_Some[OF rop] w'
  by (auto simp: system_msu_ok_def earlier_writes_def)

theorem replicated_write_msu_below_seq_no:
  assumes reach: "system_reachable st"
    and rop: "sys_replications st w = Some rop"
    and below: "rop_msu rop < wr_seq_no w"
  shows "wr_kind w = Primary_index"
    and "\<And>w'. latest_earlier_write (sys_accepted_writes st) w w' \<Longrightarrow>
           wr_kind w' = Primary_delete"
    and "earlier_writes (sys_accepted_writes st) w = {} \<Longrightarrow>
           \<not> version_is_live (sys_restored_versions st (wr_id w))"
proof -
  have "advances_msu (sys_restored_versions st) (sys_accepted_writes st) w \<longrightarrow>
          wr_seq_no w \<le> rop_msu rop"
    using system_reachable_msu_ok[OF reach] system_rop_msus_Some[OF rop]
    unfolding system_msu_ok_def by blast
  then have na: "\<not> advances_msu (sys_restored_versions st) (sys_accepted_writes st) w"
    using below by auto
  then show "wr_kind w = Primary_index"
    by (cases "wr_kind w") (auto simp: advances_msu_def)
  show "wr_kind w' = Primary_delete"
    if "latest_earlier_write (sys_accepted_writes st) w w'" for w'
  proof -
    have "earlier_writes (sys_accepted_writes st) w \<noteq> {}"
      using that by (auto simp: latest_earlier_write_def)
    then have "wr_kind w' \<noteq> Primary_index"
      using na that by (auto simp: advances_msu_def live_before_def)
    then show ?thesis by (cases "wr_kind w'") auto
  qed
  show "\<not> version_is_live (sys_restored_versions st (wr_id w))"
    if "earlier_writes (sys_accepted_writes st) w = {}"
    using na that by (simp add: advances_msu_def live_before_def)
qed

subsection \<open>What a copy concludes\<close>

definition replica_takes_append_only :: "replica_engine_state \<Rightarrow> replica_operation \<Rightarrow> bool" where
  "replica_takes_append_only e op \<longleftrightarrow>
     ro_kind op = Replica_index
     \<and> plan_indexing_as_non_primary (res_msu e) (res_lcp e) (res_version_map e) (res_lucene e) op
         = RIS_append_only"

lemma replica_takes_append_only_iff:
  "replica_takes_append_only e op \<longleftrightarrow>
     ro_kind op = Replica_index
     \<and> \<not> lcp_has_processed (res_lcp e) (ro_seq_no op)
     \<and> res_msu e \<le> lcp_processed_checkpoint (res_lcp e)"
  by (auto simp: replica_takes_append_only_def plan_indexing_as_non_primary_def
                 has_been_processed_before_def msu_allows_append_only_def
           split: op_vs_lucene_doc_status.splits)

text \<open>
  A copy that appends a write has applied every earlier write on its document
  in the line, and the document was not live before the write: the latest
  earlier write is a delete, or with none the line's starting version is not
  live. So the copy holds no live copy of the document that the append would
  duplicate (\<^verbatim>\<open>Engine.java:2689-2698\<close>).
\<close>

theorem replica_append_only_has_no_gap:
  assumes reach: "system_reachable st"
    and rop: "sys_replications st w = Some rop"
    and app: "replica_takes_append_only (replica_advance_msu (rop_msu rop) (sys_replicas st aid))
                (replica_op_of_receipt w)"
  shows "\<And>w'. w' \<in> earlier_writes (sys_accepted_writes st) w \<Longrightarrow> copy_has_processed st aid w'"
    and "\<not> live_before (sys_restored_versions st) (sys_accepted_writes st) w"
proof -
  let ?e = "sys_replicas st aid"
  let ?m = "rop_msu rop"
  let ?msu' = "advance_max_seq_no_of_updates ?m (res_msu ?e)"
  have bounds: "system_seq_no_bounds_ok st" using reach by (rule system_reachable_seq_no_bounds)
  have wA: "w \<in> sys_accepted_writes st"
    using system_reachable_write_receipts_ok[OF reach] rop
    by (auto simp: system_write_receipts_ok_def)
  have w0: "0 \<le> wr_seq_no w" using bounds wA by (simp add: system_seq_no_bounds_ok_def)
  have unproc: "\<not> lcp_has_processed (res_lcp ?e) (wr_seq_no w)"
    and le: "?msu' \<le> lcp_processed_checkpoint (res_lcp ?e)"
    using app by (simp_all add: replica_takes_append_only_iff replica_op_of_receipt_def)
  have above: "lcp_processed_checkpoint (res_lcp ?e) < wr_seq_no w"
    using unproc by (simp add: lcp_has_processed_def)
  have m_le: "?m \<le> ?msu'" if "0 \<le> ?m"
    using that by (simp add: advance_max_seq_no_of_updates_def is_assigned_seq_no_def)
  show "copy_has_processed st aid w'" if w': "w' \<in> earlier_writes (sys_accepted_writes st) w" for w'
  proof -
    have w'A: "w' \<in> sys_accepted_writes st" "wr_id w' = wr_id w" "wr_seq_no w' < wr_seq_no w"
      using w' by (auto simp: earlier_writes_def)
    have "wr_seq_no w' \<le> ?m" by (rule replicated_write_msu_covers_earlier_writes[OF reach rop w'A])
    moreover have "0 \<le> wr_seq_no w'" using bounds w'A(1) by (simp add: system_seq_no_bounds_ok_def)
    ultimately have "wr_seq_no w' \<le> lcp_processed_checkpoint (res_lcp ?e)"
      using m_le le by fastforce
    then show ?thesis by (simp add: copy_has_processed_def lcp_has_processed_def)
  qed
  have "?m < wr_seq_no w"
  proof (cases "0 \<le> ?m")
    case True
    then show ?thesis using m_le le above by fastforce
  next
    case False
    then show ?thesis using w0 by simp
  qed
  moreover have "advances_msu (sys_restored_versions st) (sys_accepted_writes st) w \<longrightarrow>
                   wr_seq_no w \<le> ?m"
    using system_reachable_msu_ok[OF reach] system_rop_msus_Some[OF rop]
    unfolding system_msu_ok_def by blast
  ultimately have "\<not> advances_msu (sys_restored_versions st) (sys_accepted_writes st) w"
    by auto
  then show "\<not> live_before (sys_restored_versions st) (sys_accepted_writes st) w"
    by (simp add: advances_msu_def)
qed

text \<open>
  A copy that has already applied a later write on the same document does not
  append the earlier one: the later write was sent with a value covering the
  earlier one's seqno, which the copy has not processed
  (\<^verbatim>\<open>Engine.java:2685-2687\<close>).
\<close>

theorem replica_no_append_only_after_later_write:
  assumes reach: "system_reachable st"
    and rop: "sys_replications st w = Some rop"
    and w': "w' \<in> sys_accepted_writes st" "wr_id w' = wr_id w" "wr_seq_no w < wr_seq_no w'"
    and applied: "sys_replica_after_writes st aid w' \<noteq> None"
  shows "\<not> replica_takes_append_only (replica_advance_msu (rop_msu rop) (sys_replicas st aid))
             (replica_op_of_receipt w)"
proof
  assume app: "replica_takes_append_only (replica_advance_msu (rop_msu rop) (sys_replicas st aid))
                 (replica_op_of_receipt w)"
  let ?e = "sys_replicas st aid"
  have bounds: "system_seq_no_bounds_ok st" using reach by (rule system_reachable_seq_no_bounds)
  have wA: "w \<in> sys_accepted_writes st"
    using system_reachable_write_receipts_ok[OF reach] rop
    by (auto simp: system_write_receipts_ok_def)
  have w0: "0 \<le> wr_seq_no w" using bounds wA by (simp add: system_seq_no_bounds_ok_def)
  from applied obtain awa where "sys_replica_after_writes st aid w' = Some awa" by auto
  then have "w' \<in> dom (sys_replications st)"
    by (rule system_replica_after_writes_okD(1)[OF system_reachable_replica_after_writes_ok[OF reach]])
  then obtain rop' where rop': "sys_replications st w' = Some rop'" by auto
  have cov: "wr_seq_no w \<le> rop_msu rop'"
    using replicated_write_msu_covers_earlier_writes[OF reach rop' wA] w'(2,3) by simp
  have "0 \<le> rop_msu rop' \<longrightarrow> rop_msu rop' \<le> res_msu ?e"
    using system_reachable_msu_ok[OF reach] applied system_rop_msus_Some[OF rop']
    unfolding system_msu_ok_def by blast
  then have copy: "rop_msu rop' \<le> res_msu ?e" using w0 cov by simp
  have mono: "res_msu ?e \<le> advance_max_seq_no_of_updates (rop_msu rop) (res_msu ?e)"
    by (rule advance_msu_monotone)
  have le: "advance_max_seq_no_of_updates (rop_msu rop) (res_msu ?e)
              \<le> lcp_processed_checkpoint (res_lcp ?e)"
    and unproc: "\<not> lcp_has_processed (res_lcp ?e) (wr_seq_no w)"
    using app by (simp_all add: replica_takes_append_only_iff replica_op_of_receipt_def)
  show False using cov copy mono le unproc by (simp add: lcp_has_processed_def)
qed

subsection \<open>Restart replay and replication plan alike\<close>

text \<open>
  Since M109 a copy's replication plan and the restart replay (M102) compare
  an operation the same way, with the version map, else with the document's
  doc values in Lucene.
\<close>

lemma compare_op_to_lucene_doc_on_seq_no_replay:
  "compare_op_to_lucene_doc_on_seq_no m lu op = replay_compare m lu op"
  by (cases "lvm_get m (ro_id op)"; cases "lucene_meta lu (ro_id op)")
     (simp_all add: compare_op_to_lucene_doc_on_seq_no_def replay_compare_def
                    resolve_doc_version_def lucene_version_of_def)

lemma replay_outcome_non_primary_plan:
  "replay_outcome e op =
     plan_as_non_primary (res_msu e) (res_lcp e) (res_version_map e) (res_lucene e) op"
  by (simp add: replay_outcome_def plan_as_non_primary_def plan_indexing_as_non_primary_def
                plan_deletion_as_non_primary_def has_been_processed_before_def
                compare_op_to_lucene_doc_on_seq_no_replay
           split: replica_op_kind.split op_vs_lucene_doc_status.split)

end
