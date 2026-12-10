theory Line_Copies
  imports Failover
begin

section \<open>The copies of the acting primary's line\<close>

text \<open>
  M110 (FIDELITY_GAPS A9). A promoted copy must show every acked write. The
  acting primary's line runs from the step that made its engine the primary
  engine: a takeover, a store recovery, a restart from the store, or the
  empty engine after the primary's crash. The line's copies
  (\<open>sys_line_copies\<close>) are the copies that agreed with that engine when the
  line started and the copies that recovered from the line's primary since.
  This theory proves that each of them shows, for each document, the latest
  write of the line it processed, and still covers the writes the line kept
  from before it started. A copy that lags behind or runs ahead of the line's
  start is not in the set: Java resyncs it and rolls it back after a
  promotion (\<^verbatim>\<open>IndexShard.java:751-800\<close>), which the model does not (B9, B10).
\<close>

subsection \<open>Well-formed engines and stores\<close>

text \<open>
  Every engine's processed seqnos and the seqnos of its version-map entries
  and Lucene documents are at most its max seqno, and a version-map delete
  hides the Lucene document. A store's local checkpoint and Lucene seqnos are
  at most its max seqno.
\<close>

definition engine_parts_ok ::
  "live_version_map \<Rightarrow> local_checkpoint_tracker \<Rightarrow> lucene_store \<Rightarrow> bool"
  where
  "engine_parts_ok m l lu \<longleftrightarrow>
     lcp_bounded l
     \<and> (\<forall>d v. lvm_get m d = Some v \<longrightarrow> lvv_seq_no v \<le> lcp_max_seq_no l)
     \<and> (\<forall>d dm. lucene_meta lu d = Some dm \<longrightarrow> ldm_seq_no dm \<le> lcp_max_seq_no l)
     \<and> (\<forall>d v. lvm_get m d = Some v \<longrightarrow> is_delete_version v \<longrightarrow> lucene_docs lu d = None)"

abbreviation res_parts_ok :: "replica_engine_state \<Rightarrow> bool" where
  "res_parts_ok e \<equiv> engine_parts_ok (res_version_map e) (res_lcp e) (res_lucene e)"

abbreviation pes_parts_ok :: "primary_engine_state \<Rightarrow> bool" where
  "pes_parts_ok p \<equiv> engine_parts_ok (pes_version_map p) (pes_lcp p) (pes_lucene p)"

definition store_parts_ok :: "durable_baseline \<Rightarrow> bool" where
  "store_parts_ok db \<longleftrightarrow>
     db_local_checkpoint db \<le> db_max_seq_no db
     \<and> (\<forall>d dm. lucene_meta (db_lucene db) d = Some dm \<longrightarrow> ldm_seq_no dm \<le> db_max_seq_no db)"

definition system_engines_ok :: "system_state \<Rightarrow> bool" where
  "system_engines_ok st \<longleftrightarrow>
     pes_parts_ok (sys_primary st)
     \<and> (\<forall>aid. res_parts_ok (sys_replicas st aid))
     \<and> (\<forall>aid. store_parts_ok (sys_stores st aid))"

lemma lvm_get_initial [simp]: "lvm_get lvm_initial d = None"
  by (simp add: lvm_get_def lvm_get_for_write_def lvm_initial_def version_lookup_empty_def)

lemma lvm_get_put_index_iff:
  "lvm_get (lvm_put_index d' v m) d = (if d = d' then Some v else lvm_get m d)"
  by (cases "d = d'") (simp_all add: lvm_get_put_same lvm_get_other_updates)

lemma lvm_get_put_delete_iff:
  "lvm_get (lvm_put_delete d' v m) d = (if d = d' then Some v else lvm_get m d)"
  by (cases "d = d'") (simp_all add: lvm_get_put_same lvm_get_other_updates)

lemma engine_parts_initial:
  "pes_parts_ok primary_engine_initial"
  "res_parts_ok replica_engine_initial"
  by (simp_all add: engine_parts_ok_def primary_engine_initial_def replica_engine_initial_def
                    lcp_bounded_initial lucene_initial_def)

lemma store_parts_ok_empty: "store_parts_ok empty_store"
  by (simp add: store_parts_ok_def empty_store_def lucene_initial_def)

lemma store_parts_ok_translog [simp]:
  "store_parts_ok (db\<lparr>db_translog := tr\<rparr>) = store_parts_ok db"
  "store_parts_ok (store_after_crash db tr) = store_parts_ok db"
  by (simp_all add: store_parts_ok_def)

lemma store_parts_ok_commit:
  "pes_parts_ok p \<Longrightarrow> store_parts_ok (primary_commit p)"
  by (auto simp: store_parts_ok_def engine_parts_ok_def primary_commit_def capture_baseline_def
                 lucene_flush_def lcp_bounded_def)

lemma engine_parts_ok_lcp_persisted [simp]:
  "engine_parts_ok m (lcp_mark_persisted s l) lu = engine_parts_ok m l lu"
  by (simp add: engine_parts_ok_def)

lemma engine_parts_ok_fill:
  "engine_parts_ok m l lu \<Longrightarrow> engine_parts_ok m (fill_seq_no_gaps_lcp l) lu"
  by (simp add: engine_parts_ok_def fill_seq_no_gaps_lcp_bounded)

lemma engine_parts_of_copies [simp]:
  "pes_parts_ok (engine_of_replica e) = res_parts_ok e"
  "res_parts_ok (replica_engine_of_primary p gcp tr) = pes_parts_ok p"
  "engine_parts_ok m (res_lcp (replica_mark_persisted_from_translog op e)) lu =
     engine_parts_ok m (res_lcp e) lu"
  "engine_parts_ok m (res_lcp (replica_sync_translog loc e)) lu = engine_parts_ok m (res_lcp e) lu"
  by (simp_all add: engine_of_replica_def replica_engine_of_primary_def
                    replica_mark_persisted_from_translog_def replica_sync_translog_def)

lemma res_parts_ok_mark_processed:
  assumes ok: "res_parts_ok e"
  shows "res_parts_ok (mark_replica_seq_processed s e)"
proof -
  have b: "lcp_bounded (res_lcp e)" using ok by (simp add: engine_parts_ok_def)
  note f = mark_replica_seq_processed_lcp_facts[OF b, of s]
  show ?thesis using ok f(2,3) by (fastforce simp: engine_parts_ok_def)
qed

lemma res_parts_ok_apply:
  assumes ok: "res_parts_ok e"
  shows "res_parts_ok (apply_replica_op op e)"
proof -
  let ?s = "ro_seq_no op"
  have b: "lcp_bounded (res_lcp e)" using ok by (simp add: engine_parts_ok_def)
  note f = mark_replica_seq_processed_lcp_facts[OF b, of ?s]
  have lcp: "lcp_bounded (res_lcp (apply_replica_op op e))"
    "lcp_max_seq_no (res_lcp (apply_replica_op op e)) = max (lcp_max_seq_no (res_lcp e)) ?s"
    using f(2,3) by (simp_all add: apply_replica_op_lcp replica_mark_persisted_from_translog_def)
  show ?thesis
    using ok lcp
    by (cases "ro_kind op")
       (fastforce simp: engine_parts_ok_def apply_replica_op_store lvm_get_put_index_iff
                        lvm_get_put_delete_iff lucene_index_doc_def lucene_index_def
                        lucene_delete_def is_delete_version_def
                  split: if_splits)+
qed

lemma res_parts_ok_replica_apply_step:
  "res_parts_ok e \<Longrightarrow> res_parts_ok (snd (replica_apply_step op e))"
  using res_parts_ok_mark_processed[of "replica_add_to_translog op e" "ro_seq_no op"]
        res_parts_ok_apply[of e op]
  by (auto simp: replica_apply_step_def split: replica_apply_outcome.split)

lemma res_parts_ok_replay_replica_op:
  "res_parts_ok e \<Longrightarrow> res_parts_ok (replay_replica_op op e)"
  using res_parts_ok_mark_processed[of "replica_add_to_translog op e" "ro_seq_no op"]
        res_parts_ok_apply[of e op]
  by (auto simp: replay_replica_op_def split: replica_apply_outcome.split)

lemma engine_parts_ok_mark_processed_lcp:
  "engine_parts_ok m l lu \<Longrightarrow> engine_parts_ok m (lcp_mark_processed s l) lu"
  using lcp_mark_processed_bounded[of l s]
  by (fastforce simp: engine_parts_ok_def lcp_mark_processed_max_seq_no)

lemma res_parts_ok_replay_translog_op:
  "res_parts_ok e \<Longrightarrow> res_parts_ok (replay_translog_op tlop e)"
  by (cases tlop)
     (simp_all add: replay_translog_op_def res_parts_ok_replay_replica_op
                    engine_parts_ok_mark_processed_lcp)

lemma res_parts_ok_replay_fold:
  "res_parts_ok e \<Longrightarrow> res_parts_ok (replay_fold tr locs e)"
  by (induction locs arbitrary: e) (auto simp: res_parts_ok_replay_translog_op split: option.splits)

lemma res_parts_ok_store_engine:
  "store_parts_ok db \<Longrightarrow> res_parts_ok (store_engine db locs)"
  by (simp add: store_parts_ok_def engine_parts_ok_def store_engine_def store_lcp_def
                lcp_bounded_def)

lemma pes_parts_ok_restarted:
  assumes "store_parts_ok db"
  shows "pes_parts_ok (restarted_primary db locs)"
    and "pes_parts_ok ((restarted_primary db locs)\<lparr>
           pes_lcp := fill_seq_no_gaps_lcp (pes_lcp (restarted_primary db locs))\<rparr>)"
proof -
  have "res_parts_ok (restart_engine db locs)"
    using res_parts_ok_replay_fold[OF res_parts_ok_store_engine[OF assms]]
    by (simp add: restart_engine_replay_fold)
  then show "pes_parts_ok (restarted_primary db locs)"
    by (simp add: restarted_primary_fields)
  then show "pes_parts_ok ((restarted_primary db locs)\<lparr>
               pes_lcp := fill_seq_no_gaps_lcp (pes_lcp (restarted_primary db locs))\<rparr>)"
    using engine_parts_ok_fill by simp
qed

lemma apply_primary_accept_lvm_self:
  assumes fresh: "primary_append_only_fresh req pes"
    and get: "lvm_get (pes_version_map (snd (apply_primary_accept req pt pes))) (pwr_id req) = Some v"
  shows "lvv_seq_no v = lcp_max_seq_no (pes_lcp pes) + 1 \<and>
           (is_delete_version v \<longrightarrow> pwr_kind req = Primary_delete)"
proof -
  obtain mode aid' where m: "primary_auto_id_step req (pes_auto_id pes) = (mode, aid')"
    by (cases "primary_auto_id_step req (pes_auto_id pes)") auto
  show ?thesis
  proof (cases "pwr_kind req")
    case Primary_index
    show ?thesis
    proof (cases "mode = Some Lucene_add_document")
      case True
      then have none: "lvm_get (pes_version_map pes) (pwr_id req) = None"
        using fresh m by (simp add: primary_append_only_fresh_def)
      show ?thesis
        using get m Primary_index True lvm_get_maybe_put_index_fresh[OF none]
        by (auto simp: apply_primary_accept_def lcp_generate_seq_no_def Let_def
                       is_delete_version_def
                 split: prod.splits if_splits)
    next
      case False
      then show ?thesis
        using get m Primary_index
        by (auto simp: apply_primary_accept_def lcp_generate_seq_no_def Let_def lvm_get_put_same
                       is_delete_version_def
                 split: prod.splits)
    qed
  next
    case Primary_delete
    then show ?thesis
      using get m
      by (auto simp: apply_primary_accept_def lcp_generate_seq_no_def Let_def lvm_get_put_same
               split: prod.splits)
  qed
qed

lemma pes_parts_ok_accept:
  assumes ok: "pes_parts_ok pes" and fresh: "primary_append_only_fresh req pes"
  shows "pes_parts_ok (snd (apply_primary_accept req pt pes))"
proof -
  let ?p' = "snd (apply_primary_accept req pt pes)"
  let ?n = "lcp_max_seq_no (pes_lcp pes) + 1"
  have b: "lcp_bounded (pes_lcp pes)" using ok by (simp add: engine_parts_ok_def)
  have lcp: "lcp_bounded (pes_lcp ?p')"
    using lcp_mark_processed_bounded[OF lcp_raise_max(2)[OF b, of ?n]]
    by (simp add: apply_primary_accept_lcp)
  have mx: "lcp_max_seq_no (pes_lcp ?p') = ?n" by (rule apply_primary_accept_max_seq_no)
  have vm: "lvv_seq_no v \<le> ?n" if get: "lvm_get (pes_version_map ?p') d = Some v" for d v
  proof (cases "d = pwr_id req")
    case True
    with get have "lvm_get (pes_version_map ?p') (pwr_id req) = Some v" by simp
    then show ?thesis using apply_primary_accept_lvm_self[OF fresh] by fastforce
  next
    case False
    then have "lvm_get (pes_version_map pes) d = Some v"
      using get apply_primary_accept_other_doc(1)[OF False] by simp
    then show ?thesis using ok by (fastforce simp: engine_parts_ok_def)
  qed
  have meta: "ldm_seq_no dm \<le> ?n" if "lucene_meta (pes_lucene ?p') d = Some dm" for d dm
    using ok that
    by (cases "pwr_kind req")
       (fastforce simp: apply_primary_accept_lucene engine_parts_ok_def lucene_index_doc_def
                        lucene_index_def lucene_delete_def
                  split: if_splits)+
  have del: "lucene_docs (pes_lucene ?p') d = None"
    if get: "lvm_get (pes_version_map ?p') d = Some v" and dv: "is_delete_version v" for d v
  proof (cases "d = pwr_id req")
    case True
    with get have "lvm_get (pes_version_map ?p') (pwr_id req) = Some v" by simp
    then have "pwr_kind req = Primary_delete" using apply_primary_accept_lvm_self[OF fresh] dv by blast
    then show ?thesis using True by (simp add: apply_primary_accept_lucene lucene_delete_def)
  next
    case False
    then have "lvm_get (pes_version_map pes) d = Some v"
      using get apply_primary_accept_other_doc(1)[OF False] by simp
    then have "lucene_docs (pes_lucene pes) d = None" using ok dv by (auto simp: engine_parts_ok_def)
    then show ?thesis using apply_primary_accept_other_doc(2)[OF False] by simp
  qed
  show ?thesis using lcp mx vm meta del by (simp add: engine_parts_ok_def)
qed

lemma system_engines_ok_initial:
  "system_engines_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_engines_ok_def system_initial_def engine_parts_initial store_parts_ok_empty)

lemma system_step_preserves_engines_ok:
  assumes inv: "system_engines_ok st" and step: "system_step st st'"
  shows "system_engines_ok st'"
proof -
  have eng: "pes_parts_ok (sys_primary st)"
    and rep: "\<And>aid. res_parts_ok (sys_replicas st aid)"
    and sto: "\<And>aid. store_parts_ok (sys_stores st aid)"
    using inv by (simp_all add: system_engines_ok_def)
  have commit: "store_parts_ok (primary_commit (sys_primary st))"
    by (rule store_parts_ok_commit[OF eng])
  show ?thesis
    using step
  proof (cases rule: system_step.cases)
    case (sys_recovery_initiate_tracking aid rr tracker')
    then show ?thesis using eng rep sto commit by (simp add: system_engines_ok_def)
  next
    case (sys_start_promotion aid)
    have "store_parts_ok (closed_primary_stores st q)" for q
      using sto by (auto simp: closed_primary_stores_def split: option.split)
    then show ?thesis
      using sys_start_promotion rep
      by (simp add: system_engines_ok_def system_hand_over_primary_def)
  next
    case (sys_relocation_complete_handoff rel source)
    then show ?thesis
      using eng rep sto by (simp add: system_engines_ok_def system_complete_relocation_handoff_def)
  next
    case (sys_recover_from_store aid)
    then show ?thesis
      using rep sto engine_parts_initial store_parts_ok_empty
      by (simp add: system_engines_ok_def system_recover_from_store_def)
  next
    case (sys_restart_from_store aid locs)
    note r = pes_parts_ok_restarted[OF sto[of aid], of locs]
    have "store_parts_ok (primary_commit (restarted_primary (sys_stores st aid) locs))"
      by (rule store_parts_ok_commit[OF r(1)])
    then show ?thesis
      using sys_restart_from_store rep sto r(2)
      by (simp add: system_engines_ok_def system_restart_from_store_def)
  next
    case (sys_primary_write_locked req pt)
    then have st': "st' = system_apply_primary_write req pt st" by simp
    show ?thesis
    proof (cases "primary_write_ok (sys_primary st) req")
      case True
      have "pes_parts_ok (sys_primary st')"
        using pes_parts_ok_accept[OF eng sys_primary_write_locked(6)] True
        by (simp add: st' system_apply_primary_write_accept)
      then show ?thesis
        using rep sto
        by (simp add: system_engines_ok_def st' system_apply_primary_write_preserves_crash_fields)
    next
      case False
      then show ?thesis
        using eng rep sto
        by (simp add: system_engines_ok_def st' system_apply_primary_write_reject
                      system_apply_primary_write_preserves_crash_fields)
    qed
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    then show ?thesis
      using eng rep sto
      by (simp add: system_engines_ok_def system_apply_replica_permit_def Let_def
               split: prod.splits)
  next
    case (sys_replica_write w rop aid needs_refresh)
    then show ?thesis
      using eng rep sto res_parts_ok_replica_apply_step
      by (simp add: system_engines_ok_def)
  next
    case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
    then show ?thesis
      using eng rep sto engine_parts_ok_fill by (simp add: system_engines_ok_def)
  next
    case (sys_primary_flush p loc)
    have "store_parts_ok (primary_commit ((sys_primary st)\<lparr>
            pes_translog := translog_sync_up_to loc (pes_translog (sys_primary st))\<rparr>))"
      using store_parts_ok_commit[of "(sys_primary st)\<lparr>
            pes_translog := translog_sync_up_to loc (pes_translog (sys_primary st))\<rparr>"] eng
      by simp
    then show ?thesis using sys_primary_flush eng rep sto by (simp add: system_engines_ok_def)
  next
    case (sys_crash_primary p)
    then show ?thesis
      using rep sto engine_parts_initial by (simp add: system_engines_ok_def)
  next
    case (sys_crash_replica r)
    then show ?thesis using eng rep sto by (simp add: system_engines_ok_def)
  qed (use eng rep sto in \<open>simp_all add: system_engines_ok_def system_set_cs_observer_def\<close>)
qed

lemma system_reachable_engines_ok:
  "system_reachable st \<Longrightarrow> system_engines_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_engines_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_engines_ok by blast
qed

lemma pes_parts_ok_current_version:
  assumes "pes_parts_ok p" and "primary_current_version p d = Some v"
  shows "lvv_seq_no v \<le> lcp_max_seq_no (pes_lcp p)"
  using assms
  by (auto simp: primary_current_version_def resolve_doc_version_def lucene_version_of_def
                 engine_parts_ok_def
           split: option.splits)

subsection \<open>The line's base\<close>

text \<open>
  The versions the line restored and the writes it kept have seqnos at most
  the primary's max seqno, so below every write the line accepted, and the
  kept writes are writes of the run.
\<close>

definition system_line_base_ok :: "system_state \<Rightarrow> bool" where
  "system_line_base_ok st \<longleftrightarrow>
     (\<forall>d v. sys_restored_versions st d = Some v \<longrightarrow>
        lvv_seq_no v \<le> lcp_max_seq_no (pes_lcp (sys_primary st))
        \<and> (\<forall>w \<in> sys_accepted_writes st. lvv_seq_no v < wr_seq_no w))
     \<and> (\<forall>k \<in> sys_kept_writes st. \<forall>w \<in> sys_accepted_writes st. wr_seq_no k < wr_seq_no w)
     \<and> sys_kept_writes st \<subseteq> sys_history st"

lemma system_apply_primary_write_line_fields [simp]:
  "sys_restored_versions (system_apply_primary_write req pt st) = sys_restored_versions st"
  "sys_line_copies (system_apply_primary_write req pt st) = sys_line_copies st"
  by (simp_all add: system_apply_primary_write_def Let_def split: prod.splits)

lemma system_line_base_ok_initial:
  "system_line_base_ok (system_initial required initial_gcp term initial_cs)"
  by (simp add: system_line_base_ok_def system_initial_def)

lemma system_step_preserves_line_base_ok:
  assumes inv: "system_line_base_ok st" and eng: "system_engines_ok st"
    and kept: "system_kept_writes_ok st" and step: "system_step st st'"
  shows "system_line_base_ok st'"
proof -
  have rv: "\<And>d v. sys_restored_versions st d = Some v \<Longrightarrow>
              lvv_seq_no v \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
    and rvA: "\<And>d v w. sys_restored_versions st d = Some v \<Longrightarrow> w \<in> sys_accepted_writes st \<Longrightarrow>
                lvv_seq_no v < wr_seq_no w"
    and kA: "\<And>k w. k \<in> sys_kept_writes st \<Longrightarrow> w \<in> sys_accepted_writes st \<Longrightarrow>
               wr_seq_no k < wr_seq_no w"
    and kH: "sys_kept_writes st \<subseteq> sys_history st"
    using inv by (auto simp: system_line_base_ok_def)
  have hmono: "sys_history st \<subseteq> sys_history st'" by (rule system_step_history_mono(1)[OF step])
  have rep: "\<And>aid. res_parts_ok (sys_replicas st aid)"
    and sto: "\<And>aid. store_parts_ok (sys_stores st aid)"
    using eng by (simp_all add: system_engines_ok_def)
  show ?thesis
    using step
  proof (cases rule: system_step.cases)
    case (sys_start_promotion aid)
    have "pes_parts_ok (engine_of_replica (sys_replicas st aid))" using rep by simp
    then show ?thesis
      using sys_start_promotion pes_parts_ok_current_version
      by (auto simp: system_line_base_ok_def system_hand_over_primary_def takeover_kept_writes_def)
  next
    case (sys_recover_from_store aid)
    then show ?thesis by (simp add: system_line_base_ok_def system_recover_from_store_def)
  next
    case (sys_restart_from_store aid locs)
    note r = pes_parts_ok_restarted(1)[OF sto[of aid], of locs]
    then show ?thesis
      using sys_restart_from_store pes_parts_ok_current_version[OF r]
      by (auto simp: system_line_base_ok_def system_restart_from_store_def restart_kept_writes_def
                     restarted_primary_fields)
  next
    case (sys_crash_primary p)
    then show ?thesis by (simp add: system_line_base_ok_def)
  next
    case (sys_primary_write_locked req pt)
    then have st': "st' = system_apply_primary_write req pt st" by simp
    show ?thesis
    proof (cases "primary_write_ok (sys_primary st) req")
      case True
      let ?n = "lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
      have kle: "wr_seq_no k \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
        if "k \<in> sys_kept_writes st" for k
        using kept that by (simp add: system_kept_writes_ok_def)
      have max': "lcp_max_seq_no (pes_lcp (sys_primary st')) = ?n"
        using True by (simp add: st' system_apply_primary_write_accept apply_primary_accept_max_seq_no)
      have A': "sys_accepted_writes st' =
                  insert (write_receipt_of req pt ?n (primary_assigned_version req (sys_primary st)))
                    (sys_accepted_writes st)"
        using True by (simp add: st' system_apply_primary_write_accept)
      have R': "sys_restored_versions st' = sys_restored_versions st"
        and K': "sys_kept_writes st' = sys_kept_writes st"
        by (simp_all add: st' system_apply_primary_write_preserves_crash_fields)
      show ?thesis
        unfolding system_line_base_ok_def max' A' R' K'
        using rv rvA kA kle kH hmono
        by (fastforce simp: write_receipt_of_def)
    next
      case False
      then show ?thesis
        using inv hmono
        by (auto simp: system_line_base_ok_def st' system_apply_primary_write_reject
                       system_apply_primary_write_preserves_crash_fields)
    qed
  next
    case (sys_promotion_activate pps aid terms' permits' tracker1 tracker')
    then show ?thesis using inv by (simp add: system_line_base_ok_def)
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    then show ?thesis
      using inv by (simp add: system_line_base_ok_def system_apply_replica_permit_def Let_def
                         split: prod.splits)
  qed (use inv in \<open>simp_all add: system_line_base_ok_def system_set_cs_observer_def
                                system_complete_relocation_handoff_def\<close>)
qed

lemma system_reachable_line_base_ok:
  "system_reachable st \<Longrightarrow> system_line_base_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_line_base_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case
    using system_step_preserves_line_base_ok system_reachable_engines_ok
          system_reachable_kept_writes_ok
    by blast
qed

end
