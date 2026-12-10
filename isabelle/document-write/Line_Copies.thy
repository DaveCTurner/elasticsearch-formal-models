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

subsection \<open>What a copy of the line shows\<close>

definition copy_version :: "replica_engine_state \<Rightarrow> document_id \<Rightarrow> live_version_value option" where
  "copy_version e = resolve_doc_version (res_version_map e) (res_lucene e)"

definition engine_shows :: "replica_engine_state \<Rightarrow> write_receipt \<Rightarrow> bool" where
  "engine_shows e w \<longleftrightarrow>
     primary_realtime_get (engine_of_replica e) (wr_id w) = write_get_result w
     \<and> lucene_docs (res_lucene e) (wr_id w) = write_search_result w"

definition latest_processed :: "system_state \<Rightarrow> allocation_id \<Rightarrow> write_receipt \<Rightarrow> bool" where
  "latest_processed st aid w \<longleftrightarrow>
     w \<in> sys_accepted_writes st \<and> copy_has_processed st aid w
     \<and> (\<forall>w' \<in> sys_accepted_writes st. wr_id w' = wr_id w \<longrightarrow> copy_has_processed st aid w' \<longrightarrow>
          wr_seq_no w' \<le> wr_seq_no w)"

text \<open>
  A copy of the line processed no seqno above the primary's max. For each
  document on which it processed a write of the line it resolves the latest
  such write's version, and its realtime get and Lucene show that write. For
  each other document it resolves the version the line started from and
  covers the writes the line kept. Its max seqno of updates covers the
  earlier writes of each write it processed.
\<close>

definition line_copy_ok :: "system_state \<Rightarrow> allocation_id \<Rightarrow> bool" where
  "line_copy_ok st aid \<longleftrightarrow>
     (\<forall>s. lcp_has_processed (res_lcp (sys_replicas st aid)) s \<longrightarrow>
        s \<le> lcp_max_seq_no (pes_lcp (sys_primary st)))
     \<and> (\<forall>w. latest_processed st aid w \<longrightarrow>
          wr_seq_no w \<le> lcp_max_seq_no (res_lcp (sys_replicas st aid))
          \<and> copy_version (sys_replicas st aid) (wr_id w) = Some (receipt_version w)
          \<and> engine_shows (sys_replicas st aid) w)
     \<and> (\<forall>d. (\<forall>w \<in> sys_accepted_writes st. wr_id w = d \<longrightarrow> \<not> copy_has_processed st aid w) \<longrightarrow>
          copy_version (sys_replicas st aid) d = sys_restored_versions st d
          \<and> (\<forall>k \<in> sys_kept_writes st. wr_id k = d \<longrightarrow>
               engine_covers_write (sys_history st) (sys_replicas st aid) k))
     \<and> (\<forall>w \<in> sys_accepted_writes st. copy_has_processed st aid w \<longrightarrow>
          (\<forall>w' \<in> earlier_writes (sys_accepted_writes st) w.
             wr_seq_no w' \<le> res_msu (sys_replicas st aid)))"

definition system_line_copies_ok :: "system_state \<Rightarrow> bool" where
  "system_line_copies_ok st \<longleftrightarrow> (\<forall>aid \<in> sys_line_copies st. line_copy_ok st aid)"

lemma receipt_version_seq_no [simp]: "lvv_seq_no (receipt_version w) = wr_seq_no w"
  by (cases "wr_kind w") (simp_all add: receipt_version_def)

lemma engine_shows_cong:
  assumes "lvm_get (res_version_map e') (wr_id w) = lvm_get (res_version_map e) (wr_id w)"
    and "lucene_docs (res_lucene e') (wr_id w) = lucene_docs (res_lucene e) (wr_id w)"
  shows "engine_shows e' w = engine_shows e w"
proof -
  have "primary_realtime_get (engine_of_replica e') (wr_id w) =
          primary_realtime_get (engine_of_replica e) (wr_id w)"
    by (rule primary_realtime_get_cong) (simp_all add: engine_of_replica_def assms)
  then show ?thesis using assms(2) by (simp add: engine_shows_def)
qed

lemma copy_version_cong:
  assumes "lvm_get (res_version_map e') d = lvm_get (res_version_map e) d"
    and "lucene_meta (res_lucene e') d = lucene_meta (res_lucene e) d"
  shows "copy_version e' d = copy_version e d"
  using assms
  by (simp add: copy_version_def resolve_doc_version_def lucene_version_of_def split: option.split)

lemma engine_covers_write_mono:
  assumes cov: "engine_covers_write ws e k" and ws: "ws \<subseteq> ws'"
    and vm: "lvm_get (res_version_map e') (wr_id k) = lvm_get (res_version_map e) (wr_id k)"
    and docs: "lucene_docs (res_lucene e') (wr_id k) = lucene_docs (res_lucene e) (wr_id k)"
    and mx: "lcp_max_seq_no (res_lcp e) \<le> lcp_max_seq_no (res_lcp e')"
  shows "engine_covers_write ws' e' k"
proof -
  have "primary_realtime_get (engine_of_replica e') (wr_id k) =
          primary_realtime_get (engine_of_replica e) (wr_id k)"
    by (rule primary_realtime_get_cong) (simp_all add: engine_of_replica_def vm docs)
  then show ?thesis using cov ws docs mx by (fastforce simp: engine_covers_write_def)
qed

lemma engine_shows_covers:
  assumes "wl \<in> ws" "wr_id wl = wr_id w" "wl = w \<or> wr_seq_no w < wr_seq_no wl"
    and "wr_seq_no wl \<le> lcp_max_seq_no (res_lcp e)" and "engine_shows e wl"
  shows "engine_covers_write ws e w"
  unfolding engine_covers_write_def
  using assms by (intro bexI[of _ wl]) (auto simp: engine_shows_def)

lemma realtime_get_lucene_docs:
  assumes ok: "pes_parts_ok p" and get: "primary_realtime_get p d = write_get_result w"
  shows "lucene_docs (pes_lucene p) d = write_search_result w"
proof (cases "lvm_get (pes_version_map p) d")
  case None
  then show ?thesis
    using get
    by (cases "wr_kind w"; cases "lucene_docs (pes_lucene p) d")
       (simp_all add: primary_realtime_get_def internal_searcher_get_def write_get_result_def
                      write_search_result_def)
next
  case (Some v)
  show ?thesis
  proof (cases "is_delete_version v")
    case True
    then have "lucene_docs (pes_lucene p) d = None"
      using ok Some by (auto simp: engine_parts_ok_def)
    moreover have "wr_kind w = Primary_delete"
      using get Some True
      by (cases "wr_kind w") (simp_all add: primary_realtime_get_def write_get_result_def)
    ultimately show ?thesis by (simp add: write_search_result_def)
  next
    case False
    then show ?thesis
      using get Some
      by (cases "wr_kind w"; cases "lucene_docs (pes_lucene p) d")
         (simp_all add: primary_realtime_get_def internal_searcher_get_def write_get_result_def
                        write_search_result_def)
  qed
qed

lemma latest_processed_exists:
  assumes fin: "finite (sys_accepted_writes st)" and w: "w \<in> sys_accepted_writes st"
    and p: "copy_has_processed st aid w"
  shows "\<exists>wl. latest_processed st aid wl \<and> wr_id wl = wr_id w \<and> wr_seq_no w \<le> wr_seq_no wl"
proof -
  let ?S = "{w' \<in> sys_accepted_writes st. wr_id w' = wr_id w \<and> copy_has_processed st aid w'}"
  have fs: "finite (wr_seq_no ` ?S)" by (rule finite_imageI) (use fin in auto)
  have ne: "wr_seq_no ` ?S \<noteq> {}" using w p by auto
  obtain wl where wl: "wl \<in> ?S" "wr_seq_no wl = Max (wr_seq_no ` ?S)"
    using Max_in[OF fs ne] by auto
  have ge: "wr_seq_no w' \<le> wr_seq_no wl" if "w' \<in> ?S" for w'
    using wl(2) Max_ge[OF fs] that by auto
  have "latest_processed st aid wl" using wl ge by (auto simp: latest_processed_def)
  moreover have "wr_seq_no w \<le> wr_seq_no wl" using ge w p by auto
  ultimately show ?thesis using wl(1) by auto
qed

lemma primary_current_version_initial:
  "primary_current_version primary_engine_initial = Map.empty"
  by (simp add: fun_eq_iff primary_current_version_def resolve_doc_version_def
                lucene_version_of_def primary_engine_initial_def lucene_initial_def)

lemma primary_current_version_lcp [simp]:
  "primary_current_version (p\<lparr>pes_lcp := l\<rparr>) = primary_current_version p"
  by (simp add: primary_current_version_def)

text \<open>At a line start a copy that agrees with the new engine is a copy of the line.\<close>

lemma line_copy_ok_at_line_start:
  assumes start: "line_start_ok p ks (sys_history st) (sys_replicas st aid)"
    and A': "sys_accepted_writes st' = {}" and K': "sys_kept_writes st' = ks"
    and R': "sys_restored_versions st' = primary_current_version p"
    and H': "sys_history st' = sys_history st" and rep': "sys_replicas st' = sys_replicas st"
    and P': "lcp_max_seq_no (pes_lcp (sys_primary st')) = lcp_max_seq_no (pes_lcp p)"
  shows "line_copy_ok st' aid"
  using start
  by (simp add: line_copy_ok_def line_start_ok_def latest_processed_def A' K' R' H' rep' P'
                copy_version_def)

text \<open>A copy given the primary's engine is a copy of the line.\<close>

lemma line_copy_ok_of_primary:
  assumes eng: "system_engines_ok st" and base: "system_line_base_ok st"
    and wr: "system_write_receipts_ok st" and occ: "system_occ_history_ok st"
    and msu: "system_msu_ok st" and pp: "system_primary_processed_ok st"
    and kept: "system_kept_writes_ok st" and bounds: "system_seq_no_bounds_ok st"
    and rep': "sys_replicas st' aid = replica_engine_of_primary (sys_primary st) gcp tr"
    and A': "sys_accepted_writes st' = sys_accepted_writes st"
    and K': "sys_kept_writes st' = sys_kept_writes st"
    and R': "sys_restored_versions st' = sys_restored_versions st"
    and H': "sys_history st' = sys_history st"
    and P': "sys_primary st' = sys_primary st"
  shows "line_copy_ok st' aid"
proof -
  let ?p = "sys_primary st"
  let ?A = "sys_accepted_writes st"
  let ?e = "replica_engine_of_primary ?p gcp tr"
  have pok: "pes_parts_ok ?p" using eng by (simp add: system_engines_ok_def)
  have proc: "copy_has_processed st' aid w \<longleftrightarrow> lcp_has_processed (pes_lcp ?p) (wr_seq_no w)" for w
    by (simp add: copy_has_processed_def rep' replica_engine_of_primary_def)
  have allp: "copy_has_processed st' aid w" if "w \<in> ?A" for w
    using pp that proc by (simp add: system_primary_processed_ok_def)
  have get: "primary_realtime_get (engine_of_replica ?e) d = system_realtime_get st d" for d
    unfolding system_realtime_get_def
    by (rule primary_realtime_get_cong)
       (simp_all add: engine_of_replica_def replica_engine_of_primary_def)
  have docs: "lucene_docs (res_lucene ?e) d = lucene_docs (pes_lucene ?p) d" for d
    by (simp add: replica_engine_of_primary_def)
  have cv: "copy_version ?e d = system_current_version st d" for d
    by (simp add: copy_version_def system_current_version_def primary_current_version_def
                  replica_engine_of_primary_def)
  have mx: "lcp_max_seq_no (res_lcp ?e) = lcp_max_seq_no (pes_lcp ?p)"
    by (simp add: replica_engine_of_primary_def)
  have shows_of: "engine_shows ?e w'" if "system_realtime_get st (wr_id w') = write_get_result w'"
    for w'
    using that realtime_get_lucene_docs[OF pok, of "wr_id w'" w'] get docs
    by (simp add: engine_shows_def system_realtime_get_def)
  have c1: "\<forall>s. lcp_has_processed (res_lcp (sys_replicas st' aid)) s \<longrightarrow>
              s \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))"
    using pok
    by (auto simp: rep' P' replica_engine_of_primary_def engine_parts_ok_def lcp_bounded_processed)
  have c2: "wr_seq_no w \<le> lcp_max_seq_no (res_lcp (sys_replicas st' aid))
            \<and> copy_version (sys_replicas st' aid) (wr_id w) = Some (receipt_version w)
            \<and> engine_shows (sys_replicas st' aid) w"
    if lp: "latest_processed st' aid w" for w
  proof -
    have wA: "w \<in> ?A" using lp by (simp add: latest_processed_def A')
    have last: "last_accepted_write ?A w"
      using lp allp by (auto simp: latest_processed_def last_accepted_write_def A')
    have le: "wr_seq_no w \<le> lcp_max_seq_no (pes_lcp ?p)"
      using wr wA by (simp add: system_write_receipts_ok_def)
    have cur: "system_current_version st (wr_id w) = Some (receipt_version w)"
      using occ last by (simp add: system_occ_history_ok_def)
    obtain w' where w': "w' \<in> ?A" "wr_id w' = wr_id w" "w' = w \<or> wr_seq_no w < wr_seq_no w'"
        "system_realtime_get st (wr_id w) = write_get_result w'"
      using wr wA by (auto simp: system_write_receipts_ok_def)
    have "w' = w" using w' last by (auto simp: last_accepted_write_def)
    then have "engine_shows ?e w" using shows_of w'(4) by simp
    then show ?thesis using le cur cv mx by (simp add: rep')
  qed
  have c3: "copy_version (sys_replicas st' aid) d = sys_restored_versions st' d
            \<and> (\<forall>k \<in> sys_kept_writes st'. wr_id k = d \<longrightarrow>
                 engine_covers_write (sys_history st') (sys_replicas st' aid) k)"
    if none: "\<forall>w \<in> sys_accepted_writes st'. wr_id w = d \<longrightarrow> \<not> copy_has_processed st' aid w" for d
  proof -
    have noA: "\<forall>w \<in> ?A. wr_id w \<noteq> d" using none allp A' by auto
    have "copy_version ?e d = sys_restored_versions st d"
      using occ noA cv by (simp add: system_occ_history_ok_def)
    moreover have "engine_covers_write (sys_history st) ?e k"
      if k: "k \<in> sys_kept_writes st" "wr_id k = d" for k
    proof -
      obtain w' where w': "w' \<in> sys_kept_writes st \<union> ?A" "wr_id w' = wr_id k"
          "w' = k \<or> wr_seq_no k < wr_seq_no w'"
          "system_realtime_get st (wr_id k) = write_get_result w'"
        using kept k(1) by (auto simp: system_kept_writes_ok_def)
      have w'K: "w' \<in> sys_kept_writes st" using w'(1,2) noA k(2) by auto
      have "w' \<in> sys_history st" using base w'K by (auto simp: system_line_base_ok_def)
      moreover have "wr_seq_no w' \<le> lcp_max_seq_no (res_lcp ?e)"
        using kept w'K mx by (simp add: system_kept_writes_ok_def)
      moreover have "engine_shows ?e w'" using shows_of w'(2,4) by simp
      ultimately show ?thesis using w'(2,3) by (intro engine_shows_covers) auto
    qed
    ultimately show ?thesis by (simp add: rep' K' R' H')
  qed
  have c4: "\<forall>w \<in> sys_accepted_writes st'. copy_has_processed st' aid w \<longrightarrow>
              (\<forall>w' \<in> earlier_writes (sys_accepted_writes st') w.
                 wr_seq_no w' \<le> res_msu (sys_replicas st' aid))"
    using msu by (auto simp: system_msu_ok_def A' rep' replica_engine_of_primary_def)
  show ?thesis using c1 c2 c3 c4 by (simp add: line_copy_ok_def)
qed

subsection \<open>A copy of the line processes a write of the line\<close>

lemma line_mark_persisted_lcp [simp]:
  "lcp_has_processed (res_lcp (replica_mark_persisted_from_translog op e)) s =
     lcp_has_processed (res_lcp e) s"
  "lcp_max_seq_no (res_lcp (replica_mark_persisted_from_translog op e)) =
     lcp_max_seq_no (res_lcp e)"
  "lcp_processed_checkpoint (res_lcp (replica_mark_persisted_from_translog op e)) =
     lcp_processed_checkpoint (res_lcp e)"
  by (simp_all add: replica_mark_persisted_from_translog_def)

lemma replica_apply_step_keeps_store:
  assumes "replay_outcome e op \<noteq> Replica_apply"
  shows "res_version_map (snd (replica_apply_step op e)) = res_version_map e
         \<and> res_lucene (snd (replica_apply_step op e)) = res_lucene e"
  using assms
  by (auto simp: replica_apply_step_def replay_outcome_non_primary_plan
                 mark_replica_seq_processed_def
           split: replica_apply_outcome.split)

lemma replica_apply_step_applies:
  assumes "replay_outcome e op = Replica_apply"
  shows "snd (replica_apply_step op e) = apply_replica_op op e"
  using assms by (simp add: replica_apply_step_def replay_outcome_non_primary_plan)

lemma replica_apply_step_processed_iff:
  assumes b: "lcp_bounded (res_lcp e)"
  shows "lcp_has_processed (res_lcp (snd (replica_apply_step op e))) s \<longleftrightarrow>
           lcp_has_processed (res_lcp e) s \<or> s = ro_seq_no op"
proof (cases "replay_outcome e op")
  case Replica_skip_processed
  then have "lcp_has_processed (res_lcp e) (ro_seq_no op)" by (rule replay_outcome_skip)
  moreover have "snd (replica_apply_step op e) =
                   replica_mark_persisted_from_translog op (replica_add_to_translog op e)"
    using Replica_skip_processed
    by (simp add: replica_apply_step_def replay_outcome_non_primary_plan)
  ultimately show ?thesis by auto
next
  case Replica_stale
  then have "snd (replica_apply_step op e) =
               replica_mark_persisted_from_translog op
                 (mark_replica_seq_processed (ro_seq_no op) (replica_add_to_translog op e))"
    by (simp add: replica_apply_step_def replay_outcome_non_primary_plan)
  then show ?thesis
    using mark_replica_seq_processed_lcp_facts(1)[of "replica_add_to_translog op e" "ro_seq_no op" s] b
    by simp
next
  case Replica_apply
  then have "snd (replica_apply_step op e) = apply_replica_op op e"
    by (rule replica_apply_step_applies)
  then show ?thesis
    using mark_replica_seq_processed_lcp_facts(1)[OF b, of "ro_seq_no op" s]
    by (simp add: apply_replica_op_lcp)
qed

lemma replica_apply_step_other_doc:
  assumes "d \<noteq> ro_id op"
  shows "lvm_get (res_version_map (snd (replica_apply_step op e))) d = lvm_get (res_version_map e) d"
    and "lucene_docs (res_lucene (snd (replica_apply_step op e))) d = lucene_docs (res_lucene e) d"
    and "lucene_meta (res_lucene (snd (replica_apply_step op e))) d = lucene_meta (res_lucene e) d"
  using assms
  by (auto simp: replica_apply_step_def apply_replica_op_store lvm_get_put_index_iff
                 lvm_get_put_delete_iff lucene_index_doc_def lucene_index_def lucene_delete_def
                 mark_replica_seq_processed_def
           split: replica_apply_outcome.split replica_op_kind.split)

lemma apply_receipt_version:
  "copy_version (apply_replica_op (replica_op_of_receipt w) e) (wr_id w) = Some (receipt_version w)"
  by (cases "wr_kind w")
     (simp_all add: copy_version_def resolve_doc_version_def apply_replica_op_store
                    replica_op_of_receipt_def receipt_version_def lvm_get_put_index_iff
                    lvm_get_put_delete_iff)

lemma apply_receipt_shows:
  "engine_shows (apply_replica_op (replica_op_of_receipt w) e) w"
  by (cases "wr_kind w")
     (simp_all add: engine_shows_def primary_realtime_get_def engine_of_replica_def
                    apply_replica_op_store replica_op_of_receipt_def lvm_get_put_index_iff
                    lvm_get_put_delete_iff is_delete_version_def internal_searcher_get_def
                    write_get_result_def write_search_result_def lucene_index_doc_def
                    lucene_index_def lucene_delete_def)

lemma replay_outcome_unprocessed:
  assumes np: "\<not> lcp_has_processed (res_lcp e) (ro_seq_no op)"
  shows "replay_outcome e op \<noteq> Replica_skip_processed"
    and "replay_outcome e op = Replica_stale \<Longrightarrow>
           \<exists>v. copy_version e (ro_id op) = Some v \<and> ro_seq_no op \<le> lvv_seq_no v"
    and "replay_outcome e op = Replica_apply \<Longrightarrow>
           (ro_kind op = Replica_index \<and> res_msu e \<le> lcp_processed_checkpoint (res_lcp e))
           \<or> (\<forall>v. copy_version e (ro_id op) = Some v \<longrightarrow> lvv_seq_no v < ro_seq_no op)"
  using np
  by (auto simp: replay_outcome_def has_been_processed_before_def msu_allows_append_only_def
                 replay_compare_def copy_version_def
           split: if_splits option.splits)

text \<open>
  A copy of the line that processes a write of the line stays a copy of the
  line. Java's replica plan (\<^verbatim>\<open>InternalEngine.planIndexingAsNonPrimary\<close>,
  \<^verbatim>\<open>InternalEngine.java:2172-2205\<close>) skips an op it processed, takes the
  append-only path only when the max seqno of updates is at or below the
  processed checkpoint, and otherwise compares with the document's version.
  The max seqno of updates the copy received covers the write's earlier writes,
  so the append-only path never overwrites a later write, and a stale op is one
  behind a later write the copy already processed.
\<close>

lemma line_copy_ok_replica_write:
  assumes reach: "system_reachable st"
    and ok: "line_copy_ok st r"
    and rop: "sys_replications st w = Some rop"
    and rep': "sys_replicas st' r =
                 snd (replica_apply_step (replica_op_of_receipt w)
                        (replica_advance_msu (rop_msu rop) (sys_replicas st r)))"
    and A': "sys_accepted_writes st' = sys_accepted_writes st"
    and K': "sys_kept_writes st' = sys_kept_writes st"
    and R': "sys_restored_versions st' = sys_restored_versions st"
    and H': "sys_history st' = sys_history st"
    and P': "lcp_max_seq_no (pes_lcp (sys_primary st')) = lcp_max_seq_no (pes_lcp (sys_primary st))"
  shows "line_copy_ok st' r"
proof -
  let ?A = "sys_accepted_writes st"
  let ?e = "sys_replicas st r"
  let ?e1 = "replica_advance_msu (rop_msu rop) ?e"
  let ?op = "replica_op_of_receipt w"
  let ?e' = "snd (replica_apply_step ?op ?e1)"
  let ?o = "replay_outcome ?e1 ?op"
  let ?d0 = "wr_id w"
  let ?s0 = "wr_seq_no w"
  have bounds: "system_seq_no_bounds_ok st" by (rule system_reachable_seq_no_bounds[OF reach])
  have wr: "system_write_receipts_ok st" by (rule system_reachable_write_receipts_ok[OF reach])
  have occ: "system_occ_history_ok st" by (rule system_reachable_occ_history_ok[OF reach])
  have eng: "system_engines_ok st" by (rule system_reachable_engines_ok[OF reach])
  have base: "system_line_base_ok st" by (rule system_reachable_line_base_ok[OF reach])
  have fin: "finite ?A" by (rule accepted_writes_finite[OF bounds wr occ])
  have wA: "w \<in> ?A" using wr rop by (auto simp: system_write_receipts_ok_def)
  have s0le: "?s0 \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
    using wr wA by (simp add: system_write_receipts_ok_def)
  have uniq: "w1 = w2" if "w1 \<in> ?A" "w2 \<in> ?A" "wr_seq_no w1 = wr_seq_no w2" for w1 w2
    using occ that by (auto simp: system_occ_history_ok_def)
  have rok: "res_parts_ok ?e" using eng by (simp add: system_engines_ok_def)
  have b1: "lcp_bounded (res_lcp ?e1)" using rok by (simp add: engine_parts_ok_def)
  have rok': "res_parts_ok ?e'" using res_parts_ok_replica_apply_step[of ?e1 ?op] rok by simp
  have proc': "lcp_has_processed (res_lcp ?e') s \<longleftrightarrow> lcp_has_processed (res_lcp ?e) s \<or> s = ?s0"
    for s
    using replica_apply_step_processed_iff[OF b1, of ?op s] by (simp add: replica_op_of_receipt_def)
  have cp': "copy_has_processed st' r w'' \<longleftrightarrow> copy_has_processed st r w'' \<or> w'' = w"
    if "w'' \<in> ?A" for w''
    using proc'[of "wr_seq_no w''"] uniq[OF that wA] by (auto simp: copy_has_processed_def rep')
  have other: "lvm_get (res_version_map ?e') d = lvm_get (res_version_map ?e) d"
    "lucene_docs (res_lucene ?e') d = lucene_docs (res_lucene ?e) d"
    "lucene_meta (res_lucene ?e') d = lucene_meta (res_lucene ?e) d" if "d \<noteq> ?d0" for d
    using replica_apply_step_other_doc[of d ?op ?e1] that
    by (simp_all add: replica_op_of_receipt_def)
  have mx: "lcp_max_seq_no (res_lcp ?e) \<le> lcp_max_seq_no (res_lcp ?e')"
    using replica_apply_step_max[of "lcp_max_seq_no (res_lcp ?e)" ?e1 ?op] by simp
  have "lcp_has_processed (res_lcp ?e') ?s0" using proc' by simp
  then have s0mx: "?s0 \<le> lcp_max_seq_no (res_lcp ?e')"
    using rok' by (auto simp: engine_parts_ok_def intro: lcp_bounded_processed)
  have msu': "res_msu ?e' = advance_max_seq_no_of_updates (rop_msu rop) (res_msu ?e)"
    by (simp add: replica_apply_step_msu)
  have msu_mono: "res_msu ?e \<le> res_msu ?e'" using msu' advance_msu_monotone by simp
  have cv1: "copy_version ?e1 = copy_version ?e" by (simp add: copy_version_def)
  have C1: "s \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
    if "lcp_has_processed (res_lcp ?e) s" for s
    using ok that unfolding line_copy_ok_def by blast
  have C2: "wr_seq_no w' \<le> lcp_max_seq_no (res_lcp ?e)
            \<and> copy_version ?e (wr_id w') = Some (receipt_version w') \<and> engine_shows ?e w'"
    if "latest_processed st r w'" for w'
    using ok that unfolding line_copy_ok_def by blast
  have C3: "copy_version ?e d = sys_restored_versions st d
            \<and> (\<forall>k \<in> sys_kept_writes st. wr_id k = d \<longrightarrow> engine_covers_write (sys_history st) ?e k)"
    if "\<forall>w'' \<in> ?A. wr_id w'' = d \<longrightarrow> \<not> copy_has_processed st r w''" for d
    using ok that unfolding line_copy_ok_def by blast
  have C4: "wr_seq_no w' \<le> res_msu ?e"
    if "w'' \<in> ?A" "copy_has_processed st r w''" "w' \<in> earlier_writes ?A w''" for w'' w'
    using ok that unfolding line_copy_ok_def by blast
  have later_unprocessed: "?s0 < wr_seq_no w''"
    if "w'' \<in> ?A" "copy_has_processed st r w''" "?s0 \<le> wr_seq_no w''"
       "\<not> lcp_has_processed (res_lcp ?e) ?s0" for w''
  proof -
    have "w'' \<noteq> w" using that(2,4) by (auto simp: copy_has_processed_def)
    then have "wr_seq_no w'' \<noteq> ?s0" using uniq[OF that(1) wA] by blast
    then show ?thesis using that(3) by simp
  qed
  have np1: "\<not> lcp_has_processed (res_lcp ?e1) (ro_seq_no ?op)"
    if "\<not> lcp_has_processed (res_lcp ?e) ?s0"
    using that by (simp add: replica_op_of_receipt_def)
  have AP: "wr_seq_no w'' < ?s0"
    if np: "\<not> lcp_has_processed (res_lcp ?e) ?s0" and o: "?o = Replica_apply"
       and w'': "w'' \<in> ?A" "wr_id w'' = ?d0" "copy_has_processed st r w''" for w''
  proof (rule ccontr)
    assume "\<not> wr_seq_no w'' < ?s0"
    then have lt: "?s0 < wr_seq_no w''" using later_unprocessed[OF w''(1,3) _ np] by simp
    from replay_outcome_unprocessed(3)[OF np1[OF np] o]
    show False
    proof
      assume ao: "ro_kind ?op = Replica_index \<and> res_msu ?e1 \<le> lcp_processed_checkpoint (res_lcp ?e1)"
      have "w \<in> earlier_writes ?A w''" using wA w'' lt by (simp add: earlier_writes_def)
      then have "?s0 \<le> res_msu ?e" using C4[OF w''(1,3)] by blast
      moreover have "res_msu ?e \<le> res_msu ?e1" by (simp add: advance_msu_monotone)
      ultimately have "?s0 \<le> lcp_processed_checkpoint (res_lcp ?e)" using ao by simp
      then have "lcp_has_processed (res_lcp ?e) ?s0" by (rule lcp_has_processed_at_or_below_checkpoint)
      with np show False by simp
    next
      assume cmp: "\<forall>v. copy_version ?e1 (ro_id ?op) = Some v \<longrightarrow> lvv_seq_no v < ro_seq_no ?op"
      obtain wl where wl: "latest_processed st r wl" "wr_id wl = wr_id w''"
          "wr_seq_no w'' \<le> wr_seq_no wl"
        using latest_processed_exists[OF fin w''(1,3)] by blast
      have "copy_version ?e ?d0 = Some (receipt_version wl)" using C2[OF wl(1)] wl(2) w''(2) by simp
      then have "wr_seq_no wl < ?s0" using cmp cv1 by (simp add: replica_op_of_receipt_def)
      then show False using lt wl(3) by simp
    qed
  qed
  have ST: "\<exists>wl \<in> ?A. wr_id wl = ?d0 \<and> copy_has_processed st r wl \<and> ?s0 < wr_seq_no wl"
    if np: "\<not> lcp_has_processed (res_lcp ?e) ?s0" and o: "?o = Replica_stale"
  proof -
    obtain v where v: "copy_version ?e ?d0 = Some v" "?s0 \<le> lvv_seq_no v"
      using replay_outcome_unprocessed(2)[OF np1[OF np] o] cv1
      by (auto simp: replica_op_of_receipt_def)
    show ?thesis
    proof (cases "\<exists>w'' \<in> ?A. wr_id w'' = ?d0 \<and> copy_has_processed st r w''")
      case True
      then obtain w'' where w'': "w'' \<in> ?A" "wr_id w'' = ?d0" "copy_has_processed st r w''"
        by blast
      obtain wl where wl: "latest_processed st r wl" "wr_id wl = wr_id w''"
          "wr_seq_no w'' \<le> wr_seq_no wl"
        using latest_processed_exists[OF fin w''(1,3)] by blast
      have wlA: "wl \<in> ?A" "copy_has_processed st r wl"
        using wl(1) by (simp_all add: latest_processed_def)
      have "copy_version ?e ?d0 = Some (receipt_version wl)" using C2[OF wl(1)] wl(2) w''(2) by simp
      then have "?s0 \<le> wr_seq_no wl" using v by simp
      then have "?s0 < wr_seq_no wl" by (rule later_unprocessed[OF wlA _ np])
      then show ?thesis using wlA wl(2) w''(2) by auto
    next
      case False
      then have "copy_version ?e ?d0 = sys_restored_versions st ?d0" using C3[of ?d0] by blast
      then have "lvv_seq_no v < ?s0" using base v(1) wA by (auto simp: system_line_base_ok_def)
      then show ?thesis using v(2) by simp
    qed
  qed
  have keep_of: "copy_version ?e' (wr_id w') = copy_version ?e (wr_id w')
                 \<and> engine_shows ?e' w' = engine_shows ?e w'"
    if "?o \<noteq> Replica_apply" for w'
  proof -
    have k: "res_version_map ?e' = res_version_map ?e \<and> res_lucene ?e' = res_lucene ?e"
      using replica_apply_step_keeps_store[where e = ?e1 and op = ?op] that by simp
    have "engine_shows ?e' w' = engine_shows ?e w'" by (rule engine_shows_cong) (simp_all add: k)
    then show ?thesis using k by (simp add: copy_version_def)
  qed
  have c1: "\<forall>s. lcp_has_processed (res_lcp (sys_replicas st' r)) s \<longrightarrow>
              s \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))"
    using proc' C1 s0le by (auto simp: rep' P')
  have c2: "wr_seq_no w' \<le> lcp_max_seq_no (res_lcp (sys_replicas st' r))
            \<and> copy_version (sys_replicas st' r) (wr_id w') = Some (receipt_version w')
            \<and> engine_shows (sys_replicas st' r) w'"
    if lp: "latest_processed st' r w'" for w'
  proof -
    have w'A: "w' \<in> ?A" and p': "copy_has_processed st' r w'"
      and top: "\<forall>w'' \<in> ?A. wr_id w'' = wr_id w' \<longrightarrow> copy_has_processed st' r w'' \<longrightarrow>
                  wr_seq_no w'' \<le> wr_seq_no w'"
      using lp by (simp_all add: latest_processed_def A')
    show ?thesis
    proof (cases "wr_id w' = ?d0")
      case False
      have same: "copy_has_processed st' r w'' \<longleftrightarrow> copy_has_processed st r w''"
        if "w'' \<in> ?A" "wr_id w'' = wr_id w'" for w''
        using cp'[OF that(1)] that(2) False by auto
      have old: "latest_processed st r w'"
        unfolding latest_processed_def using w'A p' top same by auto
      have "copy_version ?e' (wr_id w') = copy_version ?e (wr_id w')"
        by (rule copy_version_cong) (simp_all add: other[OF False])
      moreover have "engine_shows ?e' w' = engine_shows ?e w'"
        by (rule engine_shows_cong) (simp_all add: other[OF False])
      ultimately show ?thesis using C2[OF old] mx by (auto simp: rep')
    next
      case True
      have ge: "?s0 \<le> wr_seq_no w'" using top wA True cp'[OF wA] by auto
      show ?thesis
      proof (cases "lcp_has_processed (res_lcp ?e) ?s0")
        case pr: True
        have o: "?o = Replica_skip_processed"
          using pr by (simp add: replay_outcome_def has_been_processed_before_def
                                 replica_op_of_receipt_def)
        have cpw: "copy_has_processed st r w" using pr by (simp add: copy_has_processed_def)
        have old: "latest_processed st r w'"
          unfolding latest_processed_def using w'A p' top cp' cpw by auto
        show ?thesis using C2[OF old] keep_of[of w'] o mx by (auto simp: rep')
      next
        case np: False
        have "?o \<noteq> Replica_skip_processed" by (rule replay_outcome_unprocessed(1)[OF np1[OF np]])
        then consider (is_stale) "?o = Replica_stale" | (is_apply) "?o = Replica_apply"
          by (cases ?o) auto
        then show ?thesis
        proof cases
          case is_apply
          have w'w: "w' = w"
          proof (rule ccontr)
            assume "w' \<noteq> w"
            then have "copy_has_processed st r w'" using cp'[OF w'A] p' by simp
            then have "wr_seq_no w' < ?s0" using AP[OF np is_apply w'A True] by simp
            then show False using ge by simp
          qed
          have "?e' = apply_replica_op ?op ?e1"
            by (rule replica_apply_step_applies[OF is_apply])
          then show ?thesis
            using s0mx apply_receipt_version[of w ?e1] apply_receipt_shows[of w ?e1] w'w
            by (simp add: rep')
        next
          case is_stale
          obtain wl where wl: "wl \<in> ?A" "wr_id wl = ?d0" "copy_has_processed st r wl"
              "?s0 < wr_seq_no wl"
            using ST[OF np is_stale] by blast
          have "wr_seq_no wl \<le> wr_seq_no w'" using top wl(1,2,3) True cp'[OF wl(1)] by auto
          then have "w' \<noteq> w" using wl(4) by auto
          then have pw': "copy_has_processed st r w'" using cp'[OF w'A] p' by simp
          have old: "latest_processed st r w'"
            unfolding latest_processed_def using w'A pw' top cp' by auto
          show ?thesis using C2[OF old] keep_of[of w'] is_stale mx by (auto simp: rep')
        qed
      qed
    qed
  qed
  have c3: "copy_version (sys_replicas st' r) d = sys_restored_versions st' d
            \<and> (\<forall>k \<in> sys_kept_writes st'. wr_id k = d \<longrightarrow>
                 engine_covers_write (sys_history st') (sys_replicas st' r) k)"
    if none: "\<forall>w'' \<in> sys_accepted_writes st'. wr_id w'' = d \<longrightarrow> \<not> copy_has_processed st' r w''"
    for d
  proof -
    have dne: "d \<noteq> ?d0" using none wA cp'[OF wA] by (auto simp: A')
    have none0: "\<forall>w'' \<in> ?A. wr_id w'' = d \<longrightarrow> \<not> copy_has_processed st r w''"
      using none cp' by (auto simp: A')
    have old: "copy_version ?e d = sys_restored_versions st d"
      "\<forall>k \<in> sys_kept_writes st. wr_id k = d \<longrightarrow> engine_covers_write (sys_history st) ?e k"
      using C3[OF none0] by simp_all
    have "copy_version ?e' d = copy_version ?e d"
      by (rule copy_version_cong) (simp_all add: other[OF dne])
    moreover have "engine_covers_write (sys_history st) ?e' k"
      if k: "k \<in> sys_kept_writes st" "wr_id k = d" for k
    proof -
      have kd: "wr_id k \<noteq> ?d0" using k(2) dne by simp
      have cov: "engine_covers_write (sys_history st) ?e k" using old(2) k by blast
      show ?thesis
        by (rule engine_covers_write_mono[OF cov order_refl other(1)[OF kd] other(2)[OF kd] mx])
    qed
    ultimately show ?thesis using old(1) by (simp add: rep' K' R' H')
  qed
  have c4: "\<forall>w'' \<in> sys_accepted_writes st'. copy_has_processed st' r w'' \<longrightarrow>
              (\<forall>w' \<in> earlier_writes (sys_accepted_writes st') w''.
                 wr_seq_no w' \<le> res_msu (sys_replicas st' r))"
  proof (intro ballI impI)
    fix w'' w'
    assume w'': "w'' \<in> sys_accepted_writes st'" and p: "copy_has_processed st' r w''"
      and w': "w' \<in> earlier_writes (sys_accepted_writes st') w''"
    have w''A: "w'' \<in> ?A" using w'' A' by simp
    have w'E: "w' \<in> earlier_writes ?A w''" using w' A' by simp
    show "wr_seq_no w' \<le> res_msu (sys_replicas st' r)"
    proof (cases "w'' = w")
      case True
      have w'A: "w' \<in> ?A" "wr_id w' = wr_id w" "wr_seq_no w' < wr_seq_no w"
        using w'E True by (simp_all add: earlier_writes_def)
      have le: "wr_seq_no w' \<le> rop_msu rop"
        by (rule replicated_write_msu_covers_earlier_writes[OF reach rop w'A])
      have "0 \<le> wr_seq_no w'" using bounds w'A(1) by (simp add: system_seq_no_bounds_ok_def)
      then have "is_assigned_seq_no (rop_msu rop)" using le by (simp add: is_assigned_seq_no_def)
      then have "rop_msu rop \<le> res_msu ?e'" by (simp add: msu' advance_msu_raises_to_seq)
      then show ?thesis using le by (simp add: rep')
    next
      case False
      then have "copy_has_processed st r w''" using cp'[OF w''A] p by simp
      then have "wr_seq_no w' \<le> res_msu ?e" using C4 w''A w'E by blast
      then show ?thesis using msu_mono by (simp add: rep')
    qed
  qed
  show ?thesis using c1 c2 c3 c4 by (simp add: line_copy_ok_def)
qed

subsection \<open>Other steps\<close>

text \<open>
  A copy stays a copy of the line when its engine keeps its version map, its
  Lucene and the seqnos it processed, its max seqno and max seqno of updates
  do not drop, and the line's writes, kept writes and restored versions stay.
\<close>

lemma line_copy_ok_engine_mono:
  assumes ok: "line_copy_ok st aid"
    and vm: "res_version_map e' = res_version_map (sys_replicas st aid)"
    and lu: "res_lucene e' = res_lucene (sys_replicas st aid)"
    and pr: "\<And>s. lcp_has_processed (res_lcp e') s \<longleftrightarrow>
                 lcp_has_processed (res_lcp (sys_replicas st aid)) s"
    and mx: "lcp_max_seq_no (res_lcp (sys_replicas st aid)) \<le> lcp_max_seq_no (res_lcp e')"
    and msu: "res_msu (sys_replicas st aid) \<le> res_msu e'"
    and rep': "sys_replicas st' aid = e'"
    and A': "sys_accepted_writes st' = sys_accepted_writes st"
    and K': "sys_kept_writes st' = sys_kept_writes st"
    and R': "sys_restored_versions st' = sys_restored_versions st"
    and H': "sys_history st \<subseteq> sys_history st'"
    and P': "lcp_max_seq_no (pes_lcp (sys_primary st)) \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))"
  shows "line_copy_ok st' aid"
proof -
  let ?A = "sys_accepted_writes st"
  let ?e = "sys_replicas st aid"
  have C1: "s \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
    if "lcp_has_processed (res_lcp ?e) s" for s
    using ok that unfolding line_copy_ok_def by blast
  have C2: "wr_seq_no w' \<le> lcp_max_seq_no (res_lcp ?e)
            \<and> copy_version ?e (wr_id w') = Some (receipt_version w') \<and> engine_shows ?e w'"
    if "latest_processed st aid w'" for w'
    using ok that unfolding line_copy_ok_def by blast
  have C3: "copy_version ?e d = sys_restored_versions st d
            \<and> (\<forall>k \<in> sys_kept_writes st. wr_id k = d \<longrightarrow> engine_covers_write (sys_history st) ?e k)"
    if "\<forall>w'' \<in> ?A. wr_id w'' = d \<longrightarrow> \<not> copy_has_processed st aid w''" for d
    using ok that unfolding line_copy_ok_def by blast
  have C4: "wr_seq_no w' \<le> res_msu ?e"
    if "w'' \<in> ?A" "copy_has_processed st aid w''" "w' \<in> earlier_writes ?A w''" for w'' w'
    using ok that unfolding line_copy_ok_def by blast
  have cp: "copy_has_processed st' aid x \<longleftrightarrow> copy_has_processed st aid x" for x
    using pr by (simp add: copy_has_processed_def rep')
  have lp: "latest_processed st' aid x \<longleftrightarrow> latest_processed st aid x" for x
    using cp by (simp add: latest_processed_def A')
  have cv: "copy_version e' = copy_version ?e" by (simp add: copy_version_def vm lu)
  have sh: "engine_shows e' x = engine_shows ?e x" for x
    by (rule engine_shows_cong) (simp_all add: vm lu)
  have cov: "engine_covers_write (sys_history st') e' k"
    if "engine_covers_write (sys_history st) ?e k" for k
    by (rule engine_covers_write_mono[OF that H']) (simp_all add: vm lu mx)
  have c1: "\<forall>s. lcp_has_processed (res_lcp (sys_replicas st' aid)) s \<longrightarrow>
              s \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))"
    using C1 pr P' by (auto simp: rep' intro: order_trans)
  have c2: "wr_seq_no x \<le> lcp_max_seq_no (res_lcp (sys_replicas st' aid))
            \<and> copy_version (sys_replicas st' aid) (wr_id x) = Some (receipt_version x)
            \<and> engine_shows (sys_replicas st' aid) x"
    if "latest_processed st' aid x" for x
    using C2[of x] that lp[of x] mx cv sh[of x] by (auto simp: rep')
  have c3: "copy_version (sys_replicas st' aid) d = sys_restored_versions st' d
            \<and> (\<forall>k \<in> sys_kept_writes st'. wr_id k = d \<longrightarrow>
                 engine_covers_write (sys_history st') (sys_replicas st' aid) k)"
    if "\<forall>w'' \<in> sys_accepted_writes st'. wr_id w'' = d \<longrightarrow> \<not> copy_has_processed st' aid w''" for d
    using C3[of d] that cp cov cv by (auto simp: rep' A' K' R')
  have c4: "\<forall>x \<in> sys_accepted_writes st'. copy_has_processed st' aid x \<longrightarrow>
              (\<forall>w' \<in> earlier_writes (sys_accepted_writes st') x.
                 wr_seq_no w' \<le> res_msu (sys_replicas st' aid))"
    using C4 cp msu by (auto simp: rep' A' intro: order_trans)
  show ?thesis using c1 c2 c3 c4 by (simp add: line_copy_ok_def)
qed

lemma line_copy_ok_frame_mono:
  assumes ok: "line_copy_ok st aid"
    and rep': "sys_replicas st' aid = sys_replicas st aid"
    and A': "sys_accepted_writes st' = sys_accepted_writes st"
    and K': "sys_kept_writes st' = sys_kept_writes st"
    and R': "sys_restored_versions st' = sys_restored_versions st"
    and H': "sys_history st \<subseteq> sys_history st'"
    and P': "lcp_max_seq_no (pes_lcp (sys_primary st)) \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))"
  shows "line_copy_ok st' aid"
  by (rule line_copy_ok_engine_mono[OF ok _ _ _ _ _ rep' A' K' R' H' P']) simp_all

lemma system_line_copies_ok_frame:
  assumes inv: "system_line_copies_ok st"
    and G: "sys_line_copies st' = sys_line_copies st"
    and rep: "sys_replicas st' = sys_replicas st"
    and A': "sys_accepted_writes st' = sys_accepted_writes st"
    and K': "sys_kept_writes st' = sys_kept_writes st"
    and R': "sys_restored_versions st' = sys_restored_versions st"
    and H': "sys_history st \<subseteq> sys_history st'"
    and P': "lcp_max_seq_no (pes_lcp (sys_primary st)) \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))"
  shows "system_line_copies_ok st'"
  using inv line_copy_ok_frame_mono[OF _ _ A' K' R' H' P'] rep
  by (simp add: system_line_copies_ok_def G)

text \<open>
  A primary write gives the line a write with the next seqno, which no copy
  has processed yet.
\<close>

lemma line_copy_ok_primary_accept:
  assumes ok: "line_copy_ok st aid" and wr: "system_write_receipts_ok st"
    and rep': "sys_replicas st' aid = sys_replicas st aid"
    and A': "sys_accepted_writes st' = insert wn (sys_accepted_writes st)"
    and seq: "wr_seq_no wn = lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
    and P': "lcp_max_seq_no (pes_lcp (sys_primary st')) = lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
    and K': "sys_kept_writes st' = sys_kept_writes st"
    and R': "sys_restored_versions st' = sys_restored_versions st"
    and H': "sys_history st \<subseteq> sys_history st'"
  shows "line_copy_ok st' aid"
proof -
  let ?A = "sys_accepted_writes st"
  let ?e = "sys_replicas st aid"
  have C1: "s \<le> lcp_max_seq_no (pes_lcp (sys_primary st))"
    if "lcp_has_processed (res_lcp ?e) s" for s
    using ok that unfolding line_copy_ok_def by blast
  have C2: "wr_seq_no w' \<le> lcp_max_seq_no (res_lcp ?e)
            \<and> copy_version ?e (wr_id w') = Some (receipt_version w') \<and> engine_shows ?e w'"
    if "latest_processed st aid w'" for w'
    using ok that unfolding line_copy_ok_def by blast
  have C3: "copy_version ?e d = sys_restored_versions st d
            \<and> (\<forall>k \<in> sys_kept_writes st. wr_id k = d \<longrightarrow> engine_covers_write (sys_history st) ?e k)"
    if "\<forall>w'' \<in> ?A. wr_id w'' = d \<longrightarrow> \<not> copy_has_processed st aid w''" for d
    using ok that unfolding line_copy_ok_def by blast
  have C4: "wr_seq_no w' \<le> res_msu ?e"
    if "w'' \<in> ?A" "copy_has_processed st aid w''" "w' \<in> earlier_writes ?A w''" for w'' w'
    using ok that unfolding line_copy_ok_def by blast
  have later: "\<forall>w'' \<in> ?A. wr_seq_no w'' < wr_seq_no wn"
    using wr seq by (auto simp: system_write_receipts_ok_def)
  have cp: "copy_has_processed st' aid x \<longleftrightarrow> copy_has_processed st aid x" for x
    by (simp add: copy_has_processed_def rep')
  have npn: "\<not> copy_has_processed st aid wn"
    using C1[of "wr_seq_no wn"] seq by (auto simp: copy_has_processed_def)
  have lp: "latest_processed st' aid x \<longleftrightarrow> latest_processed st aid x" for x
    using npn by (auto simp: latest_processed_def A' cp)
  have cov: "engine_covers_write (sys_history st') ?e k"
    if "engine_covers_write (sys_history st) ?e k" for k
    by (rule engine_covers_write_mono[OF that H']) simp_all
  have c1: "\<forall>s. lcp_has_processed (res_lcp (sys_replicas st' aid)) s \<longrightarrow>
              s \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))"
  proof (intro allI impI)
    fix s assume "lcp_has_processed (res_lcp (sys_replicas st' aid)) s"
    then have "s \<le> lcp_max_seq_no (pes_lcp (sys_primary st))" using C1 rep' by simp
    then show "s \<le> lcp_max_seq_no (pes_lcp (sys_primary st'))" using P' by simp
  qed
  have c2: "wr_seq_no x \<le> lcp_max_seq_no (res_lcp (sys_replicas st' aid))
            \<and> copy_version (sys_replicas st' aid) (wr_id x) = Some (receipt_version x)
            \<and> engine_shows (sys_replicas st' aid) x"
    if "latest_processed st' aid x" for x
    using C2[of x] that lp[of x] by (simp add: rep')
  have c3: "copy_version (sys_replicas st' aid) d = sys_restored_versions st' d
            \<and> (\<forall>k \<in> sys_kept_writes st'. wr_id k = d \<longrightarrow>
                 engine_covers_write (sys_history st') (sys_replicas st' aid) k)"
    if "\<forall>w'' \<in> sys_accepted_writes st'. wr_id w'' = d \<longrightarrow> \<not> copy_has_processed st' aid w''" for d
    using C3[of d] that cov by (auto simp: rep' A' K' R' cp)
  have c4: "\<forall>x \<in> sys_accepted_writes st'. copy_has_processed st' aid x \<longrightarrow>
              (\<forall>w' \<in> earlier_writes (sys_accepted_writes st') x.
                 wr_seq_no w' \<le> res_msu (sys_replicas st' aid))"
  proof (intro ballI impI)
    fix x w'
    assume x: "x \<in> sys_accepted_writes st'" and p: "copy_has_processed st' aid x"
      and w': "w' \<in> earlier_writes (sys_accepted_writes st') x"
    have xA: "x \<in> ?A" using x p npn cp A' by auto
    have "w' \<in> earlier_writes ?A x" using w' earlier_writes_insert_later[OF later xA] A' by simp
    then show "wr_seq_no w' \<le> res_msu (sys_replicas st' aid)"
      using C4[OF xA _] p cp rep' by simp
  qed
  show ?thesis using c1 c2 c3 c4 by (simp add: line_copy_ok_def)
qed

subsection \<open>Every reachable state\<close>

lemma system_line_copies_ok_initial:
  "system_line_copies_ok (system_initial required initial_gcp term initial_cs)"
  using lcp_bounded_processed[OF lcp_bounded_initial]
  by (simp add: system_line_copies_ok_def line_copy_ok_def latest_processed_def system_initial_def
                copy_version_def copy_has_processed_def replica_engine_initial_def
                primary_engine_initial_def resolve_doc_version_def lucene_version_of_def
                lucene_initial_def)

lemma system_step_preserves_line_copies_ok:
  assumes inv: "system_line_copies_ok st" and reach: "system_reachable st"
    and step: "system_step st st'"
  shows "system_line_copies_ok st'"
proof -
  have eng: "system_engines_ok st" by (rule system_reachable_engines_ok[OF reach])
  have base: "system_line_base_ok st" by (rule system_reachable_line_base_ok[OF reach])
  have wr: "system_write_receipts_ok st" by (rule system_reachable_write_receipts_ok[OF reach])
  have occ: "system_occ_history_ok st" by (rule system_reachable_occ_history_ok[OF reach])
  have msu: "system_msu_ok st" by (rule system_reachable_msu_ok[OF reach])
  have pp: "system_primary_processed_ok st" by (rule system_reachable_primary_processed_ok[OF reach])
  have kept: "system_kept_writes_ok st" by (rule system_reachable_kept_writes_ok[OF reach])
  have bounds: "system_seq_no_bounds_ok st" by (rule system_reachable_seq_no_bounds[OF reach])
  have hmono: "sys_history st \<subseteq> sys_history st'" by (rule system_step_history_mono(1)[OF step])
  have ok: "line_copy_ok st a" if "a \<in> sys_line_copies st" for a
    using inv that by (simp add: system_line_copies_ok_def)
  note of_primary = line_copy_ok_of_primary[OF eng base wr occ msu pp kept bounds]
  show ?thesis
    using step
  proof (cases rule: system_step.cases)
    case (sys_start_promotion aid)
    let ?p = "engine_of_replica (sys_replicas st aid)"
    show ?thesis
      unfolding system_line_copies_ok_def
    proof
      fix a assume "a \<in> sys_line_copies st'"
      then have "line_start_ok ?p (takeover_kept_writes aid st) (sys_history st) (sys_replicas st a)"
        using sys_start_promotion by (simp add: system_hand_over_primary_def line_start_copies_def)
      then show "line_copy_ok st' a"
        by (rule line_copy_ok_at_line_start)
           (simp_all add: sys_start_promotion system_hand_over_primary_def)
    qed
  next
    case (sys_recover_from_store aid)
    show ?thesis
      unfolding system_line_copies_ok_def
    proof
      fix a assume "a \<in> sys_line_copies st'"
      then have "line_start_ok primary_engine_initial {} (sys_history st) (sys_replicas st a)"
        using sys_recover_from_store
        by (simp add: system_recover_from_store_def line_start_copies_def)
      then show "line_copy_ok st' a"
        by (rule line_copy_ok_at_line_start)
           (simp_all add: sys_recover_from_store system_recover_from_store_def
                          primary_current_version_initial)
    qed
  next
    case (sys_restart_from_store aid locs)
    let ?p = "(restarted_primary (sys_stores st aid) locs)\<lparr>
                pes_lcp := fill_seq_no_gaps_lcp (pes_lcp (restarted_primary (sys_stores st aid) locs))\<rparr>"
    show ?thesis
      unfolding system_line_copies_ok_def
    proof
      fix a assume "a \<in> sys_line_copies st'"
      then have "line_start_ok ?p (restart_kept_writes aid st) (sys_history st) (sys_replicas st a)"
        using sys_restart_from_store
        by (simp add: system_restart_from_store_def line_start_copies_def)
      then show "line_copy_ok st' a"
        by (rule line_copy_ok_at_line_start)
           (simp_all add: sys_restart_from_store system_restart_from_store_def)
    qed
  next
    case (sys_crash_primary p)
    show ?thesis
      unfolding system_line_copies_ok_def
    proof
      fix a assume "a \<in> sys_line_copies st'"
      then have "line_start_ok primary_engine_initial {} (sys_history st) (sys_replicas st a)"
        using sys_crash_primary by (simp add: line_start_copies_def)
      then show "line_copy_ok st' a"
        by (rule line_copy_ok_at_line_start)
           (simp_all add: sys_crash_primary primary_current_version_initial)
    qed
  next
    case (sys_primary_write_locked req pt)
    then have st': "st' = system_apply_primary_write req pt st" by simp
    have G: "sys_line_copies st' = sys_line_copies st" by (simp add: st')
    have rep: "sys_replicas st' = sys_replicas st"
      by (simp add: st' system_apply_primary_write_preserves_receipt_fields)
    have R': "sys_restored_versions st' = sys_restored_versions st"
      and K': "sys_kept_writes st' = sys_kept_writes st"
      by (simp_all add: st' system_apply_primary_write_preserves_crash_fields)
    show ?thesis
    proof (cases "primary_write_ok (sys_primary st) req")
      case False
      have "sys_accepted_writes st' = sys_accepted_writes st" "sys_primary st' = sys_primary st"
        using False by (simp_all add: st' system_apply_primary_write_reject)
      then show ?thesis
        by (intro system_line_copies_ok_frame[OF inv G rep _ K' R' hmono]) simp_all
    next
      case True
      let ?n = "lcp_max_seq_no (pes_lcp (sys_primary st)) + 1"
      let ?wn = "write_receipt_of req pt ?n (primary_assigned_version req (sys_primary st))"
      have max': "lcp_max_seq_no (pes_lcp (sys_primary st')) = ?n"
        using True
        by (simp add: st' system_apply_primary_write_accept apply_primary_accept_max_seq_no)
      have A': "sys_accepted_writes st' = insert ?wn (sys_accepted_writes st)"
        using True by (simp add: st' system_apply_primary_write_accept)
      have seq: "wr_seq_no ?wn = ?n" by (simp add: write_receipt_of_def)
      show ?thesis
        unfolding system_line_copies_ok_def G
      proof
        fix a assume "a \<in> sys_line_copies st"
        then show "line_copy_ok st' a"
          using line_copy_ok_primary_accept[OF ok wr _ A' seq max' K' R' hmono] rep by simp
      qed
    qed
  next
    case (sys_replica_write w rop aid needs_refresh)
    have frame: "sys_line_copies st' = sys_line_copies st"
      "sys_accepted_writes st' = sys_accepted_writes st"
      "sys_kept_writes st' = sys_kept_writes st"
      "sys_restored_versions st' = sys_restored_versions st"
      "sys_history st' = sys_history st" "sys_primary st' = sys_primary st"
      using sys_replica_write by simp_all
    show ?thesis
      unfolding system_line_copies_ok_def frame(1)
    proof
      fix a assume a: "a \<in> sys_line_copies st"
      show "line_copy_ok st' a"
      proof (cases "a = aid")
        case True
        show ?thesis
          unfolding True
          by (rule line_copy_ok_replica_write[OF reach ok[OF a[unfolded True]]
                     \<open>sys_replications st w = Some rop\<close>])
             (simp_all add: sys_replica_write frame)
      next
        case False
        show ?thesis
          by (rule line_copy_ok_frame_mono[OF ok[OF a]])
             (simp_all add: sys_replica_write frame False)
      qed
    qed
  next
    case (sys_replica_permit_acquire aid op_term gcp msu_marker outcome)
    then have st'0: "st' = snd (system_apply_replica_permit aid op_term gcp msu_marker st)"
      by (metis snd_conv)
    obtain outcome' rps' where acq:
      "acquire_replica_permit_with_effects op_term gcp msu_marker
         (system_replica_permit_view aid st) = (outcome', rps')"
      by (cases "acquire_replica_permit_with_effects op_term gcp msu_marker
                   (system_replica_permit_view aid st)") auto
    let ?e' = "(sys_replicas st aid)\<lparr>res_msu := rps_msu rps',
                 res_global_checkpoint := rps_global_checkpoint rps'\<rparr>"
    have st'1: "st' = st\<lparr>sys_permits := rps_permits rps',
                         sys_replicas := (sys_replicas st)(aid := ?e')\<rparr>"
      using st'0 acq by (simp add: system_apply_replica_permit_def)
    have ge: "res_msu (sys_replicas st aid) \<le> rps_msu rps'"
      using replica_permit_msu_mono[of "system_replica_permit_view aid st" op_term gcp msu_marker]
            acq
      by (simp add: system_replica_permit_view_def)
    show ?thesis
      unfolding system_line_copies_ok_def
    proof
      fix a assume "a \<in> sys_line_copies st'"
      then have a: "a \<in> sys_line_copies st" by (simp add: st'1)
      show "line_copy_ok st' a"
      proof (cases "a = aid")
        case True
        show ?thesis
          unfolding True
          by (rule line_copy_ok_engine_mono[where e' = ?e', OF ok[OF a[unfolded True]]])
             (simp_all add: st'1 ge)
      next
        case False
        show ?thesis
          by (rule line_copy_ok_frame_mono[OF ok[OF a]]) (simp_all add: st'1 False)
      qed
    qed
  next
    case (sys_recovery_initiate_tracking aid rr tracker')
    show ?thesis
      unfolding system_line_copies_ok_def
    proof
      fix a assume a: "a \<in> sys_line_copies st'"
      show "line_copy_ok st' a"
      proof (cases "a = aid")
        case True
        show ?thesis
          unfolding True
          by (rule of_primary[where gcp = "rt_global_checkpoint (sys_tracker st)"
                               and tr = "res_translog (sys_replicas st aid)"])
             (simp_all add: sys_recovery_initiate_tracking)
      next
        case False
        then have "a \<in> sys_line_copies st" using a sys_recovery_initiate_tracking by simp
        then show ?thesis
          by (intro line_copy_ok_frame_mono[OF ok]) (simp_all add: sys_recovery_initiate_tracking False)
      qed
    qed
  next
    case (sys_relocation_complete_handoff rel source)
    show ?thesis
      unfolding system_line_copies_ok_def
    proof
      fix a assume a: "a \<in> sys_line_copies st'"
      show "line_copy_ok st' a"
      proof (cases "a = source")
        case True
        show ?thesis
          unfolding True
          by (rule of_primary[where gcp = "rt_global_checkpoint (sys_tracker st)"
                               and tr = "res_translog (sys_replicas st source)"])
             (simp_all add: sys_relocation_complete_handoff system_complete_relocation_handoff_def)
      next
        case False
        then have "a \<in> sys_line_copies st"
          using a sys_relocation_complete_handoff by (simp add: system_complete_relocation_handoff_def)
        then show ?thesis
          by (intro line_copy_ok_frame_mono[OF ok])
             (simp_all add: sys_relocation_complete_handoff system_complete_relocation_handoff_def
                            False)
      qed
    qed
  next
    case (sys_replica_translog_sync aid loc)
    show ?thesis
      unfolding system_line_copies_ok_def
    proof
      fix a assume "a \<in> sys_line_copies st'"
      then have a: "a \<in> sys_line_copies st" using sys_replica_translog_sync by simp
      show "line_copy_ok st' a"
      proof (cases "a = aid")
        case True
        show ?thesis
          unfolding True
          by (rule line_copy_ok_engine_mono[where e' = "replica_sync_translog loc (sys_replicas st aid)",
                                            OF ok[OF a[unfolded True]]])
             (simp_all add: sys_replica_translog_sync replica_sync_translog_def)
      next
        case False
        show ?thesis
          by (rule line_copy_ok_frame_mono[OF ok[OF a]])
             (simp_all add: sys_replica_translog_sync False)
      qed
    qed
  next
    case (sys_replica_after_write_sync aid w awa loc)
    show ?thesis
      unfolding system_line_copies_ok_def
    proof
      fix a assume "a \<in> sys_line_copies st'"
      then have a: "a \<in> sys_line_copies st" using sys_replica_after_write_sync by simp
      show "line_copy_ok st' a"
      proof (cases "a = aid")
        case True
        show ?thesis
          unfolding True
          by (rule line_copy_ok_engine_mono[where e' = "replica_sync_translog loc (sys_replicas st aid)",
                                            OF ok[OF a[unfolded True]]])
             (simp_all add: sys_replica_after_write_sync replica_sync_translog_def)
      next
        case False
        show ?thesis
          by (rule line_copy_ok_frame_mono[OF ok[OF a]])
             (simp_all add: sys_replica_after_write_sync False)
      qed
    qed
  qed ((rule system_line_copies_ok_frame[OF inv];
        simp add: hmono system_set_cs_observer_def)+)
qed

lemma system_reachable_line_copies_ok:
  "system_reachable st \<Longrightarrow> system_line_copies_ok st"
proof (induction rule: document_write_system.reachable.induct)
  case (reachable_initial state)
  then show ?case
    unfolding system_is_initial_def using system_line_copies_ok_initial by auto
next
  case (reachable_step state state')
  then show ?case using system_step_preserves_line_copies_ok by blast
qed

subsection \<open>What a copy of the line shows\<close>

theorem line_copy_covers_processed_writes:
  assumes reach: "system_reachable st" and aid: "aid \<in> sys_line_copies st"
    and w: "w \<in> sys_accepted_writes st" and p: "copy_has_processed st aid w"
  shows "engine_covers_write (sys_history st) (sys_replicas st aid) w"
proof -
  have ok: "line_copy_ok st aid"
    using system_reachable_line_copies_ok[OF reach] aid by (simp add: system_line_copies_ok_def)
  have bounds: "system_seq_no_bounds_ok st" by (rule system_reachable_seq_no_bounds[OF reach])
  have wr: "system_write_receipts_ok st" by (rule system_reachable_write_receipts_ok[OF reach])
  have occ: "system_occ_history_ok st" by (rule system_reachable_occ_history_ok[OF reach])
  have hs: "system_history_sets_ok st" by (rule system_reachable_history_sets_ok[OF reach])
  have fin: "finite (sys_accepted_writes st)" by (rule accepted_writes_finite[OF bounds wr occ])
  obtain wl where wl: "latest_processed st aid wl" "wr_id wl = wr_id w" "wr_seq_no w \<le> wr_seq_no wl"
    using latest_processed_exists[OF fin w p] by blast
  have c2: "wr_seq_no wl \<le> lcp_max_seq_no (res_lcp (sys_replicas st aid))
            \<and> engine_shows (sys_replicas st aid) wl"
    using ok wl(1) unfolding line_copy_ok_def by blast
  have wlA: "wl \<in> sys_accepted_writes st" using wl(1) by (simp add: latest_processed_def)
  have wlH: "wl \<in> sys_history st" using wlA hs by (auto simp: system_history_sets_ok_def)
  have "wl = w \<or> wr_seq_no w < wr_seq_no wl"
    using wl(3) occ wlA w by (auto simp: system_occ_history_ok_def)
  then show ?thesis using wlH wl(2) c2 by (intro engine_shows_covers) auto
qed

corollary line_copy_covers_acked_writes:
  assumes reach: "system_reachable st" and aid: "aid \<in> sys_line_copies st"
    and w: "w \<in> sys_acked_writes st" and p: "copy_has_processed st aid w"
  shows "engine_covers_write (sys_history st) (sys_replicas st aid) w"
proof -
  have "w \<in> sys_accepted_writes st"
    using system_reachable_write_receipts_ok[OF reach] w by (auto simp: system_write_receipts_ok_def)
  then show ?thesis by (rule line_copy_covers_processed_writes[OF reach aid _ p])
qed

theorem line_copy_covers_kept_writes:
  assumes reach: "system_reachable st" and aid: "aid \<in> sys_line_copies st"
    and k: "k \<in> sys_kept_writes st"
  shows "engine_covers_write (sys_history st) (sys_replicas st aid) k"
proof (cases "\<exists>w \<in> sys_accepted_writes st. wr_id w = wr_id k \<and> copy_has_processed st aid w")
  case True
  then obtain w where w: "w \<in> sys_accepted_writes st" "wr_id w = wr_id k"
      "copy_has_processed st aid w"
    by blast
  have ok: "line_copy_ok st aid"
    using system_reachable_line_copies_ok[OF reach] aid by (simp add: system_line_copies_ok_def)
  have bounds: "system_seq_no_bounds_ok st" by (rule system_reachable_seq_no_bounds[OF reach])
  have wr: "system_write_receipts_ok st" by (rule system_reachable_write_receipts_ok[OF reach])
  have occ: "system_occ_history_ok st" by (rule system_reachable_occ_history_ok[OF reach])
  have hs: "system_history_sets_ok st" by (rule system_reachable_history_sets_ok[OF reach])
  have base: "system_line_base_ok st" by (rule system_reachable_line_base_ok[OF reach])
  have fin: "finite (sys_accepted_writes st)" by (rule accepted_writes_finite[OF bounds wr occ])
  obtain wl where wl: "latest_processed st aid wl" "wr_id wl = wr_id w"
    using latest_processed_exists[OF fin w(1,3)] by blast
  have c2: "wr_seq_no wl \<le> lcp_max_seq_no (res_lcp (sys_replicas st aid))
            \<and> engine_shows (sys_replicas st aid) wl"
    using ok wl(1) unfolding line_copy_ok_def by blast
  have wlA: "wl \<in> sys_accepted_writes st" using wl(1) by (simp add: latest_processed_def)
  have wlH: "wl \<in> sys_history st" using wlA hs by (auto simp: system_history_sets_ok_def)
  have "wr_seq_no k < wr_seq_no wl" using base k wlA by (auto simp: system_line_base_ok_def)
  then show ?thesis using wl(2) w(2) c2 by (intro engine_shows_covers[OF wlH]) auto
next
  case False
  have ok: "line_copy_ok st aid"
    using system_reachable_line_copies_ok[OF reach] aid by (simp add: system_line_copies_ok_def)
  then show ?thesis using False k unfolding line_copy_ok_def by blast
qed

text \<open>A copy that takes over is a copy of the line it starts.\<close>

lemma promoted_copy_in_new_line:
  assumes reach: "system_reachable st"
  shows "aid \<in> sys_line_copies (system_hand_over_primary aid st)"
proof -
  have "res_parts_ok (sys_replicas st aid)"
    using system_reachable_engines_ok[OF reach] by (simp add: system_engines_ok_def)
  then have b: "lcp_bounded (res_lcp (sys_replicas st aid))" by (simp add: engine_parts_ok_def)
  have "line_start_ok (engine_of_replica (sys_replicas st aid)) (takeover_kept_writes aid st)
          (sys_history st) (sys_replicas st aid)"
    unfolding line_start_ok_def
  proof (intro conjI allI impI ballI)
    fix s
    assume "lcp_has_processed (res_lcp (sys_replicas st aid)) s"
    then show "s \<le> lcp_max_seq_no (pes_lcp (engine_of_replica (sys_replicas st aid)))"
      using lcp_bounded_processed[OF b] by (simp add: engine_of_replica_def)
  next
    fix d
    show "resolve_doc_version (res_version_map (sys_replicas st aid))
            (res_lucene (sys_replicas st aid)) d =
          primary_current_version (engine_of_replica (sys_replicas st aid)) d"
      by (simp add: primary_current_version_def engine_of_replica_def)
  next
    fix k
    assume "k \<in> takeover_kept_writes aid st"
    then show "engine_covers_write (sys_history st) (sys_replicas st aid) k"
      by (simp add: takeover_kept_writes_def)
  qed
  then show ?thesis by (simp add: system_hand_over_primary_def line_start_copies_def)
qed

end
