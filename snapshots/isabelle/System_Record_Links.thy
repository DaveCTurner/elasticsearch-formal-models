theory System_Record_Links
  imports System_Live_Indices
begin

section \<open>A shard snapshot in flight has an active shard in an entry of its snapshot\<close>

text \<open>
  A data node's shard_record of a shard snapshot exists from the start, which needs the status the master
  published for an active shard of an entry, until the report, which the master accepts in the same
  step. Until then the entry of the snapshot holds the shard as active: the master drops an active
  shard only when it accepts the shard's result. So the indices of the shard records are indices of
  entries.
\<close>

definition link_records_active :: "system \<Rightarrow> bool"
  where "link_records_active sys =
    (\<forall>key shard_record. system_shard sys key = Some shard_record
       \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)).
              snapshot entry = fst (shard_position_target shard_record) \<and> has_active entry key))"

lemma link_records_active_initial:
  assumes "system_initial sys"
  shows "link_records_active sys"
  using assms
  by (simp add: link_records_active_def system_initial_def shard_initial_def)

lemma shard_start_position_target:
  "shard_position_target (shard_start_position snapshot_id index shard previous) = (snapshot_id, index, shard)"
  by (cases previous) simp_all

lemma shard_step_targets:
  assumes "shard_snapshotter_step records shared event records' shared'"
  shows "\<forall>key shard_record'. records' key = Some shard_record'
           \<longrightarrow> (\<exists>shard_record. records key = Some shard_record
                             \<and> fst (shard_position_target shard_record) = fst (shard_position_target shard_record'))
             \<or> (records key = None
                \<and> (\<exists>previous. Init_shard_snapshot_status
                                  (fst (shard_position_target shard_record'))
                                  (fst key)
                                  (snd key)
                                  previous
                                 \<in> shard_snapshot_statuses shared))"
  using assms
  unfolding shard_snapshotter_step_def start_shard_snapshot_def read_shard_generation_blob_def
    write_generation_blob_def upload_data_blob_def write_shard_level_snapshot_blob_def
    report_shard_result_def fail_shard_snapshot_def fail_read_history_def fail_write_generation_def fail_upload_data_def fail_write_shard_level_snapshot_blob_def start_shard_clone_def write_clone_snapshot_blob_def write_clone_generation_blob_def fail_write_clone_snapshot_blob_def fail_write_clone_generation_blob_def abandon_shard_snapshot_def answer_shard_status_def
  by (elim disjE exE conjE) (auto simp: shard_start_position_target split: if_splits)

lemma shard_step_report:
  assumes "shard_snapshotter_step records shared (Some result) records' shared'"
  shows "\<exists>snapshot_id index shard outcome.
           result = Shard_snapshot_result snapshot_id index shard outcome
           \<and> records' (index, shard) = None
           \<and> (\<forall>key. key \<noteq> (index, shard) \<longrightarrow> records' key = records key)"
  using assms
  unfolding shard_snapshotter_step_def start_shard_snapshot_def read_shard_generation_blob_def
    write_generation_blob_def upload_data_blob_def write_shard_level_snapshot_blob_def
    report_shard_result_def fail_shard_snapshot_def fail_read_history_def fail_write_generation_def fail_upload_data_def fail_write_shard_level_snapshot_blob_def start_shard_clone_def write_clone_snapshot_blob_def write_clone_generation_blob_def fail_write_clone_snapshot_blob_def fail_write_clone_generation_blob_def abandon_shard_snapshot_def answer_shard_status_def
  by (auto split: if_splits)

lemma system_step_shard_sip:
  assumes "system_step participants sys sys'"
  shows "(system_shard sys' = system_shard sys
          \<and> (same_except_slot (system_sip sys) (system_sip sys')
             \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                        \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result)))))
         \<or> (\<exists>event shard_after shared_after.
              shard_snapshotter_step
                  (system_shard sys)
                  (shard_view (system_common sys))
                  event
                  shard_after
                  shared_after
              \<and> system_shard sys' = shard_after
              \<and> ((event = None \<and> system_sip sys' = system_sip sys)
                 \<or> (\<exists>result. event = Some result
                             \<and> sip_step
                                   (system_sip sys)
                                   (Some (Receive_shard_result result))
                                   (system_sip sys'))))
         \<or> (system_restart sys sys' \<and> system_shard sys' = system_shard sys)"
  using assms
  by (cases rule: system_step.cases) (auto simp: sip_local_event_def same_except_slot_def)

lemma link_records_active_step:
  assumes "link_snapshot_statuses_init sys" and "link_records_active sys" and "system_step
                                                                                   participants
                                                                                   sys
                                                                                   sys'"
  shows "link_records_active sys'"
  unfolding link_records_active_def
proof (intro allI impI)
  fix key shard_record'
  assume present: "system_shard sys' key = Some shard_record'"
  from system_step_shard_sip[OF assms(3)] show "\<exists>entry \<in> set (entries (system_sip sys')).
              snapshot entry = fst (shard_position_target shard_record') \<and> has_active entry key"
  proof (elim disjE)
    assume "system_restart sys sys' \<and> system_shard sys' = system_shard sys"
    with present show ?thesis by (cases key) auto
  next
    assume branch: "system_shard sys' = system_shard sys
                    \<and> (same_except_slot (system_sip sys) (system_sip sys')
                       \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                                  \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))))"
    then have same: "system_shard sys' = system_shard sys"
      and sips: "same_except_slot (system_sip sys) (system_sip sys')
                 \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                            \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result)))"
      by blast+
    from same present have old: "system_shard sys key = Some shard_record'" by simp
    from assms(2)[unfolded link_records_active_def, rule_format, OF old]
    obtain entry where
      entry: "entry \<in> set (entries (system_sip sys))" "snapshot entry = fst (shard_position_target shard_record')"
        "has_active entry key"
      by blast
    show ?thesis
    proof (rule disjE[OF sips])
      assume "same_except_slot (system_sip sys) (system_sip sys')"
      with entry show ?thesis by (auto simp: same_except_slot_def)
    next
      assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                      \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))"
      then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
        and not_result: "\<forall>result. event \<noteq> Some (Receive_shard_result result)" by blast
      from sip_step_active_stays[OF step entry(1,3)] not_result entry(2)
      show ?thesis by auto
    qed
  next
    assume branch: "\<exists>event shard_after shared_after.
              shard_snapshotter_step
                  (system_shard sys)
                  (shard_view (system_common sys))
                  event
                  shard_after
                  shared_after
              \<and> system_shard sys' = shard_after
              \<and> ((event = None \<and> system_sip sys' = system_sip sys)
                 \<or> (\<exists>result. event = Some result
                             \<and> sip_step
                                   (system_sip sys)
                                   (Some (Receive_shard_result result))
                                   (system_sip sys')))"
    then obtain event shard_after shared_after where
      step: "shard_snapshotter_step
                 (system_shard sys)
                 (shard_view (system_common sys))
                 event
                 shard_after
                 shared_after"
      and after: "system_shard sys' = shard_after"
      and rest: "(event = None \<and> system_sip sys' = system_sip sys)
                 \<or> (\<exists>result. event = Some result
                             \<and> sip_step
                                   (system_sip sys)
                                   (Some (Receive_shard_result result))
                                   (system_sip sys'))"
      by blast
    from rest show ?thesis
    proof (elim disjE exE conjE)
      assume "event = None" and sip_same: "system_sip sys' = system_sip sys"
      from present after have pa: "shard_after key = Some shard_record'" by simp
      from shard_step_targets[OF step, rule_format, of key shard_record', OF pa]
      show ?thesis
      proof (elim disjE exE conjE)
        fix shard_record
        assume "system_shard sys key = Some shard_record"
          "fst (shard_position_target shard_record) = fst (shard_position_target shard_record')"
        from this(1) have "\<exists>entry \<in> set (entries (system_sip sys)).
                  snapshot entry = fst (shard_position_target shard_record) \<and> has_active entry key"
          using assms(2)[unfolded link_records_active_def] by blast
        with sip_same \<open>fst (shard_position_target shard_record) = fst (shard_position_target shard_record')\<close>
        show ?thesis by auto
      next
        fix previous
        assume "Init_shard_snapshot_status
                    (fst (shard_position_target shard_record'))
                    (fst key)
                    (snd key)
                    previous
                  \<in> shard_snapshot_statuses (shard_view (system_common sys))"
        then have "Init_shard_snapshot_status
                       (fst (shard_position_target shard_record'))
                       (fst key)
                       (snd key)
                       previous
                     \<in> system_snapshot_statuses (system_common sys)"
          by (simp add: shard_view_def)
        from assms(1)[unfolded link_snapshot_statuses_init_def, rule_format, OF this] sip_same
        show ?thesis
          by simp
      qed
    next
      fix result
      assume event: "event = Some result"
        and sip: "sip_step (system_sip sys) (Some (Receive_shard_result result)) (system_sip sys')"
      from step event have step': "shard_snapshotter_step
                                       (system_shard sys)
                                       (shard_view (system_common sys))
                                       (Some result)
                                       shard_after
                                       shared_after" by simp
      from shard_step_report[OF step'] obtain snapshot_id index shard outcome where
        result: "result = Shard_snapshot_result snapshot_id index shard outcome"
        and cleared: "shard_after (index, shard) = None"
        and others: "\<forall>other. other \<noteq> (index, shard) \<longrightarrow> shard_after other = system_shard sys other"
        by blast
      from present after cleared have differs: "key \<noteq> (index, shard)" by auto
      from others[rule_format, OF differs] present after
      have old: "system_shard sys key = Some shard_record'" by simp
      from assms(2)[unfolded link_records_active_def, rule_format, OF old]
      obtain entry where
        entry: "entry \<in> set (entries (system_sip sys))"
          "snapshot entry = fst (shard_position_target shard_record')" "has_active entry key"
        by blast
      from sip_step_active_stays[OF sip entry(1,3)] result differs entry(2)
      show ?thesis
        by auto
    qed
  qed
qed

end
