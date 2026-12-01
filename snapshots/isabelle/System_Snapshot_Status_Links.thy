theory System_Snapshot_Status_Links
  imports System_Write_Slot_Links
begin

section \<open>The statuses name entries whose shards have started\<close>

text \<open>
  The statuses the master publishes name entries whose shards have started (link_snapshot_statuses), and the preservation lemmas for the blobs that are named after a snapshot.
\<close>

text \<open>
  A status is published for a shard of an entry that has started it (@{text publish_snapshot_statuses}), so
  the status names a created snapshot, and the entry of that snapshot has the shard started or done
  for as long as the status stands (an entry's shard never goes back to the queue).
\<close>

definition link_snapshot_statuses :: "system \<Rightarrow> bool"
  where "link_snapshot_statuses sys =
    (\<forall>snapshot_id index shard previous.
       Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)
       \<longrightarrow> snapshot_id \<in> system_created sys
         \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
              \<longrightarrow> nonqueued entry (index, shard)))"

lemma link_snapshot_statuses_initial:
  assumes "system_initial sys"
  shows "link_snapshot_statuses sys"
proof -
  from assms have "system_snapshot_statuses (system_common sys) = {}"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_snapshot_statuses_def)
qed

lemma system_snapshot_statuses_step:
  assumes "system_step participants sys sys'"
    and "status \<in> system_snapshot_statuses (system_common sys')"
    and "\<forall>snapshot_id source_id index shard. status \<noteq> Clone_shard_status
                                                          snapshot_id
                                                          source_id
                                                          index
                                                          shard"
  shows "status \<in> system_snapshot_statuses (system_common sys)
         \<or> (\<exists>entry index shard previous.
              entry \<in> set (entries (system_sip sys))
              \<and> shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)
              \<and> status = Init_shard_snapshot_status (snapshot entry) index shard previous)"
proof (cases "Shard_component \<in> participants")
  case False
  from system_step_snapshot_statuses[OF assms(1) False] assms(2,3)
  show ?thesis
    by (auto simp: snapshot_status_published_def publish_statuses_def split: option.splits)
next
  case True
  from assms(1) True show ?thesis
  proof (cases rule: system_step.cases)
    case (shard_alone shard_after shared_after)
    from shard_alone have step: "shard_snapshotter_step
                                     (system_shard sys)
                                     (shard_view (system_common sys))
                                     None
                                     shard_after
                                     shared_after"
      and eq: "sys' = sys\<lparr>
        system_shard  := shard_after,
        system_common := shard_inject shared_after (system_common sys)
      \<rparr>"
      by blast+
    from step_frame[OF step] have "shard_snapshot_statuses shared_after \<subseteq> shard_snapshot_statuses (shard_view (system_common sys))"
      by blast
    with assms(2) eq show ?thesis by (auto simp: shard_inject_def shard_view_def)
  next
    case (shard_result result shard_after shared_after sip_after)
    from shard_result have step: "shard_snapshotter_step
                                      (system_shard sys)
                                      (shard_view (system_common sys))
                                      (Some result)
                                      shard_after
                                      shared_after"
      and eq: "sys' = sys\<lparr>
        system_sip    := sip_after,
        system_shard  := shard_after,
        system_common := shard_inject shared_after (system_common sys)
      \<rparr>"
      by blast+
    from step_frame[OF step] have "shard_snapshot_statuses shared_after \<subseteq> shard_snapshot_statuses (shard_view (system_common sys))"
      by blast
    with assms(2) eq show ?thesis by (auto simp: shard_inject_def shard_view_def)
  qed auto
qed

lemma link_snapshot_statuses_step:
  assumes "system_guarantee sys" and "live_entries_created sys" and "link_snapshot_statuses sys"
    and "system_step participants sys sys'"
  shows "link_snapshot_statuses sys'"
proof -
  from assms(1) have distinct: "distinct_snapshots (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  show ?thesis
    unfolding link_snapshot_statuses_def
  proof (intro allI impI)
    fix snapshot_id index shard previous
    assume status: "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys')"
    have not_clone: "\<forall>snapshot_id' source_id index' shard'.
        Init_shard_snapshot_status snapshot_id index shard previous \<noteq> Clone_shard_status
                                                                          snapshot_id'
                                                                          source_id
                                                                          index'
                                                                          shard'"
      by simp
    have facts: "snapshot_id \<in> system_created sys
                 \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                      \<longrightarrow> nonqueued entry (index, shard))"
      using system_snapshot_statuses_step[OF assms(4) status not_clone]
    proof
      assume "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)"
      with assms(3) show ?thesis by (auto simp: link_snapshot_statuses_def)
    next
      assume "\<exists>entry index' shard' previous'. entry \<in> set (entries (system_sip sys))
                                              \<and> shards entry (index', shard') = Some (Shard_Snapshot_Status.Shard_init previous')
                                              \<and> Init_shard_snapshot_status
                                                    snapshot_id
                                                    index
                                                    shard
                                                    previous
                                                =
                                                 Init_shard_snapshot_status
                                                     (snapshot entry)
                                                     index'
                                                     shard'
                                                     previous'"
      then obtain entry where member: "entry \<in> set (entries (system_sip sys))"
        and init: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)"
        and named: "snapshot_id = snapshot entry" by auto
      from assms(2) member named have "snapshot_id \<in> system_created sys"
        by (auto simp: live_entries_created_def entry_snapshots_def)
      moreover have "\<forall>other \<in> set (entries (system_sip sys)). snapshot other = snapshot_id
                       \<longrightarrow> nonqueued other (index, shard)"
      proof (intro ballI impI)
        fix other
        assume "other \<in> set (entries (system_sip sys))" and "snapshot other = snapshot_id"
        with named member distinct have "other = entry"
          by (auto simp: distinct_snapshots_def distinct_map inj_on_def)
        with init show "nonqueued other (index, shard)" by (auto simp: nonqueued_def)
      qed
      ultimately show ?thesis by blast
    qed
    from facts have created: "snapshot_id \<in> system_created sys"
      and started: "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                       \<longrightarrow> nonqueued entry (index, shard)" by blast+
    from system_step_sip_events[OF assms(4)] show
      "snapshot_id \<in> system_created sys'
       \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
            \<longrightarrow> nonqueued entry (index, shard))"
    proof (elim disjE)
      assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
      with created started show ?thesis by simp
    next
      assume "(system_takeover sys sys' \<or> system_restart sys sys')
              \<and> system_created sys' = system_created sys
              \<and> Finalize_component \<in> participants
              \<and> Delete_component \<in> participants"
      with created started show ?thesis by auto
    next
      assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                      \<and> system_created sys' = system_created sys \<union> event_snapshots event
                      \<and> event_snapshots event \<inter> system_created sys = {}
                      \<and> (\<forall>snapshot_id expected request_results. event = Some (Send_finalize_request (Finalize_start
                                                                                                         snapshot_id
                                                                                                         expected
                                                                                                         request_results))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                            (Finalize_done snapshot_id published))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>published reported_shards. event = Some (Receive_delete_published published reported_shards)
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>published. event = Some (Receive_delete_done published)
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>snapshot_id. event = Some (Receive_finalize_response (Finalize_failed snapshot_id))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (event = Some Receive_delete_failed \<longrightarrow> Delete_component \<in> participants)"
      then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
        and created': "system_created sys' = system_created sys \<union> event_snapshots event"
        and fresh: "event_snapshots event \<inter> system_created sys = {}" by blast
      show ?thesis
      proof (intro conjI ballI impI)
        from created created' show "snapshot_id \<in> system_created sys'" by auto
      next
        fix entry'
        assume member: "entry' \<in> set (entries (system_sip sys'))" and named: "snapshot entry' = snapshot_id"
        from sip_step_entries_grow[OF step member]
        show "nonqueued entry' (index, shard)"
        proof
          assume "\<exists>entry \<in> set (entries (system_sip sys)). entry_grows entry entry'"
          then obtain entry where "entry \<in> set (entries (system_sip sys))" "entry_grows entry entry'" by blast
          with started named show ?thesis by (auto simp: entry_grows_def)
        next
          assume "\<exists>new_snapshot source keys. event = Some (Create_snapshot new_snapshot source keys)
                                             \<and> snapshot entry' = new_snapshot
                                             \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys)"
          with fresh named created show ?thesis by (auto simp: event_snapshots_def)
        qed
      qed
    qed
  qed
qed

subsection \<open>The blobs named after a snapshot\<close>

text \<open>
  A finalize that is in flight keeps its snapshot until it ends, and it ends only from the position
  that emits its list.
\<close>

lemma system_step_finalize_position:
  assumes "system_step participants sys sys'" and "system_finalize sys = Some position"
    and "distinct_snapshots (system_sip sys)"
  shows "(\<exists>position'. system_finalize sys' = Some position'
                      \<and> finalize_position_snapshot position' = finalize_position_snapshot position)
         \<or> (system_finalize sys' = None \<and> finalize_position_emitting position)
         \<or> (system_finalize sys' = None
            \<and> finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys'))
         \<or> (system_finalize sys' = None \<and> system_takeover sys sys')"
proof (cases "Finalize_component \<in> participants")
  case False
  with assms show ?thesis using system_step_frame_locals by auto
next
  case True
  have internal: "\<And>shared1 event shared2 finalize_after.
      finalizer_step (system_finalize sys) shared1 event finalize_after shared2
      \<Longrightarrow> (\<forall>request. event \<noteq> Some (Finalize_requested request))
      \<Longrightarrow> (\<forall>request. event \<noteq> Some (Cleanup_emitted request))
      \<Longrightarrow> \<exists>position'. finalize_after = Some position'
                    \<and> finalize_position_snapshot position' = finalize_position_snapshot position"
  proof -
    fix shared1 event shared2 finalize_after
    assume step: "finalizer_step (system_finalize sys) shared1 event finalize_after shared2"
      and no_request: "\<forall>request. event \<noteq> Some (Finalize_requested request)"
      and no_emit: "\<forall>request. event \<noteq> Some (Cleanup_emitted request)"
    from step assms(2) no_request no_emit show "\<exists>position'. finalize_after = Some position'
                                                            \<and> finalize_position_snapshot position' = finalize_position_snapshot position"
      by (auto simp: finalizer_step_def finalize_read_existing_data_def finalize_write_metadata_blob_def
          finalize_start_def finalize_send_write_index_gen_def finalize_receive_published_def
          finalize_emit_cleanup_list_def split: finalize_position.splits)
  qed
  from assms(1) True show ?thesis
  proof (cases rule: system_step.cases)
    case (finalize_write_failed snapshot_id finalize_after shared_after sip_after)
    then have none: "finalize_after = None"
      using finalizer_fault_step_failure_ends by blast
    from finalize_write_failed assms(2) obtain position1 where
      "system_finalize sys = Some position1" "finalize_position_snapshot position1 = snapshot_id"
      using finalizer_fault_step_failure_position by fastforce
    with assms(2) have snap: "finalize_position_snapshot position = snapshot_id" by simp
    have sip: "sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after"
      using finalize_write_failed by blast
    from sip_step_finalize_failed_removes[OF assms(3) sip] snap none finalize_write_failed
    show ?thesis by simp
  next
    case (finalize_alone finalize_after shared_after)
    with internal show ?thesis by auto
  next
    case (root_request_finalize request finalize_after root_after)
    with internal show ?thesis by auto
  next
    case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
    then have none: "finalize_after = None"
      using finalizer_fault_step_publish_failed by blast
    from root_fail_answer_finalize assms(2) have snap: "finalize_position_snapshot position = snapshot_id"
      by simp
    have sip: "sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after"
      using root_fail_answer_finalize by blast
    from sip_step_finalize_failed_removes[OF assms(3) sip] snap none root_fail_answer_finalize
    show ?thesis by simp
  next
    case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
    with internal show ?thesis by auto
  next
    case (finalize_request request sip_after finalize_after)
    from finalize_request have fstep: "finalizer_step
                                           (system_finalize sys)
                                           (finalize_view (system_common sys))
                                           (Some (Finalize_requested request))
                                           finalize_after
                                           (finalize_view (system_common sys))"
      by blast
    with assms(2) show ?thesis by (auto simp: finalizer_step_def finalize_start_def)
  next
    case (finalize_list request finalize_after removal_after)
    from finalize_list have fstep: "finalizer_step
                                        (system_finalize sys)
                                        (finalize_view (system_common sys))
                                        (Some (Cleanup_emitted request))
                                        finalize_after
                                        (finalize_view (system_common sys))"
      and eq: "sys' = sys\<lparr>system_finalize := finalize_after, system_removal := removal_after\<rparr>"
      by blast+
    from fstep assms(2) eq show ?thesis
      by (cases request)
         (auto simp: finalizer_step_def finalize_emit_cleanup_list_def split: finalize_position.splits)
  qed (auto simp: entry_snapshots_def)
qed

text \<open>
  The entries of a step: an id that was minted before is held by an entry after the step only if it
  was held before, and a shard that had started has still started.
\<close>

lemma step_entries_started:
  assumes "snapshot_id \<in> system_created sys"
    and "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id \<longrightarrow> nonqueued entry key"
    and "system_step participants sys sys'"
  shows "snapshot_id \<in> system_created sys'"
    and "\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id \<longrightarrow> nonqueued entry key"
proof -
  from system_step_sip_events[OF assms(3)] have
    "snapshot_id \<in> system_created sys'
     \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id \<longrightarrow> nonqueued entry key)"
  proof (elim disjE)
    assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
    with assms(1,2) show ?thesis by simp
  next
    assume "(system_takeover sys sys' \<or> system_restart sys sys')
            \<and> system_created sys' = system_created sys
            \<and> Finalize_component \<in> participants
            \<and> Delete_component \<in> participants"
    with assms(1,2) show ?thesis by auto
  next
    assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> system_created sys' = system_created sys \<union> event_snapshots event
                    \<and> event_snapshots event \<inter> system_created sys = {}
                    \<and> (\<forall>snapshot_id expected request_results. event = Some (Send_finalize_request (Finalize_start
                                                                                                       snapshot_id
                                                                                                       expected
                                                                                                       request_results))
                         \<longrightarrow> Finalize_component \<in> participants)
                    \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                          (Finalize_done snapshot_id published))
                         \<longrightarrow> Finalize_component \<in> participants)
                    \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                         \<longrightarrow> Delete_component \<in> participants)
                    \<and> (\<forall>published reported_shards. event = Some (Receive_delete_published published reported_shards)
                         \<longrightarrow> Delete_component \<in> participants)
                    \<and> (\<forall>published. event = Some (Receive_delete_done published)
                         \<longrightarrow> Delete_component \<in> participants)
                    \<and> (\<forall>snapshot_id. event = Some (Receive_finalize_response (Finalize_failed snapshot_id))
                         \<longrightarrow> Finalize_component \<in> participants)
                    \<and> (event = Some Receive_delete_failed \<longrightarrow> Delete_component \<in> participants)"
    then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
      and created': "system_created sys' = system_created sys \<union> event_snapshots event"
      and fresh: "event_snapshots event \<inter> system_created sys = {}" by blast
    show ?thesis
    proof (intro conjI ballI impI)
      from assms(1) created' show "snapshot_id \<in> system_created sys'" by auto
    next
      fix entry'
      assume member: "entry' \<in> set (entries (system_sip sys'))" and named: "snapshot entry' = snapshot_id"
      from sip_step_entries_grow[OF step member] show "nonqueued entry' key"
      proof
        assume "\<exists>entry \<in> set (entries (system_sip sys)). entry_grows entry entry'"
        then obtain entry where member_old: "entry \<in> set (entries (system_sip sys))"
          and grows: "entry_grows entry entry'" by blast
        from grows have same_name: "snapshot entry = snapshot entry'" and
          carry: "\<forall>key. nonqueued entry key \<longrightarrow> nonqueued entry' key" by (simp_all add: entry_grows_def)
        from assms(2) member_old same_name named have "nonqueued entry key" by simp
        with carry show ?thesis by blast
      next
        assume "\<exists>new_snapshot source keys. event = Some (Create_snapshot new_snapshot source keys)
                                           \<and> snapshot entry' = new_snapshot
                                           \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys)"
        with fresh named assms(1) show ?thesis by (auto simp: event_snapshots_def)
      qed
    qed
  qed
  then show "snapshot_id \<in> system_created sys'"
    and "\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id \<longrightarrow> nonqueued entry key"
    by blast+
qed

text \<open>
  An id that was minted and is held by an entry after a step was held before it, or the step is not a
  create of it.
\<close>

lemma step_entry_snapshots:
  assumes "snapshot_id \<in> system_created sys" and "snapshot_id \<in> entry_snapshots (system_sip sys')"
    and "system_step participants sys sys'"
  shows "snapshot_id \<in> entry_snapshots (system_sip sys)"
  using system_step_sip_events[OF assms(3)]
proof (elim disjE)
  assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
  with assms(2) show ?thesis by simp
next
  assume "(system_takeover sys sys' \<or> system_restart sys sys')
          \<and> system_created sys' = system_created sys
          \<and> Finalize_component \<in> participants
          \<and> Delete_component \<in> participants"
  with assms(2) show ?thesis by (auto simp: entry_snapshots_def)
next
  assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                  \<and> system_created sys' = system_created sys \<union> event_snapshots event
                  \<and> event_snapshots event \<inter> system_created sys = {}
                  \<and> (\<forall>snapshot_id expected request_results. event = Some (Send_finalize_request (Finalize_start
                                                                                                     snapshot_id
                                                                                                     expected
                                                                                                     request_results))
                       \<longrightarrow> Finalize_component \<in> participants)
                  \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                        (Finalize_done snapshot_id published))
                       \<longrightarrow> Finalize_component \<in> participants)
                  \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                       \<longrightarrow> Delete_component \<in> participants)
                  \<and> (\<forall>published reported_shards. event = Some (Receive_delete_published published reported_shards)
                       \<longrightarrow> Delete_component \<in> participants)
                  \<and> (\<forall>published. event = Some (Receive_delete_done published)
                       \<longrightarrow> Delete_component \<in> participants)
                  \<and> (\<forall>snapshot_id. event = Some (Receive_finalize_response (Finalize_failed snapshot_id))
                       \<longrightarrow> Finalize_component \<in> participants)
                  \<and> (event = Some Receive_delete_failed \<longrightarrow> Delete_component \<in> participants)"
  then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
    and fresh: "event_snapshots event \<inter> system_created sys = {}" by blast
  from sip_step_entry_snapshots[OF step] assms(1,2) fresh
  show ?thesis
    by (auto split: option.splits sip_event.splits simp: event_snapshots_def)
qed

text \<open>
  A finalize that holds a snapshot keeps holding it while an entry has the snapshot, because its
  list is emitted only once the snapshot has left the entries.
\<close>

lemma finalize_holds_after:
  assumes "system_guarantee sys" and "link_finalize_slot sys"
    and "system_finalize sys = Some position"
    and "finalize_position_snapshot position \<in> system_created sys"
    and "system_step participants sys sys'" and "\<not> system_takeover sys sys'"
    and "finalize_position_snapshot position \<in> entry_snapshots (system_sip sys')"
  shows "\<exists>position'. system_finalize sys' = Some position'
                     \<and> finalize_position_snapshot position' = finalize_position_snapshot position"
proof -
  from assms(1) have distinct: "distinct_snapshots (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  from system_step_finalize_position[OF assms(5,3) distinct]
  show ?thesis
  proof (elim disjE)
    assume "\<exists>position'. system_finalize sys' = Some position'
                        \<and> finalize_position_snapshot position' = finalize_position_snapshot position"
    then show ?thesis .
  next
    assume "system_finalize sys' = None \<and> finalize_position_emitting position"
    with assms(2,3) have "finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)"
      by (auto simp: link_finalize_slot_def)
    with step_entry_snapshots[OF assms(4,7,5)] show ?thesis by blast
  next
    assume "system_finalize sys' = None
            \<and> finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys')"
    with assms(7) show ?thesis by blast
  next
    assume "system_finalize sys' = None \<and> system_takeover sys sys'"
    with assms(6) show ?thesis by blast
  qed
qed

lemma finalizer_step_new_snapshot_blob:
  assumes "finalizer_guarantee local shared" and "finalizer_step local shared event local' shared'"
    and "finalize_store shared' blob_name \<noteq> finalize_store shared blob_name"
    and "blob_derived_snapshot blob_name = Some snapshot_id"
  shows "\<exists>position. local = Some position
                    \<and> finalize_position_snapshot position = snapshot_id
                    \<and> (blob_name = Snapshot_info_blob snapshot_id
                       \<or> blob_name = Global_metadata_blob snapshot_id)"
  using assms(2) unfolding finalizer_step_def
proof (elim disjE conjE exE)
  assume "finalize_read_existing_data local shared local' shared'"
  with assms(3) show ?thesis
    by (auto simp: finalize_read_existing_data_def dest!: read_blob_store split: if_splits option.splits)
next
  assume write_step: "finalize_write_metadata_blob local shared local' shared'"
  from write_step obtain snapshot results expected existing metas outstanding written response repository_store' where
    position: "local = Some (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 outstanding)"
    and member: "written \<in> outstanding"
    and written: "(Write_succeeded, repository_store') \<in> write_blob
                                                             False
                                                             written
                                                             (metadata_blob_content written)
                                                             (finalize_store shared)"
    and "finalize_store shared' = repository_store'"
    unfolding finalize_write_metadata_blob_def by auto
  from assms(1) position have "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas"
    by (auto simp: finalizer_guarantee_def)
  with member have in_metadata: "written \<in> snapshot_metadata_blobs snapshot metas" by blast
  from write_blob_overwrite[OF written] \<open>finalize_store shared' = repository_store'\<close> assms(3)
  have "blob_name = written" by (auto split: if_splits)
  with in_metadata assms(4) position show ?thesis
    by (auto simp: snapshot_metadata_blobs_def)
next
  fix snapshot expected request_results
  assume "finalize_start snapshot expected request_results local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_start_def)
next
  fix new_data expected
  assume "finalize_send_write_index_gen new_data expected local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_send_write_index_gen_def)
next
  fix new_generation
  assume "finalize_receive_published new_generation local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_receive_published_def)
next
  fix cleanup_list
  assume "finalize_emit_cleanup_list cleanup_list local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_emit_cleanup_list_def)
qed

lemma finalizer_fault_step_new_snapshot_blob:
  assumes "finalizer_guarantee local shared"
    and "finalizer_fault_step local shared event local' shared'"
    and "finalize_store shared' blob_name \<noteq> finalize_store shared blob_name"
    and "blob_derived_snapshot blob_name = Some snapshot_id"
  shows "\<exists>position. local = Some position
                    \<and> finalize_position_snapshot position = snapshot_id
                    \<and> (blob_name = Snapshot_info_blob snapshot_id
                       \<or> blob_name = Global_metadata_blob snapshot_id)"
  using assms(2) unfolding finalizer_fault_step_def
proof (elim disjE conjE exE)
  assume "finalizer_step local shared event local' shared'"
  then show ?thesis using finalizer_step_new_snapshot_blob[OF assms(1) _ assms(3,4)] by blast
next
  fix snapshot
  assume "finalize_write_metadata_blob_failed local shared local' shared'"
  then obtain snapshot results expected existing metas outstanding written repository_store' where
    position: "local = Some (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 outstanding)"
    and member: "written \<in> outstanding"
    and failed: "(Write_failed, repository_store') \<in> write_blob_overwriting
                                                         False
                                                         written
                                                         (metadata_blob_content written)
                                                         (finalize_store shared)"
    and shared': "shared' = shared\<lparr>
      finalize_store := repository_store',
      overwrote_blob := (overwrote_blob shared
                         \<or> metadata_overwritten (finalize_store shared) written)
    \<rparr>"
    unfolding finalize_write_metadata_blob_failed_def by blast
  from assms(1) position have "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas"
    by (auto simp: finalizer_guarantee_def)
  with member have in_metadata: "written \<in> snapshot_metadata_blobs snapshot metas" by blast
  from write_blob_overwriting_cases[OF failed] shared' assms(3)
  have "blob_name = written" by (auto simp: write_blob_effect_def split: if_splits)
  with in_metadata assms(4) position show ?thesis
    by (auto simp: snapshot_metadata_blobs_def)
next
  assume "finalize_receive_publish_failed local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_receive_publish_failed_def)
qed

lemma store_new_blob:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "system_store (system_common sys) blob_name = None"
    and "system_store (system_common sys') blob_name \<noteq> None"
    and "blob_derived_snapshot blob_name = Some snapshot_id"
  shows "(\<exists>index shard operation. system_shard sys (index, shard) = Some operation
                                  \<and> shard_position_target operation = (snapshot_id, index, shard)
                                  \<and> blob_name = Shard_snapshot_blob index shard snapshot_id)
         \<or> (\<exists>position. system_finalize sys = Some position
                       \<and> finalize_position_snapshot position = snapshot_id
                       \<and> (blob_name = Snapshot_info_blob snapshot_id
                          \<or> blob_name = Global_metadata_blob snapshot_id))"
proof -
  from system_step_store(2)[OF assms(1,2)] assms(3,4)
  have
    "new_blob_written participants (system_common sys) (system_common sys') blob_name" by blast
  with assms(5) have kind: "(Shard_component \<in> participants \<and> blob_shard blob_name \<noteq> None)
                            \<or> (Finalize_component \<in> participants \<and> is_metadata_blob blob_name)"
    by (cases blob_name) (auto simp: new_blob_written_def)
  from assms(1) have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    and finalize_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from kind show ?thesis
  proof
    assume "Shard_component \<in> participants \<and> blob_shard blob_name \<noteq> None"
    then have shard_in: "Shard_component \<in> participants" by simp
    from assms(2) shard_in show ?thesis
    proof (cases rule: system_step.cases)
      case (shard_alone shard_after shared_after)
      from shard_alone have step: "shard_snapshotter_step
                                       (system_shard sys)
                                       (shard_view (system_common sys))
                                       None
                                       shard_after
                                       shared_after"
        and eq: "sys' = sys\<lparr>
          system_shard  := shard_after,
          system_common := shard_inject shared_after (system_common sys)
        \<rparr>"
        by blast+
      from assms(3,4) eq have "shard_store shared_after blob_name \<noteq> shard_store (shard_view (system_common sys)) blob_name"
        by (auto simp: shard_inject_def shard_view_def)
      from shard_step_new_snapshot_blob[OF step this assms(5)]
      show ?thesis by auto
    next
      case (shard_result result shard_after shared_after sip_after)
      from shard_result have step: "shard_snapshotter_step
                                        (system_shard sys)
                                        (shard_view (system_common sys))
                                        (Some result)
                                        shard_after
                                        shared_after"
        and eq: "sys' = sys\<lparr>
          system_sip    := sip_after,
          system_shard  := shard_after,
          system_common := shard_inject shared_after (system_common sys)
        \<rparr>"
        by blast+
      from assms(3,4) eq have "shard_store shared_after blob_name \<noteq> shard_store (shard_view (system_common sys)) blob_name"
        by (auto simp: shard_inject_def shard_view_def)
      from shard_step_new_snapshot_blob[OF step this assms(5)]
      show ?thesis by auto
    qed auto
  next
    assume "Finalize_component \<in> participants \<and> is_metadata_blob blob_name"
    then have fin_in: "Finalize_component \<in> participants" by simp
    from assms(2) fin_in show ?thesis
    proof (cases rule: system_step.cases)
      case (finalize_alone finalize_after shared_after)
      from finalize_alone have step: "finalizer_step
                                          (system_finalize sys)
                                          (finalize_view (system_common sys))
                                          None
                                          finalize_after
                                          shared_after"
        and eq: "sys' = sys\<lparr>
          system_finalize := finalize_after,
          system_common   := finalize_inject shared_after (system_common sys)
        \<rparr>"
        by blast+
      from assms(3,4) eq have "finalize_store shared_after blob_name
            \<noteq> finalize_store (finalize_view (system_common sys)) blob_name"
        by (auto simp: finalize_inject_def finalize_view_def)
      from finalizer_step_new_snapshot_blob[OF finalize_g step this assms(5)]
      show ?thesis by auto
    next
      case (finalize_write_failed failed_id finalize_after shared_after sip_after)
      from finalize_write_failed have step: "finalizer_fault_step
                                                 (system_finalize sys)
                                                 (finalize_view (system_common sys))
                                                 (Some (Finalize_failure_reported failed_id))
                                                 finalize_after
                                                 shared_after"
        and eq: "sys' = sys\<lparr>
          system_finalize := finalize_after,
          system_sip      := sip_after,
          system_orphans  := system_orphans sys \<union> failed_finalize_orphans (system_finalize sys),
          system_handed   := system_handed sys \<union> failed_finalize_handed (system_sip sys) failed_id,
          system_common   := finalize_inject shared_after (system_common sys)
        \<rparr>"
        by blast+
      from assms(3,4) eq have "finalize_store shared_after blob_name
            \<noteq> finalize_store (finalize_view (system_common sys)) blob_name"
        by (auto simp: finalize_inject_def finalize_view_def)
      from finalizer_fault_step_new_snapshot_blob[OF finalize_g step this assms(5)]
      show ?thesis by auto
    next
      case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
      from root_publish_finalize have step: "root_protocol_step
                                                 (system_root sys)
                                                 (root_view (system_common sys))
                                                 (Some (Root_answered (Published new_generation)))
                                                 root_after
                                                 shared_after"
        and eq: "sys' = sys\<lparr>
          system_root     := root_after,
          system_finalize := finalize_after,
          system_sip      := sip_after,
          system_common   := root_inject shared_after (system_common sys)
        \<rparr>"
        by blast+
      from root_step_store[OF step] assms(3,4,5) eq
      show ?thesis
        by (cases blob_name) (auto simp: root_inject_def root_view_def split: if_splits)
    qed (use assms(3,4) in auto)
  qed
qed

lemma shard_record_snapshot_status:
  assumes "shard_guarantee records shared" and "records key = Some operation"
    and "shard_position_target operation = (snapshot_id, index, shard)"
  shows "\<exists>previous. Init_shard_snapshot_status snapshot_id index shard previous \<in> shard_snapshot_statuses shared"
proof -
  from shard_guarantee_sound[OF assms(1,2)] have "shard_position_ok shared operation"
    by (simp add: shard_record_sound_def)
  with assms(3) show ?thesis
    by (cases operation) (auto simp: shard_assigned_def)
qed

end
