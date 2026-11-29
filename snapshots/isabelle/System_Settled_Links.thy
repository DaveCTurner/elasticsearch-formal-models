theory System_Settled_Links
  imports System_Dropping_Containers
begin

section \<open>A settled shard of an entry never starts again\<close>

text \<open>
  A shard key that an entry does not hold, or holds as @{text Shard_success}, never becomes
  @{text Shard_queued} or @{text Shard_init} while the entry is in the list: only a queued shard
  is started, and a success is at most rewritten to a later generation.
\<close>

definition shard_settled :: "shard_status option \<Rightarrow> bool"
  where "shard_settled status =
    (case status of None \<Rightarrow> True | Some (Snapshots_In_Progress.Shard_success _) \<Rightarrow> True | Some _ \<Rightarrow> False)"

definition entry_settled :: "snapshot_entry \<Rightarrow> snapshot_entry \<Rightarrow> bool"
  where "entry_settled entry entry' =
    (snapshot entry' = snapshot entry
     \<and> (\<forall>key. shard_settled (shards entry key) \<longrightarrow> shard_settled (shards entry' key)))"

lemma entry_settled_refl: "entry_settled entry entry"
  by (simp add: entry_settled_def)

lemma entry_settled_in: "entry \<in> set entries_list \<Longrightarrow> \<exists>other \<in> set entries_list. entry_settled other entry"
  by (auto intro: bexI[of _ entry] simp: entry_settled_refl)

lemma hand_over_shard_settled:
  "entry' \<in> set (hand_over_shard key shard_generation entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_settled entry entry'"
proof (induct entries_list)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "shards first key = Some Snapshots_In_Progress.Shard_queued")
    case True
    with Cons.prems show ?thesis
      by (auto simp: entry_settled_def shard_settled_def split: if_splits)
  next
    case False
    with Cons.prems have "entry' = first \<or> entry' \<in> set (hand_over_shard key shard_generation rest)"
      by simp
    then show ?thesis
    proof
      assume "entry' = first"
      then show ?thesis by (auto intro: bexI[of _ first] simp: entry_settled_refl)
    next
      assume "entry' \<in> set (hand_over_shard key shard_generation rest)"
      from Cons.hyps[OF this] show ?thesis by auto
    qed
  qed
qed

lemma start_queued_shards_settled:
  "entry' \<in> set (start_queued_shards start_generation started entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_settled entry entry'"
proof (induct entries_list arbitrary: started)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  from Cons.prems have "entry' = first\<lparr>shards := \<lambda>key. if shards first key = Some Snapshots_In_Progress.Shard_queued
                                                          \<and> key \<notin> started
                                  then Some (Snapshots_In_Progress.Shard_init (start_generation key)) else shards first key\<rparr>
                        \<or> entry' \<in> set (start_queued_shards
                                            start_generation
                                            (started \<union> {key. shards first key = Some Snapshots_In_Progress.Shard_queued
                                                        \<and> key \<notin> started})
                                            rest)"
    by (auto simp: Let_def)
  then show ?case
  proof
    assume "entry' = first\<lparr>shards := \<lambda>key. if shards first key = Some Snapshots_In_Progress.Shard_queued
                                              \<and> key \<notin> started
                                  then Some (Snapshots_In_Progress.Shard_init (start_generation key)) else shards first key\<rparr>"
    then show ?thesis
      by (auto simp: entry_settled_def shard_settled_def intro!: bexI[of _ first])
  next
    assume "entry' \<in> set (start_queued_shards
                              start_generation
                              (started \<union> {key. shards first key = Some Snapshots_In_Progress.Shard_queued
                                          \<and> key \<notin> started})
                              rest)"
    from Cons.hyps[OF this] show ?thesis by auto
  qed
qed

lemma rebase_entries_settled:
  "entry' \<in> set (rebase_entries old_gen new_gen entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_settled entry entry'"
  by (auto simp: rebase_entries_def entry_settled_def split: if_splits)

lemma rewrite_generations_settled: "entry_settled entry (rewrite_generations finished entry)"
proof -
  have "\<And>key. shard_settled (shards entry key) \<Longrightarrow> shard_settled (shards (rewrite_generations finished entry) key)"
    by (auto simp: rewrite_generations_def shard_settled_def split: option.splits shard_status.splits)
  then show ?thesis by (simp add: entry_settled_def rewrite_generations_def)
qed

lemma entry_settled_trans: "entry_settled a b \<Longrightarrow> entry_settled b c \<Longrightarrow> entry_settled a c"
  by (simp add: entry_settled_def)

lemma sip_step_entries_settled:
  assumes "sip_step state event state'" and "entry' \<in> set (entries state')"
  shows "(\<exists>entry \<in> set (entries state). entry_settled entry entry')
         \<or> (\<exists>snapshot_id keys. event = Some (Create_snapshot snapshot_id keys)
                               \<and> snapshot entry' = snapshot_id)"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id keys)
  with assms(2) show ?thesis by (auto dest: entry_settled_in split: if_splits)
next
  case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
  with assms(2) have "entry' \<in> set before
                      \<or> entry' \<in> set (hand_over_shard (index, shard) generation after)
                      \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Snapshots_In_Progress.Shard_success generation)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with update_shard_snapshot_status show ?thesis by (auto dest: entry_settled_in)
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) generation after)"
    from hand_over_shard_settled[OF this] update_shard_snapshot_status
    show ?thesis by auto
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Snapshots_In_Progress.Shard_success generation)\<rparr>"
    with update_shard_snapshot_status show ?thesis
      by (auto simp: entry_settled_def shard_settled_def intro!: bexI[of _ entry])
  qed
next
  case (finalize_snapshot_done snapshot_id generation before entry after)
  with assms(2) have rebased: "entry' \<in> set (rebase_entries
                                                 (safe_generation state)
                                                 generation
                                                 (map (rewrite_generations entry) before @ after))"
    by (auto simp: finalize_snapshot_state_def Let_def)
  from rebase_entries_settled[OF rebased] obtain mid where
    mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" "entry_settled mid entry'" by blast
  from mid(1) have "(\<exists>old \<in> set before. mid = rewrite_generations entry old) \<or> mid \<in> set after" by auto
  then show ?thesis
  proof
    assume "\<exists>old \<in> set before. mid = rewrite_generations entry old"
    then obtain old where "old \<in> set before" "mid = rewrite_generations entry old" by blast
    with mid(2) finalize_snapshot_done rewrite_generations_settled[of old entry]
    show ?thesis
      by (auto intro: entry_settled_trans)
  next
    assume "mid \<in> set after"
    with mid(2) finalize_snapshot_done show ?thesis by auto
  qed
next
  case (finish_delete_snapshots generation new_shard_generations before deletion after)
  with assms(2) have "entry' \<in> set (rebase_entries
                                        (safe_generation state)
                                        generation
                                        (start_queued_shards
                                             (inflight_generation new_shard_generations (entries state))
                                             {}
                                             (entries state)))"
    by (auto simp: finish_delete_state_def Let_def)
  from rebase_entries_settled[OF this] obtain mid where
    "mid \<in> set (start_queued_shards
                    (inflight_generation new_shard_generations (entries state))
                    {}
                    (entries state))"
    "entry_settled mid entry'" by blast
  from start_queued_shards_settled[OF this(1)] this(2)
  show ?thesis
    by (auto intro: entry_settled_trans)
qed (use assms(2) in \<open>auto intro: bexI[of _ entry'] simp: entry_settled_refl\<close>)


section \<open>A published shard blob has its marker, or its shard has reported\<close>

text \<open>
  A shard snapshot blob in the store names a shard whose marker is still published, or whose
  entry (every entry of the snapshot) no longer has the shard to do: the shard reported, which
  removed the marker. So a marker published now (for a shard that is still to do) finds no blob.
\<close>

definition link_shard_blobs :: "system \<Rightarrow> bool"
  where "link_shard_blobs sys =
    (\<forall>snapshot_id index shard.
       system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_id) \<noteq> None
       \<longrightarrow> (\<exists>previous. Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys))
         \<or> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
              \<longrightarrow> shard_settled (shards entry (index, shard))))"

lemma link_shard_blobs_initial:
  assumes "system_initial sys"
  shows "link_shard_blobs sys"
proof -
  from assms have "system_store (system_common sys) = Map.empty"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_shard_blobs_def)
qed

lemma shard_step_none_markers:
  assumes "shard_snapshotter_step records shared None records' shared'"
  shows "shard_markers shared' = shard_markers shared"
  using assms
  by (auto simp: shard_snapshotter_step_def start_shard_snapshot_def read_shard_generation_blob_def
      write_generation_blob_def upload_data_blob_def write_shard_level_snapshot_blob_def)

lemma sip_step_receive_settled:
  assumes "sip_step
               state
               (Some (Receive_shard_result (Shard_snapshot_result snapshot_id index shard outcome)))
               state'"
    and "distinct_snapshots state" and "entry' \<in> set (entries state')"
    and "snapshot entry' = snapshot_id"
  shows "shard_settled (shards entry' (index, shard))"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (update_shard_snapshot_status generation before entry after previous)
  from assms(2) update_shard_snapshot_status
  have distinct: "distinct (map snapshot (before @ entry # after))"
    by (simp add: distinct_snapshots_def)
  from assms(3) update_shard_snapshot_status
  have "entry' \<in> set before
        \<or> entry' \<in> set (hand_over_shard (index, shard) generation after)
        \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Snapshots_In_Progress.Shard_success generation)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with assms(4) update_shard_snapshot_status show ?thesis by auto
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) generation after)"
    from hand_over_shard_settled[OF this] obtain other where
      "other \<in> set after" "entry_settled other entry'" by blast
    with assms(4) distinct update_shard_snapshot_status
    show ?thesis by (auto simp: entry_settled_def)
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Snapshots_In_Progress.Shard_success generation)\<rparr>"
    then show ?thesis by (simp add: shard_settled_def)
  qed
qed

lemma system_step_marker_lost:
  assumes "system_step participants sys sys'" and "system_guarantee sys"
    and "Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys)"
    and "Init_marker snapshot_id index shard previous \<notin> system_markers (system_common sys')"
  shows "\<exists>new. sip_step
                   (system_sip sys)
                   (Some (Receive_shard_result (Shard_snapshot_result
                                                    snapshot_id
                                                    index
                                                    shard
                                                    (Shard_snapshot_success (Shard_generation new)))))
                   (system_sip sys')
               \<and> system_store (system_common sys') = system_store (system_common sys)"
proof (cases "Shard_component \<in> participants")
  case False
  from system_step_markers[OF assms(1) False] assms(3,4) marker_published_adds(1)
  show ?thesis by blast
next
  case True
  from assms(1) True show ?thesis
  proof (cases rule: system_step.cases)
    case (shard_alone shard_after shared_after)
    then have step: "shard_snapshotter_step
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
    from shard_step_none_markers[OF step] assms(3,4) eq
    show ?thesis
      by (auto simp: shard_inject_def shard_view_def)
  next
    case (shard_result result shard_after shared_after sip_after)
    then have step: "shard_snapshotter_step
                         (system_shard sys)
                         (shard_view (system_common sys))
                         (Some result)
                         shard_after
                         shared_after"
      and sip: "sip_step (system_sip sys) (Some (Receive_shard_result result)) sip_after"
      and eq: "sys' = sys\<lparr>
        system_sip    := sip_after,
        system_shard  := shard_after,
        system_common := (shard_inject shared_after (system_common sys))\<lparr>
          system_results := record_shard_result result (system_results (system_common sys))\<rparr>
      \<rparr>"
      by blast+
    from step obtain snapshot index' shard' new where
      result: "result = Shard_snapshot_result
                            snapshot
                            index'
                            shard'
                            (Shard_snapshot_success (Shard_generation new))"
      and report: "report_shard_result
                       snapshot
                       index'
                       shard'
                       new
                       (system_shard sys)
                       (shard_view (system_common sys))
                       shard_after
                       shared_after"
      by (auto simp: shard_snapshotter_step_def)
    from report have shared_eq: "shared_after = (shard_view (system_common sys))\<lparr>shard_markers :=
        {marker \<in> shard_markers (shard_view (system_common sys)). marker_target marker \<noteq> (snapshot, index', shard')}\<rparr>"
      by (simp add: report_shard_result_def)
    from assms(3,4) eq shared_eq have target: "(snapshot_id, index, shard) = (snapshot, index', shard')"
      by (auto simp: shard_inject_def shard_view_def)
    with result sip eq shared_eq show ?thesis
      by (auto simp: shard_inject_def shard_view_def)
  qed auto
qed

lemma link_shard_blobs_step:
  assumes "system_guarantee sys" and "link_store sys" and "link_shard_blobs sys"
    and "system_step participants sys sys'"
  shows "link_shard_blobs sys'"
proof -
  from assms(1) have distinct: "distinct_snapshots (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  show ?thesis
    unfolding link_shard_blobs_def
  proof (intro allI impI)
    fix snapshot_id index shard
    assume present': "system_store (system_common sys') (Shard_snapshot_blob index shard snapshot_id) \<noteq> None"
    show "(\<exists>previous. Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys'))
          \<or> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
               \<longrightarrow> shard_settled (shards entry (index, shard)))"
    proof (cases "system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_id) = None")
      case none: True
      from store_new_blob[OF assms(1,4) none present']
      obtain operation where
        operation: "system_shard sys (index, shard) = Some operation"
        "shard_position_target operation = (snapshot_id, index, shard)"
        by auto
      from assms(1) have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from shard_record_marker[OF shard_g operation]
      obtain previous where
        marker: "Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys)"
        by (auto simp: shard_view_def)
      have "Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys')"
      proof (rule ccontr)
        assume lost: "\<not> ?thesis"
        from system_step_marker_lost[OF assms(4,1) marker lost] none present'
        show False by simp
      qed
      then show ?thesis by blast
    next
      case False
      then have store_before: "system_store (system_common sys) (Shard_snapshot_blob
                                                                     index
                                                                     shard
                                                                     snapshot_id) \<noteq> None"
        by simp
    from system_step_store(1)[OF assms(1,4)] store_before present'
    have store_same: "system_store (system_common sys') (Shard_snapshot_blob index shard snapshot_id)
                        = system_store (system_common sys) (Shard_snapshot_blob
                                                                index
                                                                shard
                                                                snapshot_id)"
      by auto
    from assms(3) store_before have old: "(\<exists>previous. Init_marker snapshot_id index shard previous
                                           \<in> system_markers (system_common sys))
                                          \<or> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                               \<longrightarrow> shard_settled (shards entry (index, shard)))"
      by (simp add: link_shard_blobs_def)
    from assms(2) store_before have created: "snapshot_id \<in> system_created sys"
      by (simp add: link_store_def)
    show ?thesis
    proof (cases "\<exists>previous. Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys)")
      case True
      then obtain previous where marker: "Init_marker snapshot_id index shard previous
                                           \<in> system_markers (system_common sys)" by blast
      show ?thesis
      proof (cases "Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys')")
        case True
        then show ?thesis by blast
      next
        case False
        from system_step_marker_lost[OF assms(4,1) marker False]
        obtain new where
          sip: "sip_step
                    (system_sip sys)
                    (Some (Receive_shard_result (Shard_snapshot_result
                                                     snapshot_id
                                                     index
                                                     shard
                                                     (Shard_snapshot_success (Shard_generation new)))))
                    (system_sip sys')" by blast
        from sip_step_receive_settled[OF sip distinct]
        show ?thesis by blast
      qed
    next
      case False
      with old have settled: "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                \<longrightarrow> shard_settled (shards entry (index, shard))" by blast
      from system_step_sip_events[OF assms(4)] show ?thesis
      proof
        assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
        with settled show ?thesis by simp
      next
        assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                        \<and> system_created sys' = system_created sys \<union> event_snapshots event
                        \<and> event_snapshots event \<inter> system_created sys = {}
                        \<and> (\<forall>snapshot_id expected. event = Some (Send_finalize_request (Finalize_start snapshot_id expected))
                             \<longrightarrow> Finalize_component \<in> participants)
                        \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                              (Finalize_done snapshot_id published))
                             \<longrightarrow> Finalize_component \<in> participants)
                        \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                             \<longrightarrow> Delete_component \<in> participants)
                        \<and> (\<forall>published reported_shards. event = Some (Receive_delete_done published reported_shards)
                             \<longrightarrow> Delete_component \<in> participants)"
        then obtain event where sip: "sip_step (system_sip sys) event (system_sip sys')"
          and fresh: "event_snapshots event \<inter> system_created sys = {}" by blast
        have "\<forall>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot_id
                \<longrightarrow> shard_settled (shards entry' (index, shard))"
        proof (intro ballI impI)
          fix entry'
          assume member: "entry' \<in> set (entries (system_sip sys'))" and named: "snapshot entry' = snapshot_id"
          from sip_step_entries_settled[OF sip member]
          show "shard_settled (shards entry' (index, shard))"
          proof
            assume "\<exists>entry \<in> set (entries (system_sip sys)). entry_settled entry entry'"
            then obtain entry where "entry \<in> set (entries (system_sip sys))" "entry_settled entry entry'" by blast
            with named settled show ?thesis by (auto simp: entry_settled_def)
          next
            assume "\<exists>snapshot_id' keys. event = Some (Create_snapshot snapshot_id' keys)
                                        \<and> snapshot entry' = snapshot_id'"
            with named fresh created show ?thesis by (auto simp: event_snapshots_def)
          qed
        qed
        then show ?thesis by blast
      qed
    qed
    qed
  qed
qed


subsection \<open>The live set\<close>

text \<open>
  The conjunction of the clauses and the links that every reachable state satisfies. The links of the
  containers (the containers a removal or a delete still has to drop are outside the live indices
  and minted) and of the restores come last.
\<close>

definition live_set :: "system \<Rightarrow> bool"
  where "live_set sys =
    (live_used_uuids sys
     \<and> live_fresh_snapshots sys
     \<and> dropping_containers sys
     \<and> live_root_blobs sys
     \<and> live_publications sys
     \<and> snapshot_links sys
     \<and> live_delete_listed sys
     \<and> container_links sys
     \<and> link_records_active sys
     \<and> live_minted sys
     \<and> link_store_minted sys
     \<and> link_runs_minted sys
     \<and> link_restores sys
     \<and> link_delete_targets sys
     \<and> link_old_data sys
     \<and> link_restore_rows sys
     \<and> link_shard_blobs sys)"

lemma live_set_initial:
  assumes "system_initial sys"
  shows "live_set sys"
proof -
  from assms have "removal_records (system_removal sys) = Map.empty"
    by (simp add: system_initial_def system_removal.removal_initial_def)
  then show ?thesis
    by (simp add: live_set_def live_used_uuids_def live_fresh_snapshots_def
        live_root_blobs_def snapshot_links_initial[OF assms] live_delete_listed_initial[OF assms]
        live_publications_initial[OF assms] container_links_initial[OF assms]
        dropping_containers_initial[OF assms] link_records_active_initial[OF assms]
        live_minted_initial[OF assms] link_store_minted_initial[OF assms]
        link_runs_minted_initial[OF assms] link_restores_initial[OF assms]
        link_delete_targets_initial[OF assms] link_old_data_initial[OF assms]
        link_restore_rows_initial[OF assms] link_shard_blobs_initial[OF assms])
qed


end
