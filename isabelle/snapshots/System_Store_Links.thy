theory System_Store_Links
  imports System_Snapshot_Status_Links
begin

section \<open>The blobs named after a snapshot belong to a minted snapshot\<close>

text \<open>
  The blobs of the store named after a snapshot belong to a minted snapshot (link_store), the entries name minted index ids (link_entries_minted), and the links together (snapshot_links) with their step lemma.
\<close>

text \<open>
  A shard-level snapshot blob belongs to a snapshot whose entry has the shard started, and the
  metadata blobs to a snapshot whose entry the finalize holds for as long as an entry has it.
\<close>

text \<open>
  An entry that is completed with no delete executing: the snapshot waits for its finalization,
  and no delete can start while it does (a delete starts only when no entry writes to the
  repository).
\<close>

definition pending_entry :: "sip_state \<Rightarrow> snapshot_id \<Rightarrow> bool"
  where "pending_entry state snapshot_id \<longleftrightarrow>
    (\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id \<and> completed entry)
    \<and> \<not> executing_deletion (deletions state)"

lemma pending_entry_finalize_state:
  assumes "distinct (map snapshot (before @ finished # after))"
    and "entry \<in> set (before @ finished # after)" and "snapshot entry = snapshot_id"
    and "completed entry" and "\<not> executing_deletion (deletions state)"
    and "snapshot_id \<in> snapshot ` set (entries (finalize_snapshot_state
                                                    state
                                                    before
                                                    finished
                                                    after
                                                    new_generation))"
  shows "pending_entry (finalize_snapshot_state state before finished after new_generation) snapshot_id"
proof -
  let ?remaining = "map (rewrite_generations finished) before @ after"
  have snapshot_same: "\<And>other. snapshot (rewrite_generations finished other) = snapshot other"
    by (simp add: rewrite_generations_def)
  have snapshots: "snapshot ` set ?remaining = snapshot ` set (before @ after)"
    by (simp add: image_Un image_image snapshot_same)
  have rebase_snapshots: "\<And>entry_list. snapshot ` set (rebase_entries
                                                           (safe_generation state)
                                                           new_generation
                                                           entry_list)
                                       =
                                        snapshot ` set entry_list"
    using map_snapshot_rebase_entries[of "safe_generation state" new_generation] by (metis list.set_map)
  from assms(6) have "snapshot_id \<in> snapshot ` set ?remaining"
    by (simp add: finalize_snapshot_state_def Let_def rebase_snapshots)
  with snapshots have other: "snapshot_id \<in> snapshot ` set (before @ after)" by simp
  from assms(1) have "snapshot finished \<notin> snapshot ` set (before @ after)"
    by (auto simp: distinct_map)
  with other assms(3) have entry_kept: "entry \<in> set (before @ after)" using assms(2) by auto
  have kept: "\<exists>kept \<in> set ?remaining. snapshot kept = snapshot_id \<and> completed kept"
  proof (cases "entry \<in> set before")
    case True
    then have "rewrite_generations finished entry \<in> set ?remaining" by simp
    moreover have "completed (rewrite_generations finished entry)"
      using assms(4) rewrite_generations_completed by blast
    ultimately show ?thesis using assms(3) snapshot_same
      by (intro bexI[of _ "rewrite_generations finished entry"]) auto
  next
    case False
    with entry_kept assms(3,4) show ?thesis by auto
  qed
  then obtain kept where kept_member: "kept \<in> set ?remaining" and kept_named: "snapshot kept = snapshot_id"
    and kept_done: "completed kept" by blast
  from rebase_entries_member[OF kept_member, of "safe_generation state" new_generation] obtain rebased
    where "rebased \<in> set (rebase_entries (safe_generation state) new_generation ?remaining)"
      "snapshot rebased = snapshot kept" "shards rebased = shards kept" by blast
  with kept_named kept_done have rebased: "rebased \<in> set (rebase_entries (safe_generation state) new_generation ?remaining)
                                           \<and> snapshot rebased = snapshot_id
                                           \<and> completed rebased"
    by (auto simp: completed_def)
  have writing: "writing_to_repository kept" using kept_done by (simp add: writing_to_repository_def)
  have "\<not> executing_deletion (start_ready_deletions ?remaining (deletions state))"
    using start_ready_executing[of ?remaining "deletions state"] assms(5) writing kept_member by blast
  with rebased show ?thesis
    by (auto simp: pending_entry_def finalize_snapshot_state_def Let_def executing_rebase_deletions)
qed

lemma pending_entry_step:
  assumes "distinct_snapshots state" and "pending_entry state snapshot_id"
    and "sip_step state event state'" and "snapshot_id \<in> snapshot ` set (entries state')"
  shows "pending_entry state' snapshot_id"
proof -
  from assms(2) obtain entry where member: "entry \<in> set (entries state)"
    and named: "snapshot entry = snapshot_id" and entry_done: "completed entry"
    and idle: "\<not> executing_deletion (deletions state)"
    unfolding pending_entry_def by blast
  from assms(1) have distinct: "distinct (map snapshot (entries state))"
    by (simp add: distinct_snapshots_def)
  have writing: "writing_to_repository entry" using entry_done by (simp add: writing_to_repository_def)
  have no_start: "\<And>entry_list deletion_list. entry \<in> set entry_list
      \<Longrightarrow> \<not> executing_deletion deletion_list
      \<Longrightarrow> \<not> executing_deletion (start_ready_deletions entry_list deletion_list)"
    using start_ready_executing writing by blast
  from assms(3) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot new_snapshot source keys)
    with member named entry_done idle show ?thesis by (auto simp: pending_entry_def)
  next
    case (update_shard_snapshot_status new_snapshot index shard generation before entry' after previous)
    have "entry \<noteq> entry'"
      using update_shard_snapshot_status entry_done completed_not_init by blast
    with member update_shard_snapshot_status have "entry \<in> set before \<or> entry \<in> set after" by auto
    then have "entry \<in> set (entries state')"
      using update_shard_snapshot_status hand_over_keeps_completed entry_done by auto
    with named entry_done idle update_shard_snapshot_status
    show ?thesis by (auto simp: pending_entry_def)
  next
    case (update_shard_snapshot_failed new_snapshot index shard before entry' after previous)
    have "entry \<noteq> entry'"
      using update_shard_snapshot_failed entry_done completed_not_init by blast
    with member update_shard_snapshot_failed have "entry \<in> set before \<or> entry \<in> set after" by auto
    then have "entry \<in> set (entries state')"
      using update_shard_snapshot_failed hand_over_keeps_completed entry_done by auto
    with named entry_done idle update_shard_snapshot_failed
    show ?thesis by (auto simp: pending_entry_def)
  next
    case (mark_shard_missing before entry' after index shard)
    have "entry \<noteq> entry'" using mark_shard_missing entry_done completed_not_queued by blast
    with member mark_shard_missing have "entry \<in> set before \<or> entry \<in> set after" by auto
    with named entry_done idle mark_shard_missing show ?thesis by (auto simp: pending_entry_def)
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    from abort_entries_completed[OF entry_done member]
    have "entry \<in> set (abort_entries targets (entries state))" .
    moreover from delete_snapshots_add_to_waiting idle
    have "\<not> executing_deletion (deletions state')"
      by (auto simp: executing_deletion_def)
    ultimately show ?thesis using named entry_done delete_snapshots_add_to_waiting
      by (auto simp: pending_entry_def)
  next
    case (delete_snapshots_new_entry targets)
    from abort_entries_completed[OF entry_done member]
    have kept: "entry \<in> set (abort_entries targets (entries state))" .
    with writing have "\<not> (\<forall>other \<in> set (abort_entries targets (entries state)). \<not> writing_to_repository other)"
      by blast
    with delete_snapshots_new_entry idle kept named entry_done
    show ?thesis
      by (auto simp: pending_entry_def executing_deletion_def)
  next
    case (delete_snapshots_aborted_only targets)
    from abort_entries_completed[OF entry_done member]
    have "entry \<in> set (abort_entries targets (entries state))" .
    with delete_snapshots_aborted_only idle named entry_done
    show ?thesis by (auto simp: pending_entry_def)
  next
    case (delete_snapshots_covered targets)
    with assms(2) show ?thesis by simp
  next
    case (begin_delete_snapshots deletion)
    with idle show ?thesis by (auto simp: executing_deletion_def)
  next
    case (begin_finalize_snapshot before entry' after)
    with assms(2) show ?thesis by (simp add: pending_entry_def)
  next
    case end_repository_data_write_task
    with assms(2) show ?thesis by (simp add: pending_entry_def)
  next
    case (finalize_snapshot_done other_snapshot generation before finished after)
    from finalize_snapshot_done have shape: "entries state = before @ finished # after" by blast
    from distinct member shape have dist: "distinct (map snapshot (before @ finished # after))"
      and mem: "entry \<in> set (before @ finished # after)" by simp_all
    have in_new: "snapshot_id \<in> snapshot ` set (entries
        (finalize_snapshot_state state before finished after generation))"
      using assms(4) finalize_snapshot_done by simp
    from pending_entry_finalize_state[OF dist mem named entry_done idle in_new]
    show ?thesis using finalize_snapshot_done by simp
  next
    case (publish_delete_snapshots generation new_shard_generations)
    with idle show ?thesis by simp
  next
    case (finish_delete_snapshots generation before deletion after)
    with idle show ?thesis by (auto simp: executing_deletion_def)
  next
    case (finalize_snapshot_failed other_snapshot expected before finished after)
    from finalize_snapshot_failed have shape: "entries state = before @ finished # after" by blast
    from distinct member shape have dist: "distinct (map snapshot (before @ finished # after))"
      and mem: "entry \<in> set (before @ finished # after)" by simp_all
    have in_new: "snapshot_id \<in> snapshot ` set (entries
        (finalize_snapshot_state state before finished after (safe_generation state)))"
      using assms(4) finalize_snapshot_failed by simp
    from pending_entry_finalize_state[OF dist mem named entry_done idle in_new]
    show ?thesis using finalize_snapshot_failed by simp
  next
    case (finish_delete_failed expected before deletion after)
    with idle show ?thesis by (auto simp: executing_deletion_def)
  next
    case (resolve_safe_generation generation)
    from rebase_entries_member[OF member, of "safe_generation state" generation] obtain rebased
      where "rebased \<in> set (rebase_entries (safe_generation state) generation (entries state))"
        "snapshot rebased = snapshot entry" "shards rebased = shards entry" by blast
    with named entry_done idle resolve_safe_generation
    show ?thesis
      by (auto simp: pending_entry_def completed_def executing_rebase_deletions)
  next
    case start_repository_cleanup
    with member show ?thesis by simp
  next
    case (finish_repository_cleanup generation expected)
    with assms(2) show ?thesis by (simp add: pending_entry_def)
  next
    case (start_restore restore_snapshot)
    with assms(2) show ?thesis by (simp add: pending_entry_def)
  next
    case (finish_restore restore_snapshot)
    with assms(2) show ?thesis by (simp add: pending_entry_def)
  qed
qed

text \<open>
  The metadata blobs of a snapshot with an entry are held by the finalize of the snapshot, or are
  orphans: the finalize that wrote them was dropped by a change of master, the entry stays completed
  with no delete executing, and the new master's finalize will write the blobs again.
\<close>

definition orphans_held :: "system \<Rightarrow> snapshot_id \<Rightarrow> bool"
  where "orphans_held sys snapshot_id \<longleftrightarrow>
    (\<forall>blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}.
       system_store (system_common sys) blob_name \<noteq> None \<longrightarrow> blob_name \<in> system_orphans sys)
    \<and> pending_entry (system_sip sys) snapshot_id"

definition metadata_held :: "system \<Rightarrow> snapshot_id \<Rightarrow> bool"
  where "metadata_held sys snapshot_id \<longleftrightarrow>
    (\<exists>position. system_finalize sys = Some position
                \<and> finalize_position_snapshot position = snapshot_id)
    \<or> orphans_held sys snapshot_id"

definition link_store :: "system \<Rightarrow> bool"
  where "link_store sys =
    ((\<forall>snapshot_id.
        (system_store (system_common sys) (Snapshot_info_blob snapshot_id) \<noteq> None
         \<or> system_store (system_common sys) (Global_metadata_blob snapshot_id) \<noteq> None)
        \<longrightarrow> snapshot_id \<in> system_created sys
          \<and> (snapshot_id \<in> entry_snapshots (system_sip sys) \<longrightarrow> metadata_held sys snapshot_id))
     \<and> (\<forall>index shard snapshot_id.
          system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_id) \<noteq> None
          \<longrightarrow> snapshot_id \<in> system_created sys
            \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                 \<longrightarrow> nonqueued entry (index, shard))))"

lemma link_store_initial:
  assumes "system_initial sys"
  shows "link_store sys"
proof -
  from assms have "system_store (system_common sys) = Map.empty"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_store_def)
qed

lemma system_step_orphans_grow:
  assumes "system_step participants sys sys'"
  shows "system_orphans sys \<subseteq> system_orphans sys'"
  using assms by (cases rule: system_step.cases) auto

lemma link_store_metadata_step:
  assumes "system_guarantee sys" and "link_finalize_created sys" and "link_finalize_slot sys"
    and "link_store sys" and "system_step participants sys sys'"
    and "snapshot_id \<in> system_created sys"
    and "system_store (system_common sys') (Snapshot_info_blob snapshot_id) \<noteq> None
         \<or> system_store (system_common sys') (Global_metadata_blob snapshot_id) \<noteq> None"
  shows "snapshot_id \<in> entry_snapshots (system_sip sys') \<longrightarrow> metadata_held sys' snapshot_id"
proof (cases "system_restart sys sys'")
  case True
  then show ?thesis by (simp add: entry_snapshots_def)
next
  case False
  then have not_restart: "\<not> system_restart sys sys'" by simp
  show ?thesis
  proof (cases "system_takeover sys sys'")
  case True
  show ?thesis
  proof
    assume held: "snapshot_id \<in> entry_snapshots (system_sip sys')"
    from True have same_store: "system_store (system_common sys') = system_store (system_common sys)"
      and same_orphans: "system_orphans sys \<subseteq> system_orphans sys'"
      and kept: "takeover_finalize_blobs (system_finalize sys) \<subseteq> system_orphans sys'"
      and sip_after: "system_sip sys' = (system_sip sys)\<lparr>write_task := Write_idle\<rparr>"
      by (auto simp: takeover_orphans_def)
    have pending_same: "pending_entry (system_sip sys') snapshot_id = pending_entry (system_sip sys) snapshot_id"
      by (simp add: sip_after pending_entry_def)
    from sip_after held have in_entries: "snapshot_id \<in> entry_snapshots (system_sip sys)"
      by (simp add: entry_snapshots_def)
    from assms(4) assms(7) same_store in_entries have old: "metadata_held sys snapshot_id"
      unfolding link_store_def by auto
    from old show "metadata_held sys' snapshot_id"
    proof (unfold metadata_held_def, elim disjE exE conjE)
      fix position
      assume position: "system_finalize sys = Some position"
        and snap: "finalize_position_snapshot position = snapshot_id"
      from position snap have "{Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}
                 \<subseteq> takeover_finalize_blobs (system_finalize sys)"
        by (simp add: takeover_finalize_blobs_def)
      with kept have orphaned: "\<forall>blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}.
          system_store (system_common sys') blob_name \<noteq> None \<longrightarrow> blob_name \<in> system_orphans sys'"
        by blast
      from assms(3) position have slot: "if finalize_position_emitting position
          then finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)
          else \<exists>expected. write_task (system_sip sys)
                        = Write_finalizing (finalize_position_snapshot position) expected"
        by (simp add: link_finalize_slot_def)
      from slot snap in_entries obtain expected where
        finalizing: "write_task (system_sip sys) = Write_finalizing snapshot_id expected"
        by (cases "finalize_position_emitting position") auto
      from assms(1) have exclusion: "exclusion (system_sip sys)"
        by (simp add: system_guarantee_def sip_guarantee_def)
      from exclusion finalizing obtain entry where "entry \<in> set (entries (system_sip sys))"
        and "snapshot entry = snapshot_id" and "completed entry"
        by (auto simp: exclusion_def write_slot_exclusion_def)
      moreover from exclusion finalizing have "\<not> executing_deletion (deletions (system_sip sys))"
        by (auto simp: exclusion_def delete_excludes_work_def)
      ultimately have "pending_entry (system_sip sys) snapshot_id"
        unfolding pending_entry_def by blast
      then have "pending_entry (system_sip sys') snapshot_id" by (simp add: pending_same)
      with orphaned show "(\<exists>position. system_finalize sys' = Some position
                                      \<and> finalize_position_snapshot position = snapshot_id)
                          \<or> orphans_held sys' snapshot_id"
        by (auto simp: orphans_held_def)
    next
      assume "orphans_held sys snapshot_id"
      then have orphans: "\<And>blob_name. blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}
          \<Longrightarrow> system_store (system_common sys) blob_name \<noteq> None
          \<Longrightarrow> blob_name \<in> system_orphans sys"
        and pending: "pending_entry (system_sip sys) snapshot_id" by (auto simp: orphans_held_def)
      have "\<forall>blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}.
                          system_store (system_common sys') blob_name \<noteq> None
                          \<longrightarrow> blob_name \<in> system_orphans sys'"
      proof (intro ballI impI)
        fix blob_name
        assume member: "blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}"
          and "system_store (system_common sys') blob_name \<noteq> None"
        with same_store have "system_store (system_common sys) blob_name \<noteq> None" by simp
        from orphans[OF member this] same_orphans show "blob_name \<in> system_orphans sys'" by blast
      qed
      with pending pending_same
      show "(\<exists>position. system_finalize sys' = Some position
                        \<and> finalize_position_snapshot position = snapshot_id)
            \<or> orphans_held sys' snapshot_id"
        by (auto simp: orphans_held_def)
    qed
  qed
next
  case False
  then have not_takeover: "\<not> system_takeover sys sys'" by simp
  show ?thesis
  proof
    assume held: "snapshot_id \<in> entry_snapshots (system_sip sys')"
    from step_entry_snapshots[OF assms(6) held assms(5)]
    have in_entries: "snapshot_id \<in> entry_snapshots (system_sip sys)" .
    show "metadata_held sys' snapshot_id"
    proof (cases "\<exists>blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}.
        system_store (system_common sys) blob_name = None
        \<and> system_store (system_common sys') blob_name \<noteq> None")
      case True
      then obtain blob_name where named: "blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}"
        and absent: "system_store (system_common sys) blob_name = None"
        and present: "system_store (system_common sys') blob_name \<noteq> None" by blast
      have derived: "blob_derived_snapshot blob_name = Some snapshot_id" using named by auto
      from store_new_blob[OF assms(1,5) absent present derived] named
      obtain position where position: "system_finalize sys = Some position"
        and snap: "finalize_position_snapshot position = snapshot_id" by auto
      from finalize_holds_after[OF assms(1,3) position _ assms(5) not_takeover] assms(6) snap held
      show ?thesis unfolding metadata_held_def by auto
    next
      case False
      then have no_new: "\<forall>blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}.
          system_store (system_common sys') blob_name \<noteq> None
          \<longrightarrow> system_store (system_common sys) blob_name \<noteq> None" by auto
      with assms(7) have present_old: "system_store (system_common sys) (Snapshot_info_blob snapshot_id) \<noteq> None
                                       \<or> system_store (system_common sys) (Global_metadata_blob snapshot_id) \<noteq> None" by blast
      from assms(4) present_old in_entries have old: "metadata_held sys snapshot_id"
        unfolding link_store_def by blast
      from system_step_orphans_grow[OF assms(5)] have grow: "system_orphans sys \<subseteq> system_orphans sys'" .
      from old show ?thesis
      proof (unfold metadata_held_def, elim disjE exE conjE)
        fix position
        assume position: "system_finalize sys = Some position"
          and snap: "finalize_position_snapshot position = snapshot_id"
        from finalize_holds_after[OF assms(1,3) position _ assms(5) not_takeover] assms(6) snap held
        show "(\<exists>position. system_finalize sys' = Some position
                          \<and> finalize_position_snapshot position = snapshot_id)
              \<or> orphans_held sys' snapshot_id"
          by auto
      next
        assume orphans: "orphans_held sys snapshot_id"
        then have orphans_old: "\<forall>blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}.
               system_store (system_common sys) blob_name \<noteq> None
               \<longrightarrow> blob_name \<in> system_orphans sys"
          and pending: "pending_entry (system_sip sys) snapshot_id" by (auto simp: orphans_held_def)
        have events: "system_sip sys' = system_sip sys
                      \<or> system_takeover sys sys'
                      \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys'))"
          using system_step_sip_events[OF assms(5)] not_restart by (elim disjE) blast+
        have pending_after: "pending_entry (system_sip sys') snapshot_id"
          using events
        proof (elim disjE)
          assume "system_sip sys' = system_sip sys"
          with pending show ?thesis by simp
        next
          assume "system_takeover sys sys'"
          with not_takeover show ?thesis by simp
        next
          assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')"
          then obtain event where sip_event: "sip_step (system_sip sys) event (system_sip sys')" by blast
          from assms(1) have distinct: "distinct_snapshots (system_sip sys)"
            by (simp add: system_guarantee_def sip_guarantee_def)
          from held have in_new: "snapshot_id \<in> snapshot ` set (entries (system_sip sys'))"
            by (simp add: entry_snapshots_def)
          from pending_entry_step[OF distinct pending sip_event in_new]
          show "pending_entry (system_sip sys') snapshot_id" .
        qed
        with orphans_old no_new grow show "(\<exists>position. system_finalize sys' = Some position
                                                       \<and> finalize_position_snapshot position = snapshot_id)
                                           \<or> orphans_held sys' snapshot_id"
          by (auto simp: orphans_held_def)
      qed
    qed
  qed
  qed
qed

lemma link_store_step:
  assumes "system_guarantee sys" and "live_entries_created sys" and "link_finalize_created sys"
    and "link_finalize_slot sys" and "link_snapshot_statuses sys" and "link_store sys"
    and "system_step participants sys sys'"
  shows "link_store sys'"
proof -
  from system_step_sip_events[OF assms(7)] have grows: "system_created sys \<subseteq> system_created sys'"
    by auto
  have created_old: "\<And>snapshot_id.
      system_store (system_common sys') (Snapshot_info_blob snapshot_id) \<noteq> None
      \<or> system_store (system_common sys') (Global_metadata_blob snapshot_id) \<noteq> None
      \<Longrightarrow> snapshot_id \<in> system_created sys"
  proof -
    fix snapshot_id
    assume present: "system_store (system_common sys') (Snapshot_info_blob snapshot_id) \<noteq> None
                     \<or> system_store (system_common sys') (Global_metadata_blob snapshot_id) \<noteq> None"
    show "snapshot_id \<in> system_created sys"
    proof (cases "\<exists>blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}.
        system_store (system_common sys) blob_name = None
        \<and> system_store (system_common sys') blob_name \<noteq> None")
      case True
      then obtain blob_name where named: "blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}"
        and absent: "system_store (system_common sys) blob_name = None"
        and present': "system_store (system_common sys') blob_name \<noteq> None" by blast
      have derived: "blob_derived_snapshot blob_name = Some snapshot_id" using named by auto
      from store_new_blob[OF assms(1,7) absent present' derived] named
      obtain position where position: "system_finalize sys = Some position"
        and snap: "finalize_position_snapshot position = snapshot_id" by auto
      from assms(3) position snap show ?thesis by (auto simp: link_finalize_created_def)
    next
      case False
      then have "system_store (system_common sys) (Snapshot_info_blob snapshot_id) \<noteq> None
                 \<or> system_store (system_common sys) (Global_metadata_blob snapshot_id) \<noteq> None"
        using present False by auto
      with assms(6) show ?thesis unfolding link_store_def by blast
    qed
  qed
  show ?thesis
    unfolding link_store_def
  proof (rule conjI)
    show "\<forall>snapshot_id.
        (system_store (system_common sys') (Snapshot_info_blob snapshot_id) \<noteq> None
         \<or> system_store (system_common sys') (Global_metadata_blob snapshot_id) \<noteq> None)
        \<longrightarrow> snapshot_id \<in> system_created sys'
          \<and> (snapshot_id \<in> entry_snapshots (system_sip sys') \<longrightarrow> metadata_held sys' snapshot_id)"
    proof (intro allI impI)
      fix snapshot_id
      assume present: "system_store (system_common sys') (Snapshot_info_blob snapshot_id) \<noteq> None
                       \<or> system_store (system_common sys') (Global_metadata_blob snapshot_id) \<noteq> None"
      from created_old[OF present] grows have "snapshot_id \<in> system_created sys'" by blast
      moreover from link_store_metadata_step[OF assms(1,3,4,6,7) created_old[OF present] present]
      have "snapshot_id \<in> entry_snapshots (system_sip sys') \<longrightarrow> metadata_held sys' snapshot_id" .
      ultimately show "snapshot_id \<in> system_created sys'
                       \<and> (snapshot_id \<in> entry_snapshots (system_sip sys') \<longrightarrow> metadata_held sys' snapshot_id)" by blast
    qed
  next
    show "\<forall>index shard snapshot_id.
          system_store (system_common sys') (Shard_snapshot_blob index shard snapshot_id) \<noteq> None
          \<longrightarrow> snapshot_id \<in> system_created sys'
            \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
                 \<longrightarrow> nonqueued entry (index, shard))"
    proof (intro allI impI)
    fix index shard snapshot_id
    assume present: "system_store (system_common sys') (Shard_snapshot_blob index shard snapshot_id) \<noteq> None"
    have derived: "blob_derived_snapshot (Shard_snapshot_blob index shard snapshot_id) = Some snapshot_id"
      by simp
    have facts: "snapshot_id \<in> system_created sys
                 \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                      \<longrightarrow> nonqueued entry (index, shard))"
    proof (cases "system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_id) = None")
      case True
      from store_new_blob[OF assms(1,7) True present derived]
      obtain index' shard' operation where
        in_flight: "system_shard sys (index', shard') = Some operation"
        and target: "shard_position_target operation = (snapshot_id, index', shard')"
        and "Shard_snapshot_blob index shard snapshot_id
             = Shard_snapshot_blob index' shard' snapshot_id"
        by auto
      then have same_key: "index' = index" "shard' = shard" by simp_all
      from assms(1) have "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from shard_record_snapshot_status[OF this in_flight target] same_key
      obtain previous where
        "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)"
        by (auto simp: shard_view_def)
      with assms(5) show ?thesis by (auto simp: link_snapshot_statuses_def)
    next
      case False
      with assms(6) show ?thesis unfolding link_store_def by blast
    qed
    from facts have created: "snapshot_id \<in> system_created sys"
      and started: "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                       \<longrightarrow> nonqueued entry (index, shard)" by blast+
    from step_entries_started[OF created started assms(7)]
    show
      "snapshot_id \<in> system_created sys'
       \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
            \<longrightarrow> nonqueued entry (index, shard))"
      by blast
  qed
  qed
qed

lemma sip_step_entry_indices:
  assumes "sip_step state event state'"
  shows "entry_indices state' \<subseteq> entry_indices state \<union> event_indices event"
proof
  fix index
  assume "index \<in> entry_indices state'"
  then obtain entry' shard where member: "entry' \<in> set (entries state')"
    and named: "shards entry' (index, shard) \<noteq> None" by (auto simp: entry_indices_def)
  from sip_step_entries_grow[OF assms member] show "index \<in> entry_indices state \<union> event_indices event"
  proof
    assume "\<exists>entry \<in> set (entries state). entry_grows entry entry'"
    then obtain entry where old_member: "entry \<in> set (entries state)" and grows: "entry_grows entry entry'"
      by blast
    from grows have dom: "\<forall>key. shards entry' key \<noteq> None \<longrightarrow> shards entry key \<noteq> None"
      by (simp add: entry_grows_def)
    from dom named have "shards entry (index, shard) \<noteq> None" by blast
    with old_member show ?thesis unfolding entry_indices_def by blast
  next
    assume "\<exists>snapshot_id source keys. event = Some (Create_snapshot snapshot_id source keys)
                                      \<and> snapshot entry' = snapshot_id
                                      \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys)"
    then obtain snapshot_id source keys where event: "event = Some (Create_snapshot
                                                                        snapshot_id
                                                                        source
                                                                        keys)"
      and keyed: "\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys" by blast
    from keyed named have "(index, shard) \<in> keys" by blast
    then have "index \<in> fst ` keys" by (auto intro: image_eqI[of index fst "(index, shard)"])
    with event show ?thesis by (simp add: event_indices_def)
  qed
qed

subsection \<open>The entries name minted index ids\<close>

definition link_entries_minted :: "system \<Rightarrow> bool"
  where "link_entries_minted sys = (entry_indices (system_sip sys) \<subseteq> system_minted_indices sys)"

lemma link_entries_minted_initial:
  assumes "system_initial sys"
  shows "link_entries_minted sys"
  using assms
  by (simp add: link_entries_minted_def entry_indices_def system_initial_def sip_initial_def initial_sip_state_def)

lemma system_step_minted:
  assumes "system_step participants sys sys'"
  shows "(system_sip sys' = system_sip sys \<and> system_minted_indices sys' = system_minted_indices sys)
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> system_minted_indices sys' = system_minted_indices sys \<union> event_indices event)
         \<or> ((system_takeover sys sys' \<or> system_restart sys sys')
            \<and> system_minted_indices sys' = system_minted_indices sys)"
  using assms
  by (cases rule: system_step.cases) (auto simp: event_indices_def)

lemma link_entries_minted_step:
  assumes "link_entries_minted sys" and "system_step participants sys sys'"
  shows "link_entries_minted sys'"
  using system_step_minted[OF assms(2)]
proof (elim disjE)
  assume "system_sip sys' = system_sip sys \<and> system_minted_indices sys' = system_minted_indices sys"
  with assms(1) show ?thesis by (simp add: link_entries_minted_def)
next
  assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                  \<and> system_minted_indices sys' = system_minted_indices sys \<union> event_indices event"
  then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
    and minted: "system_minted_indices sys' = system_minted_indices sys \<union> event_indices event" by blast
  from sip_step_entry_indices[OF step] assms(1) minted
  show ?thesis
    by (auto simp: link_entries_minted_def)
next
  assume "(system_takeover sys sys' \<or> system_restart sys sys')
          \<and> system_minted_indices sys' = system_minted_indices sys"
  then have kept: "system_minted_indices sys' = system_minted_indices sys"
    and either_change: "system_takeover sys sys' \<or> system_restart sys sys'" by blast+
  from either_change show ?thesis
  proof
    assume "system_takeover sys sys'"
    with assms(1) kept show ?thesis by (simp add: link_entries_minted_def entry_indices_def)
  next
    assume "system_restart sys sys'"
    then show ?thesis by (simp add: link_entries_minted_def entry_indices_def)
  qed
qed

subsection \<open>The links together\<close>

definition snapshot_links :: "system \<Rightarrow> bool"
  where "snapshot_links sys =
    (live_entries_created sys
     \<and> link_finalize_created sys
     \<and> link_finalize_slot sys
     \<and> link_delete_slot sys
     \<and> link_snapshot_statuses sys
     \<and> link_store sys
     \<and> link_entries_minted sys)"

lemma snapshot_links_initial:
  assumes "system_initial sys"
  shows "snapshot_links sys"
  using assms
  by (simp add: snapshot_links_def live_entries_created_initial link_finalize_created_initial
      link_slots_initial link_snapshot_statuses_initial link_store_initial link_entries_minted_initial)

lemma snapshot_links_step:
  assumes "system_guarantee sys" and "snapshot_links sys" and "system_step participants sys sys'"
  shows "snapshot_links sys'"
proof -
  from assms(2) have created: "live_entries_created sys" and finalize_created: "link_finalize_created sys"
    and finalize_slot: "link_finalize_slot sys" and delete_slot: "link_delete_slot sys"
    and statuses: "link_snapshot_statuses sys" and store: "link_store sys" and minted: "link_entries_minted sys"
    by (simp_all add: snapshot_links_def)
  from live_entries_created_step[OF created assms(3)] link_finalize_created_step[OF created finalize_created assms(3)]
    link_finalize_slot_step[OF assms(1) finalize_created finalize_slot assms(3)]
    link_delete_slot_step[OF delete_slot assms(3)] link_snapshot_statuses_step[OF assms(1) created statuses assms(3)]
    link_store_step[OF assms(1) created finalize_created finalize_slot statuses store assms(3)]
    link_entries_minted_step[OF minted assms(3)]
  show ?thesis by (simp add: snapshot_links_def)
qed

end
