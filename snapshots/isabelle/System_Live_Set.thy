theory System_Live_Set
  imports System_Snapshot_Links
begin

section \<open>The live set: what a removal list or a dropped container holds is unreachable\<close>

text \<open>
  Three of the obligations of the removal tails say that the blobs on a removal list and the blobs
  of a container still to be dropped never become protected, and that nothing is written into such a
  container. A blob is reachable when the data, an entry, a marker or the state of an operation in
  flight reaches it. An unreachable blob becomes reachable again only through an operation that mints
  an identifier equal to the one in its name, and each kind of identifier is minted at most once
  (A3: snapshot ids, blob UUIDs). An index id is minted when a create resolves an index name that
  has no live id in the safe data, which includes a name whose id a running delete is about to drop;
  a create that reuses a live id only follows an id that is already reachable, and the guard A11 is
  the condition that a create reuses only an id that stays live. So what a removal can still remove
  stays unreachable. That is a fact
  about the whole system, so it is stated as an invariant over system states, the live set. It is a
  conjunction of named clauses, each a property of a removal record against the other components'
  state.

  \<^item> @{text live_used_uuids} (L1a): the UUIDs in a list are UUIDs that have been minted.
  \<^item> @{text live_fresh_snapshots} (L1b): the snapshot ids from which a listed name is derived
    (@{text "snap-<uuid>.dat"}, @{text "meta-<uuid>.dat"}, the shard-level snapshot blob) are ids that
    a create has minted and that no entry of the master holds, so no later operation mints an id
    equal to one in a listed name and nothing makes a listed name reachable again.
  \<^item> @{text live_containers} (L3): no entry, shard snapshot, finalize or delete names an index
    whose container a removal still has to drop (A11 for the creates).
  \<^item> @{text live_root_blobs} (L4): the root generation blobs on a list are below the safe
    generation, and generations only grow.
  \<^item> @{text live_publications}: a finalize or delete about to emit its list has published a
    generation that the master has already taken as its safe generation. It links a list in
    flight to the master so that L4 is preserved when the list is received.
  \<^item> @{text snapshot_links}: the links from the master's entries and markers to the shard snapshots
    in flight, the finalize, the delete and the store (@{text System_Snapshot_Links}): the entries name
    minted snapshot ids, a marker names an entry whose shard has started, and a blob named after a
    snapshot belongs to a minted snapshot, as the finalize or the shard snapshot of that snapshot.

  The clause that links the master's entries and markers to the store (L2) is not part of this
  definition yet.
\<close>

subsection \<open>The names the other components hold\<close>

text \<open>The blobs a removal record has to remove, or may have: its list and what it has left.\<close>

definition removal_record_blobs :: "removal_record \<Rightarrow> blob_name set"
  where "removal_record_blobs record = removal_list_blobs record \<union> removal_blobs_left record"

text \<open>The indices of the shards of the entries of the master.\<close>

text \<open>The indices of the shard snapshots of the data node.\<close>

definition shard_record_indices :: "shard_records \<Rightarrow> index_id set"
  where "shard_record_indices records = {index. \<exists>shard. records (index, shard) \<noteq> None}"

text \<open>
  The indices the finalize in flight writes metadata for, or has put in its new data: the indices
  of its shard results until it has read the existing data, then also those of the existing data and of
  its metadata (the indices of the results), and of the new data once built until it has reported. Once it has
  reported, the finalize only hands its list over: it writes nothing and protects nothing, so it names
  no index (a delete that runs while the list is still to be handed over may drop an index that its
  new data named).
\<close>

definition finalize_indices :: "finalize_local \<Rightarrow> index_id set"
  where "finalize_indices position =
    (case position of
       None \<Rightarrow> {}
     | Some (Read_existing_data snapshot_id results position_generation) \<Rightarrow>
         {index. \<exists>shard. results (index, shard) \<noteq> None}
     | Some (Write_snapshot_metadata snapshot_id results position_generation existing metas written) \<Rightarrow>
         {index. \<exists>shard. results (index, shard) \<noteq> None} \<union> {index. metas index \<noteq> None}
         \<union> data_indices existing
     | Some (Finalizer_Contract.Await_publication snapshot_id position_generation existing new_data) \<Rightarrow>
         data_indices new_data
     | Some (Report_finalized snapshot_id position_generation existing new_data published written) \<Rightarrow>
         data_indices new_data
     | Some (Emit_cleanup_list
                 snapshot_id
                 position_generation
                 existing
                 new_data
                 published
                 cleanup_list) \<Rightarrow>
         {})"

text \<open>
  The indices of the data a delete in flight reads and writes: its old data once it has it, and its
  new data once it has built it, until it has reported. After the report it only hands its list over.
\<close>

definition delete_indices :: "delete_local \<Rightarrow> index_id set"
  where "delete_indices position =
    (case position of
       None \<Rightarrow> {}
     | Some (List_root_blobs targets expected) \<Rightarrow> {}
     | Some (Read_old_data targets expected root_blobs) \<Rightarrow> {}
     | Some (List_index_containers targets expected root_blobs old) \<Rightarrow> data_indices old
     | Some (Rewrite_shards run rewrite_map) \<Rightarrow> data_indices (run_old run)
     | Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) \<Rightarrow>
         data_indices (run_old run) \<union> data_indices new_data
     | Some (Report_deleted run rewrite_map new_data published removals) \<Rightarrow>
         data_indices (run_old run) \<union> data_indices new_data
     | Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> {})"

subsection \<open>The clauses\<close>

definition live_used_uuids :: "system \<Rightarrow> bool"
  where "live_used_uuids sys =
    (\<forall>record \<in> ran (removal_records (system_removal sys)).
       \<forall>blob_name \<in> removal_record_blobs record.
         \<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids (system_common sys))"

definition live_fresh_snapshots :: "system \<Rightarrow> bool"
  where "live_fresh_snapshots sys =
    (\<forall>record \<in> ran (removal_records (system_removal sys)).
       \<forall>blob_name \<in> removal_record_blobs record.
         \<forall>snapshot_id. blob_derived_snapshot blob_name = Some snapshot_id
           \<longrightarrow> snapshot_id \<in> system_created sys \<and> snapshot_id \<notin> entry_snapshots (system_sip sys))"

definition live_containers :: "system \<Rightarrow> bool"
  where "live_containers sys =
    (\<forall>record \<in> ran (removal_records (system_removal sys)).
       \<forall>index \<in> removal_containers_left record.
         index \<notin> entry_indices (system_sip sys)
         \<and> index \<notin> shard_record_indices (system_shard sys)
         \<and> index \<notin> finalize_indices (system_finalize sys)
         \<and> index \<notin> delete_indices (system_delete sys))"

definition live_root_blobs :: "system \<Rightarrow> bool"
  where "live_root_blobs sys =
    (\<forall>record \<in> ran (removal_records (system_removal sys)).
       \<forall>root_generation. Index_generation_blob root_generation \<in> removal_record_blobs record
         \<longrightarrow> root_generation < safe_generation (system_sip sys))"

subsection \<open>The master's safe generation only grows\<close>

text \<open>
  The write in the slot of the master expects the safe generation (SIP-G5), so a commit that reports
  a generation above the expected one raises the safe generation. The cleanup of the repository
  reports the generation it expected, which is the safe one (the rule @{text sip_alone}).
\<close>

lemma sip_guarantee_write_task:
  assumes "sip_guarantee state shared"
  shows "write_task state = Write_finalizing snapshot_id expected \<Longrightarrow> expected = safe_generation state"
    and "write_task state = Write_deleting expected \<Longrightarrow> expected = safe_generation state"
  using assms
  by (auto simp: sip_guarantee_def exclusion_def write_slot_exclusion_def)

lemma sip_step_safe_generation:
  assumes "sip_guarantee state ()" and "sip_step state event state'"
    and "\<And>reported. event = Some (Cleanup_done reported) \<Longrightarrow> reported = safe_generation state"
  shows "safe_generation state \<le> safe_generation state'
         \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response (Finalize_done snapshot_id published))
              \<longrightarrow> safe_generation state' = published)
         \<and> (\<forall>published reported_shards. event = Some (Receive_delete_done published reported_shards)
              \<longrightarrow> safe_generation state' = published)"
  using assms(2)
proof (cases rule: sip_step.cases)
  case (finalize_snapshot_done snapshot_id published before entry after)
  with sip_guarantee_write_task[OF assms(1)] show ?thesis
    by (auto simp: finalize_snapshot_state_def Let_def)
next
  case (finish_delete_snapshots published new_shard_generations before deletion after)
  with sip_guarantee_write_task[OF assms(1)] show ?thesis
    by (auto simp: finish_delete_state_def Let_def)
next
  case (finish_repository_cleanup published expected)
  with assms(3) show ?thesis by auto
qed auto

lemma sip_step_finalize_response:
  assumes "sip_guarantee state ()"
    and "sip_step
             state
             (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
             state'"
  shows "safe_generation state' = published"
  using sip_step_safe_generation[OF assms(1,2)] by simp

lemma sip_step_delete_done:
  assumes "sip_guarantee state ()"
    and "sip_step state (Some (Receive_delete_done published reported_shards)) state'"
  shows "safe_generation state' = published"
  using sip_step_safe_generation[OF assms(1,2)] by simp

lemma system_step_safe_generation:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
  shows "safe_generation (system_sip sys) \<le> safe_generation (system_sip sys')"
proof (cases "Sip_component \<in> participants")
  case False
  with assms(2) show ?thesis using system_step_frame_locals by auto
next
  case True
  from assms(1) have guarantee: "sip_guarantee (system_sip sys) ()"
    by (simp add: system_guarantee_def)
  from assms(2) True show ?thesis
    by (cases rule: system_step.cases)
       (auto simp: sip_local_event_def dest: sip_step_safe_generation[OF guarantee])
qed

subsection \<open>The link from a list in flight to the master's safe generation\<close>

text \<open>
  A finalize or a delete that is about to emit its list has published a generation that the master
  has already taken as its safe generation: the report to the master comes first. So the roots
  below the published generation, which its list may name, are below the safe generation.
\<close>

definition live_publications :: "system \<Rightarrow> bool"
  where "live_publications sys =
    ((\<forall>snapshot_id expected existing new_data published cleanup_list.
        system_finalize sys = Some (Emit_cleanup_list
                                        snapshot_id
                                        expected
                                        existing
                                        new_data
                                        published
                                        cleanup_list)
        \<longrightarrow> published \<le> safe_generation (system_sip sys))
     \<and> (\<forall>run rewrite_map new_data published removals.
          system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)
          \<longrightarrow> published \<le> safe_generation (system_sip sys)))"

lemma live_publications_initial:
  assumes "system_initial sys"
  shows "live_publications sys"
proof -
  from assms have "system_finalize sys = None" and "system_delete sys = None"
    by (simp_all add: system_initial_def finalizer_initial_def delete_initial_def)
  then show ?thesis by (simp add: live_publications_def)
qed

lemma live_publications_step:
  assumes "system_guarantee sys" and "live_publications sys" and "system_step participants sys sys'"
  shows "live_publications sys'"
proof -
  from assms(1,3) have mono: "safe_generation (system_sip sys) \<le> safe_generation (system_sip sys')"
    by (rule system_step_safe_generation)
  from assms(1) have guarantee: "sip_guarantee (system_sip sys) ()"
    by (simp add: system_guarantee_def)
  from assms(2) have finalize_old: "\<And>snapshot_id expected existing new_data published cleanup_list.
      system_finalize sys = Some (Emit_cleanup_list
                                      snapshot_id
                                      expected
                                      existing
                                      new_data
                                      published
                                      cleanup_list)
      \<Longrightarrow> published \<le> safe_generation (system_sip sys)"
    and delete_old: "\<And>run rewrite_map new_data published removals.
      system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)
      \<Longrightarrow> published \<le> safe_generation (system_sip sys)"
    by (auto simp: live_publications_def)
  have finalize_new: "\<And>snapshot_id expected existing new_data published cleanup_list.
      system_finalize sys' = Some (Emit_cleanup_list
                                       snapshot_id
                                       expected
                                       existing
                                       new_data
                                       published
                                       cleanup_list)
      \<Longrightarrow> published \<le> safe_generation (system_sip sys')"
  proof -
    fix snapshot_id expected existing new_data published cleanup_list
    assume emit: "system_finalize sys' = Some (Emit_cleanup_list
                                                   snapshot_id
                                                   expected
                                                   existing
                                                   new_data
                                                   published
                                                   cleanup_list)"
    show "published \<le> safe_generation (system_sip sys')"
    proof (cases "Finalize_component \<in> participants")
      case False
      with assms(3) emit have "system_finalize sys = system_finalize sys'"
        using system_step_frame_locals by auto
      with emit finalize_old mono show ?thesis by simp
    next
      case True
      from assms(3) True emit show ?thesis
      proof (cases rule: system_step.cases)
        case (finalize_report response finalize_after sip_after)
        from finalize_report have fstep: "finalizer_step
                                              (system_finalize sys)
                                              (finalize_view (system_common sys))
                                              (Some (Finalize_reported response))
                                              finalize_after
                                              (finalize_view (system_common sys))"
          and sstep: "sip_step
                          (system_sip sys)
                          (Some (Receive_finalize_response response))
                          sip_after"
          and new: "sys' = sys\<lparr>system_sip := sip_after, system_finalize := finalize_after\<rparr>"
          by blast+
        from emit new have after: "finalize_after = Some (Emit_cleanup_list
                                                              snapshot_id
                                                              expected
                                                              existing
                                                              new_data
                                                              published
                                                              cleanup_list)"
          by simp
        from finalizer_step_emit[OF fstep after]
        have "response = Finalize_done snapshot_id published" by simp
        with sip_step_finalize_response[OF guarantee sstep[unfolded this]] new
        show ?thesis by simp
      qed (auto dest: finalizer_step_emit)
    qed
  qed
  have delete_new: "\<And>run rewrite_map new_data published removals.
      system_delete sys' = Some (Emit_removal_list run rewrite_map new_data published removals)
      \<Longrightarrow> published \<le> safe_generation (system_sip sys')"
  proof -
    fix run rewrite_map new_data published removals
    assume emit: "system_delete sys' = Some (Emit_removal_list
                                                 run
                                                 rewrite_map
                                                 new_data
                                                 published
                                                 removals)"
    show "published \<le> safe_generation (system_sip sys')"
    proof (cases "Delete_component \<in> participants")
      case False
      with assms(3) emit have "system_delete sys = system_delete sys'"
        using system_step_frame_locals by auto
      with emit delete_old mono show ?thesis by simp
    next
      case True
      from assms(3) True emit show ?thesis
      proof (cases rule: system_step.cases)
        case (delete_report reported_generation reported_shards delete_after sip_after)
        from delete_report have dstep: "delete_step
                                            (system_delete sys)
                                            (delete_view (system_common sys))
                                            (Some (Delete_reported (Delete_done
                                                                        reported_generation
                                                                        reported_shards)))
                                            delete_after
                                            (delete_view (system_common sys))"
          and sstep: "sip_step
                          (system_sip sys)
                          (Some (Receive_delete_done
                                     reported_generation
                                     reported_shards))
                          sip_after"
          and new: "sys' = sys\<lparr>system_sip := sip_after, system_delete := delete_after\<rparr>"
          by blast+
        from emit new have after: "delete_after = Some (Emit_removal_list
                                                            run
                                                            rewrite_map
                                                            new_data
                                                            published
                                                            removals)"
          by simp
        from delete_step_emit[OF dstep after]
        have "reported_generation = published" by simp
        with sip_step_delete_done[OF guarantee sstep[unfolded this]] new
        show ?thesis by simp
      qed (auto dest: delete_step_emit)
    qed
  qed
  from finalize_new delete_new show ?thesis by (auto simp: live_publications_def)
qed

subsection \<open>The lists of the records\<close>

text \<open>
  The list of a record is fixed when it is created and the blobs it has left stay within the list and
  its containers, so the root blobs of a record are those of its list. A step of the tails keeps the
  list of every record it leaves, and a receive adds a record with the list it receives.
\<close>

lemma removal_root_in_list:
  assumes "system_removal.removal_guarantee local shared" and "record \<in> ran (removal_records local)"
    and "Index_generation_blob root_generation \<in> removal_record_blobs record"
  shows "Index_generation_blob root_generation \<in> removal_list_blobs record"
proof -
  from assms(2) obtain key where "removal_records local key = Some record" by (auto simp: ran_def)
  with assms(1) have "system_removal.removal_record_within_list record"
    by (simp add: system_removal.removal_guarantee_def system_removal.removal_records_within_lists_def)
  with assms(3) show ?thesis
    by (auto simp: removal_record_blobs_def system_removal.removal_record_within_list_def
        blobs_in_containers_def)
qed

lemma removal_update_lists:
  assumes "records key = Some old" and "removal_list_blobs new = removal_list_blobs old"
    and "record' \<in> ran (records(key \<mapsto> new))"
  shows "\<exists>record \<in> ran records. removal_list_blobs record' = removal_list_blobs record"
proof -
  from assms(3) obtain other where other: "(records(key \<mapsto> new)) other = Some record'"
    by (auto simp: ran_def)
  show ?thesis
  proof (cases "other = key")
    case True
    with other have "record' = new" by simp
    with assms(1,2) show ?thesis by (auto simp: ran_def)
  next
    case False
    with other show ?thesis by (auto simp: ran_def)
  qed
qed

lemma removal_internal_lists:
  assumes "system_removal.removal_step local shared None local' shared'"
    and "record' \<in> ran (removal_records local')"
  shows "\<exists>record \<in> ran (removal_records local). removal_list_blobs record' = removal_list_blobs record"
  using assms(1)
proof (cases rule: system_removal.removal_step_cases)
  case (remove key removed)
  from remove(2) obtain entry
    where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                         (key \<mapsto> entry\<lparr>removal_blobs_left := removal_blobs_left entry - {removed}\<rparr>)\<rparr>"
    by (rule system_removal.removal_remove_blob_effect)
  from assms(2) local' have "record' \<in> ran ((removal_records local)
      (key \<mapsto> entry\<lparr>removal_blobs_left := removal_blobs_left entry - {removed}\<rparr>))" by simp
  from removal_update_lists[OF has_entry _ this] show ?thesis by simp
next
  case (list_container key container)
  then obtain entry found where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                         (key \<mapsto> entry\<lparr>
                           removal_blobs_left      := removal_blobs_left entry \<union> found,
                           removal_containers_left := removal_containers_left entry - {container}
                         \<rparr>)\<rparr>"
    by (auto simp: system_removal.removal_list_container_def)
  from assms(2) local' have "record' \<in> ran ((removal_records local)
      (key \<mapsto> entry\<lparr>
        removal_blobs_left      := removal_blobs_left entry \<union> found,
        removal_containers_left := removal_containers_left entry - {container}
      \<rparr>))" by simp
  from removal_update_lists[OF has_entry _ this] show ?thesis by simp
next
  case (finish key)
  then obtain entry where local': "local' = local\<lparr>removal_records := (removal_records local)(key := None)\<rparr>"
    by (auto simp: system_removal.removal_finish_record_def)
  from assms(2) local' obtain other where "((removal_records local)(key := None)) other = Some record'"
    by (auto simp: ran_def)
  then have "removal_records local other = Some record'" by (auto split: if_splits)
  then show ?thesis by (auto simp: ran_def)
qed auto

lemma removal_create_lists:
  assumes "system_removal.removal_create_record blobs containers local shared local' shared'"
    and "record' \<in> ran (removal_records local')"
  shows "removal_list_blobs record' = blobs
         \<or> (\<exists>record \<in> ran (removal_records local). removal_list_blobs record' = removal_list_blobs record)"
proof -
  from assms(1) obtain key where
    local': "local' = local\<lparr>
      removal_records  := (removal_records local)
          (key \<mapsto> \<lparr>
            removal_list_blobs      = blobs,
            removal_list_containers = containers,
            removal_blobs_left      = blobs,
            removal_containers_left = containers
          \<rparr>),
      removal_received := insert (blobs, containers) (removal_received local)
    \<rparr>"
    by (auto simp: system_removal.removal_create_record_def)
  from assms(2) local' obtain other where
    "((removal_records local)(key \<mapsto> \<lparr>
      removal_list_blobs      = blobs,
      removal_list_containers = containers,
      removal_blobs_left      = blobs,
      removal_containers_left = containers
    \<rparr>)) other = Some record'"
    by (auto simp: ran_def)
  then show ?thesis by (auto simp: ran_def split: if_splits)
qed

subsection \<open>The root blobs of the lists\<close>

text \<open>
  The root blobs that the finalize names are of generations below the one it published, and the
  delete's too: its removals take no root blob from a rewrite and no index metadata blob is a root.
\<close>

lemma delete_removals_root_below:
  assumes "rewrite_blobs_in_shards rewrite_map"
    and "Index_generation_blob root_generation \<in> fst (delete_removals
                                                          run
                                                          rewrite_map
                                                          new_data
                                                          published
                                                          preserved)"
  shows "root_generation < published"
  using assms
  by (auto simp: delete_removals_def stale_root_blobs_def unreferenced_index_metadata_def
      rewrite_blobs_in_shards_def)

lemma live_root_blobs_step:
  assumes "system_guarantee sys" and "live_publications sys" and "live_root_blobs sys"
    and "system_step participants sys sys'"
  shows "live_root_blobs sys'"
proof -
  from assms(1,4) have mono: "safe_generation (system_sip sys) \<le> safe_generation (system_sip sys')"
    by (rule system_step_safe_generation)
  show ?thesis
  proof (cases "Removal_component \<in> participants")
    case False
    with assms(4) have same: "system_removal sys' = system_removal sys"
      using system_step_frame_locals by auto
    show ?thesis
      unfolding live_root_blobs_def
    proof (intro ballI allI impI)
      fix old_record root_generation
      assume "old_record \<in> ran (removal_records (system_removal sys'))"
        and "Index_generation_blob root_generation \<in> removal_record_blobs old_record"
      with same assms(3) mono show "root_generation < safe_generation (system_sip sys')"
        by (fastforce simp: live_root_blobs_def)
    qed
  next
    case True
    from assms(1) have guarantee: "system_removal.removal_guarantee
                                       (system_removal sys)
                                       (removal_shared_of sys)"
      by (simp add: system_guarantee_def)
    from removal_moved[OF assms(4) True guarantee]
    have guarantee': "system_removal.removal_guarantee (system_removal sys') (removal_shared_of sys')" .
    have lists: "\<And>record root_generation. record \<in> ran (removal_records (system_removal sys)) \<Longrightarrow>
        Index_generation_blob root_generation \<in> removal_list_blobs record \<Longrightarrow>
        root_generation < safe_generation (system_sip sys)"
      using assms(3) by (auto simp: live_root_blobs_def removal_record_blobs_def)
    have lists_new: "(\<And>record'. record' \<in> ran (removal_records (system_removal sys')) \<Longrightarrow>
         (\<exists>record \<in> ran (removal_records (system_removal sys)).
            removal_list_blobs record' = removal_list_blobs record)
         \<or> (\<forall>root_generation.
              Index_generation_blob root_generation \<in> removal_list_blobs record'
              \<longrightarrow> root_generation < safe_generation (system_sip sys'))) \<Longrightarrow>
       live_root_blobs sys'"
    proof -
      assume cases: "\<And>record'. record' \<in> ran (removal_records (system_removal sys')) \<Longrightarrow>
         (\<exists>record \<in> ran (removal_records (system_removal sys)).
            removal_list_blobs record' = removal_list_blobs record)
         \<or> (\<forall>root_generation.
              Index_generation_blob root_generation \<in> removal_list_blobs record'
              \<longrightarrow> root_generation < safe_generation (system_sip sys'))"
      show "live_root_blobs sys'"
        unfolding live_root_blobs_def
      proof (intro ballI allI impI)
        fix record' root_generation
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and root: "Index_generation_blob root_generation \<in> removal_record_blobs record'"
        from removal_root_in_list[OF guarantee' in_ran root]
        have listed: "Index_generation_blob root_generation \<in> removal_list_blobs record'" .
        from cases[OF in_ran] show "root_generation < safe_generation (system_sip sys')"
        proof
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)).
                    removal_list_blobs record' = removal_list_blobs record"
          then obtain old_record where "old_record \<in> ran (removal_records (system_removal sys))"
            "removal_list_blobs record' = removal_list_blobs old_record" by blast
          then have "Index_generation_blob root_generation \<in> removal_list_blobs old_record"
            using listed by simp
          from lists[OF \<open>old_record \<in> _\<close> this] mono
          show ?thesis by simp
        next
          assume "\<forall>root_generation. Index_generation_blob root_generation \<in> removal_list_blobs record'
                    \<longrightarrow> root_generation < safe_generation (system_sip sys')"
          with listed show ?thesis by blast
        qed
      qed
    qed
    from assms(4) True show ?thesis
    proof (cases rule: system_step.cases)
      case (removal_alone removal_after shared_after)
      show ?thesis
      proof (rule lists_new)
        fix record'
        assume "record' \<in> ran (removal_records (system_removal sys'))"
        with removal_alone have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_alone have "system_removal.removal_step
                                     (system_removal sys)
                                     (removal_shared_of sys)
                                     None
                                     removal_after
                                     shared_after"
          by blast
        from removal_internal_lists[OF this \<open>record' \<in> ran (removal_records removal_after)\<close>]
        show
          "(\<exists>record \<in> ran (removal_records (system_removal sys)).
              removal_list_blobs record' = removal_list_blobs record)
           \<or> (\<forall>root_generation.
                Index_generation_blob root_generation \<in> removal_list_blobs record'
                \<longrightarrow> root_generation < safe_generation (system_sip sys'))"
          by blast
      qed
    next
      case (finalize_list request finalize_after removal_after)
      from finalize_list have fstep: "finalizer_step
                                          (system_finalize sys)
                                          (finalize_view (system_common sys))
                                          (Some (Cleanup_emitted request))
                                          finalize_after
                                          (finalize_view (system_common sys))"
        and rstep: "system_removal.removal_step
                        (system_removal sys)
                        (removal_shared_of sys)
                        (Some (Finalize_list_received request))
                        removal_after
                        (removal_shared_of sys)"
        and new: "sys' = sys\<lparr>system_finalize := finalize_after, system_removal := removal_after\<rparr>"
        by blast+
      from rstep obtain blobs containers where
        request: "request = Cleanup_list blobs"
        and create: "system_removal.removal_create_record
                         blobs
                         containers
                         (system_removal sys)
                         (removal_shared_of sys)
                         removal_after
                         (removal_shared_of sys)"
        by (cases rule: system_removal.removal_step_cases) auto
      from fstep request obtain snapshot_id expected existing new_data published where
        position: "system_finalize sys = Some (Emit_cleanup_list
                                                   snapshot_id
                                                   expected
                                                   existing
                                                   new_data
                                                   published
                                                   blobs)"
        using finalizer_step_cleanup_emitted by blast
      from assms(1) position have
        "blobs = cleanup_old_metadata_blobs expected published existing new_data"
        by (auto simp: system_guarantee_def finalizer_guarantee_def)
      then have below: "\<And>root_generation. Index_generation_blob root_generation \<in> blobs
                          \<Longrightarrow> root_generation < published"
        using cleanup_old_metadata_blobs_root_below by blast
      from assms(2) position have "published \<le> safe_generation (system_sip sys)"
        by (auto simp: live_publications_def)
      with mono have safe: "published \<le> safe_generation (system_sip sys')" by simp
      show ?thesis
      proof (rule lists_new)
        fix record'
        assume "record' \<in> ran (removal_records (system_removal sys'))"
        with new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_lists[OF create this] show
          "(\<exists>record \<in> ran (removal_records (system_removal sys)).
              removal_list_blobs record' = removal_list_blobs record)
           \<or> (\<forall>root_generation.
                Index_generation_blob root_generation \<in> removal_list_blobs record'
                \<longrightarrow> root_generation < safe_generation (system_sip sys'))"
        proof
          assume "removal_list_blobs record' = blobs"
          then show ?thesis using below safe by (metis less_le_trans)
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)).
                    removal_list_blobs record' = removal_list_blobs record"
          then show ?thesis by blast
        qed
      qed
    next
      case (delete_list request delete_after removal_after)
      from delete_list have dstep: "delete_step
                                        (system_delete sys)
                                        (delete_view (system_common sys))
                                        (Some (Removal_emitted request))
                                        delete_after
                                        (delete_view (system_common sys))"
        and rstep: "system_removal.removal_step
                        (system_removal sys)
                        (removal_shared_of sys)
                        (Some (Delete_list_received request))
                        removal_after
                        (removal_shared_of sys)"
        and new: "sys' = sys\<lparr>system_delete := delete_after, system_removal := removal_after\<rparr>"
        by blast+
      from rstep obtain blobs containers where
        request: "request = Delete_cleanup_list blobs containers"
        and create: "system_removal.removal_create_record
                         blobs
                         containers
                         (system_removal sys)
                         (removal_shared_of sys)
                         removal_after
                         (removal_shared_of sys)"
        by (cases rule: system_removal.removal_step_cases) auto
      from dstep request obtain run rewrite_map new_data published where
        position: "system_delete sys = Some (Emit_removal_list
                                                 run
                                                 rewrite_map
                                                 new_data
                                                 published
                                                 (blobs, containers))"
        using delete_step_removal_emitted by blast
      from assms(1) position obtain preserved where
        removals: "(blobs, containers)
                   = delete_removals run rewrite_map new_data published preserved"
        and in_shards: "rewrite_blobs_in_shards rewrite_map"
        by (auto simp: system_guarantee_def delete_guarantee_def)
      from removals have "blobs = fst (delete_removals run rewrite_map new_data published preserved)"
        by (metis fst_conv)
      with delete_removals_root_below[OF in_shards]
      have below:
        "\<And>root_generation. Index_generation_blob root_generation \<in> blobs \<Longrightarrow> root_generation < published"
        by blast
      from assms(2) position have "published \<le> safe_generation (system_sip sys)"
        by (auto simp: live_publications_def)
      with mono have safe: "published \<le> safe_generation (system_sip sys')" by simp
      show ?thesis
      proof (rule lists_new)
        fix record'
        assume "record' \<in> ran (removal_records (system_removal sys'))"
        with new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_lists[OF create this] show
          "(\<exists>record \<in> ran (removal_records (system_removal sys)).
              removal_list_blobs record' = removal_list_blobs record)
           \<or> (\<forall>root_generation.
                Index_generation_blob root_generation \<in> removal_list_blobs record'
                \<longrightarrow> root_generation < safe_generation (system_sip sys'))"
        proof
          assume "removal_list_blobs record' = blobs"
          then show ?thesis using below safe by (metis less_le_trans)
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)).
                    removal_list_blobs record' = removal_list_blobs record"
          then show ?thesis by blast
        qed
      qed
    qed auto
  qed
qed

subsection \<open>The UUIDs of the lists are used\<close>

text \<open>
  A record has no blob that was not on its list or in one of its containers when the tail listed it,
  and then present. A blob that is present has a used UUID. The lists that a finalize or a delete
  fixes have used UUIDs: the shard generation blobs of the old data, the index metadata blobs that
  the old data named and the shard blobs that were listed (@{const shard_generations_used},
  @{const delete_list_uuids_used}).
\<close>

lemma removal_update_blobs:
  assumes "records key = Some old"
    and "removal_record_blobs new \<subseteq> removal_record_blobs old \<union> extra"
    and "record' \<in> ran (records(key \<mapsto> new))"
  shows "\<exists>record \<in> ran records. removal_record_blobs record' \<subseteq> removal_record_blobs record \<union> extra"
proof -
  from assms(3) obtain other where other: "(records(key \<mapsto> new)) other = Some record'"
    by (auto simp: ran_def)
  show ?thesis
  proof (cases "other = key")
    case True
    with other have "record' = new" by simp
    with assms(1,2) show ?thesis by (auto simp: ran_def)
  next
    case False
    with other show ?thesis by (auto simp: ran_def)
  qed
qed

lemma removal_internal_blobs:
  assumes "system_removal.removal_step local shared None local' shared'"
    and "record' \<in> ran (removal_records local')"
  shows "\<exists>record \<in> ran (removal_records local).
           removal_record_blobs record' \<subseteq> removal_record_blobs record \<union> present_blobs (removal_store shared)"
  using assms(1)
proof (cases rule: system_removal.removal_step_cases)
  case (remove key removed)
  from remove(2) obtain entry
    where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                         (key \<mapsto> entry\<lparr>removal_blobs_left := removal_blobs_left entry - {removed}\<rparr>)\<rparr>"
    by (rule system_removal.removal_remove_blob_effect)
  from assms(2) local' have "record' \<in> ran ((removal_records local)
      (key \<mapsto> entry\<lparr>removal_blobs_left := removal_blobs_left entry - {removed}\<rparr>))" by simp
  from removal_update_blobs[OF has_entry _ this] show ?thesis
    by (auto simp: removal_record_blobs_def)
next
  case (list_container key container)
  then obtain entry found repository_store' where has_entry: "removal_records local key = Some entry"
    and listed: "(found, repository_store') \<in> list_blobs_by_prefix
                                                  (\<lambda>blob_name index. blob_index blob_name = Some index)
                                                  container
                                                  (removal_store shared)"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                         (key \<mapsto> entry\<lparr>
                           removal_blobs_left      := removal_blobs_left entry \<union> found,
                           removal_containers_left := removal_containers_left entry - {container}
                         \<rparr>)\<rparr>"
    by (auto simp: system_removal.removal_list_container_def)
  from listed have "found \<subseteq> present_blobs (removal_store shared)"
    by (auto simp: list_blobs_by_prefix_def present_blobs_def)
  from assms(2) local' have "record' \<in> ran ((removal_records local)
      (key \<mapsto> entry\<lparr>
        removal_blobs_left      := removal_blobs_left entry \<union> found,
        removal_containers_left := removal_containers_left entry - {container}
      \<rparr>))" by simp
  from removal_update_blobs[OF has_entry _ this, of "present_blobs (removal_store shared)"] show ?thesis
    using \<open>found \<subseteq> _\<close> by (auto simp: removal_record_blobs_def)
next
  case (finish key)
  then obtain entry where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>removal_records := (removal_records local)(key := None)\<rparr>"
    by (auto simp: system_removal.removal_finish_record_def)
  from assms(2) local' obtain other where "((removal_records local)(key := None)) other = Some record'"
    by (auto simp: ran_def)
  then have "removal_records local other = Some record'" by (auto split: if_splits)
  then show ?thesis by (auto simp: ran_def)
qed auto

lemma removal_create_blobs:
  assumes "system_removal.removal_create_record blobs containers local shared local' shared'"
    and "record' \<in> ran (removal_records local')"
  shows "removal_record_blobs record' = blobs
         \<or> (\<exists>record \<in> ran (removal_records local). record' = record)"
proof -
  from assms(1) obtain key where
    local': "local' = local\<lparr>
      removal_records  := (removal_records local)
          (key \<mapsto> \<lparr>
            removal_list_blobs      = blobs,
            removal_list_containers = containers,
            removal_blobs_left      = blobs,
            removal_containers_left = containers
          \<rparr>),
      removal_received := insert (blobs, containers) (removal_received local)
    \<rparr>"
    by (auto simp: system_removal.removal_create_record_def)
  from assms(2) local' obtain other where
    "((removal_records local)(key \<mapsto> \<lparr>
      removal_list_blobs      = blobs,
      removal_list_containers = containers,
      removal_blobs_left      = blobs,
      removal_containers_left = containers
    \<rparr>)) other = Some record'"
    by (auto simp: ran_def)
  then show ?thesis by (auto simp: ran_def removal_record_blobs_def split: if_splits)
qed

lemma cleanup_blob_uuid:
  assumes "blob_name \<in> cleanup_old_metadata_blobs expected published existing new_data"
    and "blob_uuid blob_name = Some uuid"
  shows "shard_generations
             existing
             (fst (the (blob_shard blob_name)))
             (snd (the (blob_shard blob_name)))
         =
          Some (Shard_generation uuid)"
  using assms
  by (auto simp: cleanup_old_metadata_blobs_def obsolete_root_blobs_def
      obsolete_shard_generation_blobs_def)

lemma delete_removals_uuid:
  assumes "blob_name \<in> fst (delete_removals run rewrite_map new_data published preserved)"
    and "blob_uuid blob_name = Some uuid"
  shows "blob_name \<in> unreferenced_index_metadata (run_old run) (run_targets run)
                     \<union> rewrite_removal_blobs rewrite_map"
  using assms
  by (cases blob_name)
     (auto simp: delete_removals_def stale_root_blobs_def)

lemma live_used_uuids_step:
  assumes "system_guarantee sys" and "live_used_uuids sys" and "system_step participants sys sys'"
  shows "live_used_uuids sys'"
proof -
  note store = system_step_store[OF assms(1,3)]
  from store(3) have grows: "chosen_uuids (system_common sys) \<subseteq> chosen_uuids (system_common sys')" .
  note present_used = system_guarantee_uuids_used[OF assms(1)]
  have old_ok: "\<And>record blob_name uuid. record \<in> ran (removal_records (system_removal sys)) \<Longrightarrow>
      blob_name \<in> removal_record_blobs record \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow>
      uuid \<in> chosen_uuids (system_common sys')"
    using assms(2) grows by (auto simp: live_used_uuids_def)
  have store_ok: "\<And>blob_name uuid. blob_name \<in> present_blobs (removal_store (removal_shared_of sys)) \<Longrightarrow>
      blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
    using present_used grows by (auto simp: present_blobs_def removal_shared_of_def)
  show ?thesis
  proof (cases "Removal_component \<in> participants")
    case False
    with assms(3) have "system_removal sys' = system_removal sys"
      using system_step_frame_locals by auto
    with old_ok show ?thesis by (auto simp: live_used_uuids_def)
  next
    case True
    from assms(3) True show ?thesis
    proof (cases rule: system_step.cases)
      case (removal_alone removal_after shared_after)
      from removal_alone have rstep: "system_removal.removal_step
                                          (system_removal sys)
                                          (removal_shared_of sys)
                                          None
                                          removal_after
                                          shared_after"
        and new: "sys' = sys\<lparr>
          system_removal := removal_after,
          system_common  := removal_inject shared_after (system_common sys)
        \<rparr>"
        by blast+
      show ?thesis
        unfolding live_used_uuids_def
      proof (intro ballI allI impI)
        fix record' blob_name uuid
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and member: "blob_name \<in> removal_record_blobs record'"
          and named: "blob_uuid blob_name = Some uuid"
        from in_ran new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_internal_blobs[OF rstep this] member
        obtain old_record where
          "old_record \<in> ran (removal_records (system_removal sys))"
          and "blob_name \<in> removal_record_blobs old_record
                 \<union> present_blobs (removal_store (removal_shared_of sys))"
          by blast
        with old_ok store_ok named show "uuid \<in> chosen_uuids (system_common sys')" by blast
      qed
    next
      case (finalize_list request finalize_after removal_after)
      from finalize_list have fstep: "finalizer_step
                                          (system_finalize sys)
                                          (finalize_view (system_common sys))
                                          (Some (Cleanup_emitted request))
                                          finalize_after
                                          (finalize_view (system_common sys))"
        and rstep: "system_removal.removal_step
                        (system_removal sys)
                        (removal_shared_of sys)
                        (Some (Finalize_list_received request))
                        removal_after
                        (removal_shared_of sys)"
        and new: "sys' = sys\<lparr>system_finalize := finalize_after, system_removal := removal_after\<rparr>"
        by blast+
      from rstep obtain blobs containers where
        request: "request = Cleanup_list blobs"
        and create: "system_removal.removal_create_record
                         blobs
                         containers
                         (system_removal sys)
                         (removal_shared_of sys)
                         removal_after
                         (removal_shared_of sys)"
        by (cases rule: system_removal.removal_step_cases) auto
      from fstep request obtain snapshot_id expected existing new_data published where
        position: "system_finalize sys = Some (Emit_cleanup_list
                                                   snapshot_id
                                                   expected
                                                   existing
                                                   new_data
                                                   published
                                                   blobs)"
        using finalizer_step_cleanup_emitted by blast
      from assms(1) position have
        list: "blobs = cleanup_old_metadata_blobs expected published existing new_data"
        and used: "shard_generations_used (finalize_view (system_common sys)) existing"
        by (auto simp: system_guarantee_def finalizer_guarantee_def)
      have blobs_ok: "\<And>blob_name uuid. blob_name \<in> blobs \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow>
          uuid \<in> chosen_uuids (system_common sys')"
      proof -
        fix blob_name uuid
        assume "blob_name \<in> blobs" and "blob_uuid blob_name = Some uuid"
        from cleanup_blob_uuid[OF _ this(2)] \<open>blob_name \<in> blobs\<close> list
        have "shard_generations
                  existing
                  (fst (the (blob_shard blob_name)))
                  (snd (the (blob_shard blob_name)))
              =
               Some (Shard_generation uuid)" by simp
        with used grows show "uuid \<in> chosen_uuids (system_common sys')"
          by (auto simp: shard_generations_used_def finalize_view_def)
      qed
      show ?thesis
        unfolding live_used_uuids_def
      proof (intro ballI allI impI)
        fix record' blob_name uuid
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and member: "blob_name \<in> removal_record_blobs record'"
          and named: "blob_uuid blob_name = Some uuid"
        from in_ran new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_blobs[OF create this] show "uuid \<in> chosen_uuids (system_common sys')"
        proof
          assume "removal_record_blobs record' = blobs"
          with member named blobs_ok show ?thesis by blast
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)). record' = record"
          with member named old_ok show ?thesis by blast
        qed
      qed
    next
      case (delete_list request delete_after removal_after)
      from delete_list have dstep: "delete_step
                                        (system_delete sys)
                                        (delete_view (system_common sys))
                                        (Some (Removal_emitted request))
                                        delete_after
                                        (delete_view (system_common sys))"
        and rstep: "system_removal.removal_step
                        (system_removal sys)
                        (removal_shared_of sys)
                        (Some (Delete_list_received request))
                        removal_after
                        (removal_shared_of sys)"
        and new: "sys' = sys\<lparr>system_delete := delete_after, system_removal := removal_after\<rparr>"
        by blast+
      from rstep obtain blobs containers where
        request: "request = Delete_cleanup_list blobs containers"
        and create: "system_removal.removal_create_record
                         blobs
                         containers
                         (system_removal sys)
                         (removal_shared_of sys)
                         removal_after
                         (removal_shared_of sys)"
        by (cases rule: system_removal.removal_step_cases) auto
      from dstep request obtain run rewrite_map new_data published where
        position: "system_delete sys = Some (Emit_removal_list
                                                 run
                                                 rewrite_map
                                                 new_data
                                                 published
                                                 (blobs, containers))"
        using delete_step_removal_emitted by blast
      from assms(1) position obtain preserved where
        removals: "(blobs, containers)
                   = delete_removals run rewrite_map new_data published preserved"
        and used: "delete_list_uuids_used (delete_view (system_common sys)) run rewrite_map"
        by (auto simp: system_guarantee_def delete_guarantee_def)
      from removals have blobs: "blobs = fst (delete_removals
                                                  run
                                                  rewrite_map
                                                  new_data
                                                  published
                                                  preserved)"
        by (metis fst_conv)
      have blobs_ok: "\<And>blob_name uuid. blob_name \<in> blobs \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow>
          uuid \<in> chosen_uuids (system_common sys')"
      proof -
        fix blob_name uuid
        assume "blob_name \<in> blobs" and "blob_uuid blob_name = Some uuid"
        from delete_removals_uuid[OF _ this(2)] \<open>blob_name \<in> blobs\<close> blobs
        have "blob_name \<in> unreferenced_index_metadata (run_old run) (run_targets run)
                           \<union> rewrite_removal_blobs rewrite_map" by simp
        with used \<open>blob_uuid blob_name = Some uuid\<close> grows
        show "uuid \<in> chosen_uuids (system_common sys')"
          by (auto simp: delete_list_uuids_used_def delete_view_def)
      qed
      show ?thesis
        unfolding live_used_uuids_def
      proof (intro ballI allI impI)
        fix record' blob_name uuid
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and member: "blob_name \<in> removal_record_blobs record'"
          and named: "blob_uuid blob_name = Some uuid"
        from in_ran new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_blobs[OF create this] show "uuid \<in> chosen_uuids (system_common sys')"
        proof
          assume "removal_record_blobs record' = blobs"
          with member named blobs_ok show ?thesis by blast
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)). record' = record"
          with member named old_ok show ?thesis by blast
        qed
      qed
    qed auto
  qed
qed

subsection \<open>The snapshot ids of the lists are minted and have no entry\<close>

text \<open>
  A tail lists the blobs of a container when it drops it, and the blobs it finds are in that
  container. A blob there that is named after a snapshot is a shard-level snapshot blob, and the
  snapshot has no entry, since an entry with the shard started would put the index in the entries,
  which the containers a removal still has to drop avoid (@{const live_containers}).
\<close>

definition listable_blobs :: "removal_local \<Rightarrow> repository_blob_store \<Rightarrow> blob_name set"
  where "listable_blobs local repository_store =
    {blob_name. repository_store blob_name \<noteq> None
     \<and> (\<exists>record \<in> ran (removal_records local). \<exists>container \<in> removal_containers_left record.
            blob_index blob_name = Some container)}"

lemma removal_internal_listable:
  assumes "system_removal.removal_step local shared None local' shared'"
    and "record' \<in> ran (removal_records local')"
  shows "\<exists>record \<in> ran (removal_records local).
           removal_record_blobs record' \<subseteq> removal_record_blobs record \<union> listable_blobs local (removal_store shared)"
  using assms(1)
proof (cases rule: system_removal.removal_step_cases)
  case (remove key removed)
  from remove(2) obtain entry
    where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                         (key \<mapsto> entry\<lparr>removal_blobs_left := removal_blobs_left entry - {removed}\<rparr>)\<rparr>"
    by (rule system_removal.removal_remove_blob_effect)
  from assms(2) local' have "record' \<in> ran ((removal_records local)
      (key \<mapsto> entry\<lparr>removal_blobs_left := removal_blobs_left entry - {removed}\<rparr>))" by simp
  from removal_update_blobs[OF has_entry _ this] show ?thesis
    by (auto simp: removal_record_blobs_def)
next
  case (list_container key container)
  then obtain entry found repository_store' where has_entry: "removal_records local key = Some entry"
    and pending: "container \<in> removal_containers_left entry"
    and listed: "(found, repository_store') \<in> list_blobs_by_prefix
                                                  (\<lambda>blob_name index. blob_index blob_name = Some index)
                                                  container
                                                  (removal_store shared)"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                         (key \<mapsto> entry\<lparr>
                           removal_blobs_left      := removal_blobs_left entry \<union> found,
                           removal_containers_left := removal_containers_left entry - {container}
                         \<rparr>)\<rparr>"
    by (auto simp: system_removal.removal_list_container_def)
  from has_entry have entry_in: "entry \<in> ran (removal_records local)" by (auto simp: ran_def)
  from listed pending entry_in have "found \<subseteq> listable_blobs local (removal_store shared)"
    by (auto simp: list_blobs_by_prefix_def listable_blobs_def)
  from assms(2) local' have "record' \<in> ran ((removal_records local)
      (key \<mapsto> entry\<lparr>
        removal_blobs_left      := removal_blobs_left entry \<union> found,
        removal_containers_left := removal_containers_left entry - {container}
      \<rparr>))" by simp
  from removal_update_blobs[OF has_entry _ this, of "listable_blobs local (removal_store shared)"] show ?thesis
    using \<open>found \<subseteq> _\<close> by (auto simp: removal_record_blobs_def)
next
  case (finish key)
  then obtain entry where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>removal_records := (removal_records local)(key := None)\<rparr>"
    by (auto simp: system_removal.removal_finish_record_def)
  from assms(2) local' obtain other where "((removal_records local)(key := None)) other = Some record'"
    by (auto simp: ran_def)
  then have "removal_records local other = Some record'" by (auto split: if_splits)
  then show ?thesis by (auto simp: ran_def)
qed auto

lemma cleanup_blob_not_derived:
  assumes "blob_name \<in> cleanup_old_metadata_blobs expected published existing new_data"
  shows "blob_derived_snapshot blob_name = None"
  using assms
  by (auto simp: cleanup_old_metadata_blobs_def obsolete_root_blobs_def obsolete_shard_generation_blobs_def)

lemma delete_removals_derived:
  assumes "blob_name \<in> fst (delete_removals run rewrite_map new_data published preserved)"
    and "blob_derived_snapshot blob_name = Some snapshot_id"
  shows "blob_name \<in> delete_position_listed (Emit_removal_list
                                                 run
                                                 rewrite_map
                                                 new_data
                                                 published
                                                 removals)"
  using assms
  by (cases blob_name)
     (auto simp: delete_removals_def stale_root_blobs_def unreferenced_index_metadata_def)

lemma live_fresh_snapshots_step:
  assumes "system_guarantee sys" and "snapshot_links sys" and "live_containers sys"
    and "live_delete_listed sys" and "live_fresh_snapshots sys"
    and "system_step participants sys sys'"
  shows "live_fresh_snapshots sys'"
proof -
  from system_step_sip_events[OF assms(6)] have grows: "system_created sys \<subseteq> system_created sys'"
    by auto
  have inherit: "\<And>snapshot_id. snapshot_id \<in> system_created sys
                               \<and> snapshot_id \<notin> entry_snapshots (system_sip sys)
      \<Longrightarrow> snapshot_id \<in> system_created sys' \<and> snapshot_id \<notin> entry_snapshots (system_sip sys')"
    using grows step_entry_snapshots[OF _ _ assms(6)] by blast
  have old_ok: "\<And>record blob_name snapshot_id. record \<in> ran (removal_records (system_removal sys)) \<Longrightarrow>
      blob_name \<in> removal_record_blobs record \<Longrightarrow> blob_derived_snapshot blob_name = Some snapshot_id \<Longrightarrow>
      snapshot_id \<in> system_created sys' \<and> snapshot_id \<notin> entry_snapshots (system_sip sys')"
    using assms(5) inherit by (auto simp: live_fresh_snapshots_def)
  from assms(2) have store: "link_store sys" by (simp add: snapshot_links_def)
  show ?thesis
  proof (cases "Removal_component \<in> participants")
    case False
    with assms(6) have "system_removal sys' = system_removal sys" using system_step_frame_locals by auto
    with old_ok show ?thesis by (auto simp: live_fresh_snapshots_def)
  next
    case True
    from assms(6) True show ?thesis
    proof (cases rule: system_step.cases)
      case (removal_alone removal_after shared_after)
      from removal_alone have rstep: "system_removal.removal_step
                                          (system_removal sys)
                                          (removal_shared_of sys)
                                          None
                                          removal_after
                                          shared_after"
        and new: "sys' = sys\<lparr>
          system_removal := removal_after,
          system_common  := removal_inject shared_after (system_common sys)
        \<rparr>"
        by blast+
      show ?thesis
        unfolding live_fresh_snapshots_def
      proof (intro ballI allI impI)
        fix record' blob_name snapshot_id
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and member: "blob_name \<in> removal_record_blobs record'"
          and derived: "blob_derived_snapshot blob_name = Some snapshot_id"
        from in_ran new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_internal_listable[OF rstep this] member
        obtain old_record where
          old_in: "old_record \<in> ran (removal_records (system_removal sys))"
          and "blob_name \<in> removal_record_blobs old_record
                 \<union> listable_blobs (system_removal sys) (removal_store (removal_shared_of sys))"
          by blast
        then show "snapshot_id \<in> system_created sys'
                   \<and> snapshot_id \<notin> entry_snapshots (system_sip sys')"
        proof (elim UnE)
          assume "blob_name \<in> removal_record_blobs old_record"
          from old_ok[OF old_in this derived] show ?thesis .
        next
          assume "blob_name \<in> listable_blobs (system_removal sys) (removal_store (removal_shared_of sys))"
          then obtain container_record container where
            present: "system_store (system_common sys) blob_name \<noteq> None"
            and container_record: "container_record \<in> ran (removal_records (system_removal sys))"
            and pending: "container \<in> removal_containers_left container_record"
            and indexed: "blob_index blob_name = Some container"
            by (auto simp: listable_blobs_def removal_shared_of_def)
          from assms(3) container_record pending have not_entry: "container \<notin> entry_indices (system_sip sys)"
            by (auto simp: live_containers_def)
          from derived indexed obtain shard where blob: "blob_name = Shard_snapshot_blob
                                                                         container
                                                                         shard
                                                                         snapshot_id"
            by (cases blob_name) auto
          from store present blob have link: "snapshot_id \<in> system_created sys
                                              \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                   \<longrightarrow> nonqueued entry (container, shard))"
            unfolding link_store_def by blast
          have "snapshot_id \<notin> entry_snapshots (system_sip sys)"
          proof
            assume "snapshot_id \<in> entry_snapshots (system_sip sys)"
            then obtain entry where "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id"
              by (auto simp: entry_snapshots_def)
            with link have "nonqueued entry (container, shard)" by blast
            then have "shards entry (container, shard) \<noteq> None" by (auto simp: nonqueued_def)
            with \<open>entry \<in> _\<close> have "container \<in> entry_indices (system_sip sys)"
              by (auto simp: entry_indices_def)
            with not_entry show False by blast
          qed
          with link inherit show ?thesis by blast
        qed
      qed
    next
      case (finalize_list request finalize_after removal_after)
      from finalize_list have fstep: "finalizer_step
                                          (system_finalize sys)
                                          (finalize_view (system_common sys))
                                          (Some (Cleanup_emitted request))
                                          finalize_after
                                          (finalize_view (system_common sys))"
        and rstep: "system_removal.removal_step
                        (system_removal sys)
                        (removal_shared_of sys)
                        (Some (Finalize_list_received request))
                        removal_after
                        (removal_shared_of sys)"
        and new: "sys' = sys\<lparr>system_finalize := finalize_after, system_removal := removal_after\<rparr>"
        by blast+
      from rstep obtain blobs containers where
        request: "request = Cleanup_list blobs"
        and create: "system_removal.removal_create_record
                         blobs
                         containers
                         (system_removal sys)
                         (removal_shared_of sys)
                         removal_after
                         (removal_shared_of sys)"
        by (cases rule: system_removal.removal_step_cases) auto
      from fstep request obtain snapshot_id' expected existing new_data published where
        position: "system_finalize sys = Some (Emit_cleanup_list
                                                   snapshot_id'
                                                   expected
                                                   existing
                                                   new_data
                                                   published
                                                   blobs)"
        using finalizer_step_cleanup_emitted by blast
      from assms(1) position have "blobs
                                   = cleanup_old_metadata_blobs expected published existing new_data"
        by (auto simp: system_guarantee_def finalizer_guarantee_def)
      with cleanup_blob_not_derived have blobs_none: "\<And>blob_name. blob_name \<in> blobs \<Longrightarrow>
          blob_derived_snapshot blob_name = None" by blast
      show ?thesis
        unfolding live_fresh_snapshots_def
      proof (intro ballI allI impI)
        fix record' blob_name snapshot_id
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and member: "blob_name \<in> removal_record_blobs record'"
          and derived: "blob_derived_snapshot blob_name = Some snapshot_id"
        from in_ran new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_blobs[OF create this] show
          "snapshot_id \<in> system_created sys' \<and> snapshot_id \<notin> entry_snapshots (system_sip sys')"
        proof
          assume "removal_record_blobs record' = blobs"
          with member blobs_none derived show ?thesis by auto
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)). record' = record"
          with member derived old_ok show ?thesis by blast
        qed
      qed
    next
      case (delete_list request delete_after removal_after)
      from delete_list have dstep: "delete_step
                                        (system_delete sys)
                                        (delete_view (system_common sys))
                                        (Some (Removal_emitted request))
                                        delete_after
                                        (delete_view (system_common sys))"
        and rstep: "system_removal.removal_step
                        (system_removal sys)
                        (removal_shared_of sys)
                        (Some (Delete_list_received request))
                        removal_after
                        (removal_shared_of sys)"
        and new: "sys' = sys\<lparr>system_delete := delete_after, system_removal := removal_after\<rparr>"
        by blast+
      from rstep obtain blobs containers where
        request: "request = Delete_cleanup_list blobs containers"
        and create: "system_removal.removal_create_record
                         blobs
                         containers
                         (system_removal sys)
                         (removal_shared_of sys)
                         removal_after
                         (removal_shared_of sys)"
        by (cases rule: system_removal.removal_step_cases) auto
      from dstep request obtain run rewrite_map new_data published where
        position: "system_delete sys = Some (Emit_removal_list
                                                 run
                                                 rewrite_map
                                                 new_data
                                                 published
                                                 (blobs, containers))"
        using delete_step_removal_emitted by blast
      from assms(1) position obtain preserved where removals: "(blobs, containers)
                                             = delete_removals
                                                   run
                                                   rewrite_map
                                                   new_data
                                                   published
                                                   preserved"
        by (auto simp: system_guarantee_def delete_guarantee_def)
      then have blobs: "blobs = fst (delete_removals run rewrite_map new_data published preserved)" by (metis fst_conv)
      show ?thesis
        unfolding live_fresh_snapshots_def
      proof (intro ballI allI impI)
        fix record' blob_name snapshot_id
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and member: "blob_name \<in> removal_record_blobs record'"
          and derived: "blob_derived_snapshot blob_name = Some snapshot_id"
        from in_ran new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_blobs[OF create this] show
          "snapshot_id \<in> system_created sys' \<and> snapshot_id \<notin> entry_snapshots (system_sip sys')"
        proof
          assume eq: "removal_record_blobs record' = blobs"
          from member eq have "blob_name \<in> blobs" by simp
          with blobs delete_removals_derived[where run=run and rewrite_map=rewrite_map and new_data=new_data
              and published=published and preserved=preserved and removals="(blobs, containers)",
              OF _ derived] have "blob_name \<in> delete_position_listed
              (Emit_removal_list run rewrite_map new_data published (blobs, containers))" by simp
          with assms(4) position derived have "snapshot_id \<in> system_created sys
                                               \<and> snapshot_id \<notin> entry_snapshots (system_sip sys)"
            by (auto simp: live_delete_listed_def)
          from inherit[OF this] show ?thesis .
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)). record' = record"
          with member derived old_ok show ?thesis by blast
        qed
      qed
    qed auto
  qed
qed

subsection \<open>The live set\<close>

text \<open>
  The three clauses of the removal lists and the link of the lists in flight to the safe generation
  that the proof of the roots needs (@{const live_publications}).
\<close>

definition live_set :: "system \<Rightarrow> bool"
  where "live_set sys =
    (live_used_uuids sys
     \<and> live_fresh_snapshots sys
     \<and> live_containers sys
     \<and> live_root_blobs sys
     \<and> live_publications sys
     \<and> snapshot_links sys
     \<and> live_delete_listed sys)"

lemma live_set_initial:
  assumes "system_initial sys"
  shows "live_set sys"
proof -
  from assms have "removal_records (system_removal sys) = Map.empty"
    by (simp add: system_initial_def system_removal.removal_initial_def)
  then show ?thesis
    by (simp add: live_set_def live_used_uuids_def live_fresh_snapshots_def live_containers_def
        live_root_blobs_def snapshot_links_initial[OF assms] live_delete_listed_initial[OF assms]
        live_publications_initial[OF assms])
qed

end
