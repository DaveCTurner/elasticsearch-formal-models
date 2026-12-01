theory System_Live_Clauses
  imports "System_Delete_Listed"
begin

section \<open>The live set: what a removal list or a dropped container holds is unreachable\<close>

text \<open>
  Three of the obligations of the removal tails say that the blobs on a removal list and the blobs
  of a container still to be dropped never become protected, and that nothing is written into such a
  container. A blob is reachable when the data, an entry, a status or the state of an operation in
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
  \<^item> @{text snapshot_links}: the links from the master's entries and statuses to the shard snapshots
    in flight, the finalize, the delete and the store (@{text System_Store_Links}): the entries name
    minted snapshot ids, a status names an entry whose shard has started, and a blob named after a
    snapshot belongs to a minted snapshot, as the finalize or the shard snapshot of that snapshot.

  The clause that links the master's entries and statuses to the store (L2) is not part of this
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
  new data once it has built it, until it has published. Once published, the old data's indices that
  the new data dropped are named by the removals the delete holds (see the dropping containers), and the delete itself
  names only its new data until it has reported; after the report it only hands its list over.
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
         data_indices new_data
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
  The write in the slot of the master expects a generation not above the safe generation (SIP-G5), and a
  commit reports a generation above the safe one (SIP-R2), so a commit raises the safe generation. The cleanup of the repository
  reports the generation it expected, which is the safe one (the rule @{text sip_alone}).
\<close>

lemma sip_guarantee_write_task:
  assumes "sip_guarantee state shared"
  shows "write_task state = Write_finalizing snapshot_id expected \<Longrightarrow> expected \<le> safe_generation state"
    and "write_task state = Write_deleting expected \<Longrightarrow> expected \<le> safe_generation state"
  using assms
  by (auto simp: sip_guarantee_def exclusion_def write_slot_exclusion_def)

lemma sip_step_safe_generation:
  assumes "sip_guarantee state ()" and "sip_step state event state'"
    and "\<And>reported. event = Some (Cleanup_done reported) \<Longrightarrow> reported = safe_generation state"
  shows "safe_generation state \<le> safe_generation state'
         \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response (Finalize_done snapshot_id published))
              \<longrightarrow> safe_generation state' = published)
         \<and> (\<forall>published reported_shards. event = Some (Receive_delete_published published reported_shards)
              \<longrightarrow> safe_generation state' = published)
         \<and> (\<forall>published. event = Some (Receive_delete_done published)
              \<longrightarrow> safe_generation state' = published)"
  using assms(2)
proof (cases rule: sip_step.cases)
  case (finalize_snapshot_done snapshot_id published before entry after)
  with sip_guarantee_write_task[OF assms(1)] show ?thesis
    by (auto simp: finalize_snapshot_state_def Let_def)
  next
  case (finalize_snapshot_failed snapshot_id published before entry after)
  with sip_guarantee_write_task[OF assms(1)] show ?thesis
    by (auto simp: finalize_snapshot_state_def Let_def)
next
  case (publish_delete_snapshots published new_shard_generations)
  with sip_guarantee_write_task[OF assms(1)] show ?thesis
    by (auto simp: publish_delete_state_def Let_def)
next
  case (finish_delete_snapshots published before deletion after)
  with sip_guarantee_write_task[OF assms(1)] show ?thesis
    by (auto simp: finish_delete_state_def fail_delete_state_def Let_def)
  next
  case (finish_delete_failed published before deletion after)
  with sip_guarantee_write_task[OF assms(1)] show ?thesis
    by (auto simp: fail_delete_state_def Let_def)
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
    and "sip_step state (Some (Receive_delete_done published)) state'"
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
        case (root_publish_finalize new_generation root_after shared_after snapshot_id0 expected0 existing0 new_data0
            finalize_after sip_after)
        from root_publish_finalize have fstep: "finalizer_step
                                                    (system_finalize sys)
                                                    (finalize_view (system_common sys))
                                                    (Some (Root_published (Published new_generation)))
                                                    finalize_after
                                                    (finalize_view (system_common sys))"
          and sstep: "sip_step
                          (system_sip sys)
                          (Some (Receive_finalize_response (Finalize_done snapshot_id0 new_generation)))
                          sip_after"
          and new: "sys' = sys\<lparr>
            system_root     := root_after,
            system_finalize := finalize_after,
            system_sip      := sip_after,
            system_common   := root_inject shared_after (system_common sys)
          \<rparr>"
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
        have eq: "new_generation = published" by simp
        show ?thesis using sip_step_finalize_response[OF guarantee sstep] new eq by simp
      next
        case (finalize_write_failed failed_id finalize_after shared_after sip_after)
        then have "finalize_after = None" using finalizer_fault_step_failure_ends by blast
        with finalize_write_failed emit show ?thesis by simp
        next
          case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
          then have "finalize_after = None" using finalizer_fault_step_publish_failed by blast
          with root_fail_answer_finalize emit show ?thesis by simp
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
                          (Some (Receive_delete_done reported_generation))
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
      next
        case (delete_write_failed key delete_after shared_after sip_after)
        then have "delete_after = None" using dc_g3_failed_delete_ends by blast
        with delete_write_failed emit show ?thesis by simp
      next
        case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
        then have "delete_after = None" using delete_fault_step_publish_failed by blast
        with root_fail_answer_delete emit show ?thesis by simp
      qed (auto dest: delete_step_emit)
    qed
  qed
  from finalize_new delete_new show ?thesis by (auto simp: live_publications_def)
qed

subsection \<open>The list of a repository cleanup\<close>

text \<open>
  A blob of the list that a repository cleanup fixes is a root blob that is present, named after a snapshot
  the data it read does not record, or a root generation below the generation it read: it has no uuid.
  A container of the list is the container of a present blob and no index of the data it read.
\<close>

lemma cleanup_list_blobs:
  assumes "repository_cleanup_removals repository_store old expected held = (blobs, containers)"
    and "blob_name \<in> blobs"
  shows "repository_store blob_name \<noteq> None"
    and "blob_uuid blob_name = None"
    and "\<And>snapshot_id. blob_derived_snapshot blob_name = Some snapshot_id \<Longrightarrow> snapshot_id \<notin> snapshots old"
    and "\<And>root_generation. blob_name = Index_generation_blob root_generation \<Longrightarrow> root_generation < expected"
proof -
  from assms have member:
    "blob_name \<in> stale_root_blobs
                     old
                     expected
                     {blob_name. root_container_blob blob_name \<and> repository_store blob_name \<noteq> None}"
    by (simp add: repository_cleanup_removals_def)
  then show "repository_store blob_name \<noteq> None"
    by (simp add: stale_root_blobs_def)
  from member show "blob_uuid blob_name = None"
    by (cases blob_name) (auto simp: stale_root_blobs_def)
  from member show "\<And>snapshot_id. blob_derived_snapshot blob_name = Some snapshot_id \<Longrightarrow> snapshot_id \<notin> snapshots old"
    by (cases blob_name) (auto simp: stale_root_blobs_def)
  from member show "\<And>root_generation. blob_name = Index_generation_blob root_generation \<Longrightarrow> root_generation < expected"
    by (auto simp: stale_root_blobs_def)
qed

lemma cleanup_list_containers:
  assumes "repository_cleanup_removals repository_store old expected held = (blobs, containers)"
    and "index \<in> containers"
  shows "index \<notin> data_indices old" and "index \<notin> held"
    and "\<exists>blob_name. blob_index blob_name = Some index \<and> repository_store blob_name \<noteq> None"
  using assms by (auto simp: repository_cleanup_removals_def removed_containers_def)

lemma cleanup_ready_entries:
  assumes "system_guarantee sys" and "repository_cleanup_ready sys old"
  shows "entries (system_sip sys) = []"
  using assms
  by (auto simp: system_guarantee_def repository_cleanup_ready_def sip_guarantee_def exclusion_def
      cleanup_excludes_operations_def)

lemma cleanup_list_fresh:
  assumes "system_guarantee sys" and "link_store sys" and "repository_cleanup_ready sys old"
    and "repository_cleanup_removals (system_store (system_common sys)) old expected held = (blobs, containers)"
    and "blob_name \<in> blobs" and "blob_derived_snapshot blob_name = Some snapshot_id"
  shows "snapshot_id \<in> system_created sys \<and> snapshot_id \<notin> entry_snapshots (system_sip sys)"
proof -
  from cleanup_ready_entries[OF assms(1,3)] have "entry_snapshots (system_sip sys) = {}"
    by (simp add: entry_snapshots_def)
  moreover from cleanup_list_blobs(1)[OF assms(4,5)] assms(6) assms(2)
  have "snapshot_id \<in> system_created sys"
    by (cases blob_name) (auto simp: link_store_def)
  ultimately show ?thesis by simp
qed

end
