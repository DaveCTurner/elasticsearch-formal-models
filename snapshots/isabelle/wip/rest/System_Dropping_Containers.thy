theory System_Dropping_Containers
  imports "System_Minted_Indices"
begin

section \<open>The containers a removal has still to drop\<close>

text \<open>
  The containers a removal has still to drop, what a step does to them, and the commit of a delete fixing them.
\<close>

text \<open>
  The containers that a removal will drop, or is about to be told to: the containers its records have
  left, and those that a delete holds from its commit until it hands them over (the removals of
  the delete at its report and at its emission). Each is outside every live index and was minted, so
  no create can ever name it again (A3 for index ids).
\<close>

definition removal_left :: "removal_local \<Rightarrow> index_id set"
  where "removal_left local = \<Union> (removal_containers_left ` ran (removal_records local))"

definition delete_dropped :: "delete_local \<Rightarrow> index_id set"
  where "delete_dropped position =
    (case position of
       Some (Report_deleted run rewrite_map new_data published removals) \<Rightarrow> snd removals
     | Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> snd removals
     | _ \<Rightarrow> {})"

definition dropping :: "system \<Rightarrow> index_id set"
  where "dropping sys = removal_left (system_removal sys) \<union> delete_dropped (system_delete sys)"

definition dropping_containers :: "system \<Rightarrow> bool"
  where "dropping_containers sys =
    (\<forall>index \<in> dropping sys. index \<notin> live_indices sys \<and> index \<in> system_minted_indices sys)"

text \<open>
  The containers a delete's run listed are the containers of blobs that were in the store, so they
  are minted (@{const link_store_minted}), and stay minted.
\<close>

definition delete_run_containers :: "delete_local \<Rightarrow> index_id set"
  where "delete_run_containers position =
    (case position of
       Some (Rewrite_shards run rewrite_map) \<Rightarrow> run_containers run
     | Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) \<Rightarrow> run_containers run
     | Some (Report_deleted run rewrite_map new_data published removals) \<Rightarrow> run_containers run
     | Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> run_containers run
     | _ \<Rightarrow> {})"

definition link_runs_minted :: "system \<Rightarrow> bool"
  where "link_runs_minted sys = (delete_run_containers (system_delete sys) \<subseteq> system_minted_indices sys)"

lemma link_runs_minted_initial:
  assumes "system_initial sys"
  shows "link_runs_minted sys"
  using assms by (simp add: link_runs_minted_def delete_run_containers_def system_initial_def
      delete_initial_def delete_view_def)

lemma delete_step_dropped:
  assumes "delete_step local shared event local' shared'"
    and "\<forall>result preserved. event \<noteq> Some (Delete_published result preserved)"
  shows "delete_dropped local' \<subseteq> delete_dropped local"
  using assms(1) unfolding delete_step_def
proof (elim disjE conjE exE)
  assume "delete_list_root_blobs local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_root_blobs_def delete_dropped_def)
next
  assume "delete_read_old_data local shared local' shared'"
  then show ?thesis by (auto simp: delete_read_old_data_def delete_dropped_def)
next
  assume "delete_list_index_containers local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_index_containers_def delete_dropped_def)
next
  fix key
  assume "delete_list_shard key local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_shard_def delete_dropped_def)
next
  fix key
  assume "delete_read_shard_generation key local shared local' shared'"
  then show ?thesis by (auto simp: delete_read_shard_generation_def delete_dropped_def)
next
  fix key
  assume "delete_write_shard_generation key local shared local' shared'"
  then show ?thesis by (auto simp: delete_write_shard_generation_def delete_dropped_def)
next
  fix targets expected
  assume "delete_start targets expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_start_def delete_dropped_def)
next
  fix new_data expected
  assume "delete_send_write_index_gen new_data expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_send_write_index_gen_def delete_dropped_def)
next
  fix new_generation preserved
  assume "event = Some (Delete_published (Published new_generation) preserved)"
  with assms(2) show ?thesis by blast
next
  fix new_generation shard_gens
  assume "delete_report_done new_generation shard_gens local shared local' shared'"
  then show ?thesis by (auto simp: delete_report_done_def delete_dropped_def)
next
  fix blobs containers
  assume "delete_emit_removal_list blobs containers local shared local' shared'"
  then show ?thesis by (auto simp: delete_emit_removal_list_def delete_dropped_def)
qed

lemma delete_step_emit_dropped:
  assumes "delete_step
               local
               shared
               (Some (Removal_emitted (Delete_cleanup_list blobs containers)))
               local'
               shared'"
  shows "containers \<subseteq> delete_dropped local"
  using assms unfolding delete_step_def
  by (auto simp: delete_emit_removal_list_def delete_dropped_def)

lemma delete_step_run_containers:
  assumes "delete_step local shared event local' shared'"
  shows "delete_run_containers local'
           \<subseteq> delete_run_containers local
             \<union> {index. \<exists>blob_name. delete_store shared blob_name \<noteq> None
                                   \<and> blob_index blob_name = Some index}"
  using assms unfolding delete_step_def
proof (elim disjE conjE exE)
  assume "delete_list_root_blobs local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_root_blobs_def delete_run_containers_def)
next
  assume "delete_read_old_data local shared local' shared'"
  then show ?thesis by (auto simp: delete_read_old_data_def delete_run_containers_def)
next
  assume "delete_list_index_containers local shared local' shared'"
  then obtain targets expected root_blobs old names repository_store' where
    "(names, repository_store') \<in>
       list_blobs_by_prefix (\<lambda>blob_name unit. blob_index blob_name \<noteq> None) () (delete_store shared)"
    and "local' = Some (Rewrite_shards
                           \<lparr>
                             run_targets    = targets,
                             run_expected   = expected,
                             run_root_blobs = root_blobs,
                             run_old        = old,
                             run_containers = {index. \<exists>blob_name \<in> names. blob_index blob_name = Some index}
                           \<rparr>
                           (initial_rewrites old targets))"
    unfolding delete_list_index_containers_def by blast
  note listed = this(1) and local' = this(2)
  from list_blobs_by_prefix_response[OF listed]
  have "\<forall>blob_name \<in> names. delete_store shared blob_name \<noteq> None" by blast
  with local' show ?thesis by (auto simp: delete_run_containers_def; blast)
next
  fix key
  assume "delete_list_shard key local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_shard_def delete_run_containers_def)
next
  fix key
  assume "delete_read_shard_generation key local shared local' shared'"
  then show ?thesis by (auto simp: delete_read_shard_generation_def delete_run_containers_def)
next
  fix key
  assume "delete_write_shard_generation key local shared local' shared'"
  then show ?thesis by (auto simp: delete_write_shard_generation_def delete_run_containers_def)
next
  fix targets expected
  assume "delete_start targets expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_start_def delete_run_containers_def)
next
  fix new_data expected
  assume "delete_send_write_index_gen new_data expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_send_write_index_gen_def delete_run_containers_def)
next
  fix new_generation preserved
  assume "delete_receive_published new_generation preserved local shared local' shared'"
  then show ?thesis by (auto simp: delete_receive_published_def delete_run_containers_def)
next
  fix new_generation shard_gens
  assume "delete_report_done new_generation shard_gens local shared local' shared'"
  then show ?thesis by (auto simp: delete_report_done_def delete_run_containers_def)
next
  fix blobs containers
  assume "delete_emit_removal_list blobs containers local shared local' shared'"
  then show ?thesis by (auto simp: delete_emit_removal_list_def delete_run_containers_def)
qed

lemma link_runs_minted_step:
  assumes "link_store_minted sys" and "link_runs_minted sys" and "system_step participants sys sys'"
  shows "link_runs_minted sys'"
proof -
  note mono = system_step_minted_mono[OF assms(3)]
  from system_step_deleter[OF assms(3)] show ?thesis
  proof (elim disjE)
    assume "system_delete sys' = system_delete sys"
    with assms(2) mono show ?thesis by (auto simp: link_runs_minted_def)
  next
    assume "\<exists>event shared'. delete_step
                                (system_delete sys)
                                (delete_view (system_common sys))
                                event
                                (system_delete sys')
                                shared'"
    then obtain event shared' where "delete_step
                                         (system_delete sys)
                                         (delete_view (system_common sys))
                                         event
                                         (system_delete sys')
                                         shared'" by blast
    from delete_step_run_containers[OF this] assms(1,2) mono
    show ?thesis
      by (auto simp: link_runs_minted_def link_store_minted_def delete_view_def; blast)
  next
    assume "system_delete sys' = None"
    then show ?thesis using assms(2) by (simp add: link_runs_minted_def delete_run_containers_def)
  qed
qed

subsection \<open>What a step does to the containers a removal has left\<close>

lemma removal_step_left:
  assumes "system_removal.removal_step local shared event local' shared'"
  shows "removal_left local'
           \<subseteq> removal_left local
             \<union> (case event of
                   Some (Delete_list_received (Delete_cleanup_list blobs containers)) \<Rightarrow> containers
                 | _ \<Rightarrow> {})"
  using assms unfolding system_removal.removal_step_def
proof (elim disjE conjE exE)
  fix blobs
  assume "event = Some (Finalize_list_received (Cleanup_list blobs))"
    and "system_removal.removal_create_record blobs {} local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_create_record_def removal_left_def ran_def split: if_splits; blast)
next
  fix blobs containers
  assume "event = Some (Delete_list_received (Delete_cleanup_list blobs containers))"
    and "system_removal.removal_create_record blobs containers local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_create_record_def removal_left_def ran_def split: if_splits; blast)
next
  fix key blob_name
  assume "system_removal.removal_remove_blob key blob_name local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_remove_blob_def removal_left_def ran_def split: if_splits; blast)
next
  fix key container
  assume "system_removal.removal_list_container key container local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_list_container_def removal_left_def ran_def split: if_splits; blast)
next
  fix key blobs containers
  assume "system_removal.removal_abandon key blobs containers local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_abandon_def removal_left_def ran_def split: if_splits; blast)
next
  fix key
  assume "system_removal.removal_finish_record key local shared local' shared'"
  then show ?thesis
    by (auto simp: system_removal.removal_finish_record_def removal_left_def ran_def split: if_splits; blast)
qed

text \<open>
  The containers that a cleanup fixes at the state: none of them is a live index, and all are minted. The entry excludes
  every operation (no entry, so no shard record, and the finalize and the delete at rest); the data at the safe generation does not
  name them, and neither does a restore (the rows of a restore are in that data); no root above the safe generation
  exists as the pending generation is the safe one.
\<close>

definition cleanup_dropped :: "system \<Rightarrow> index_id set"
  where "cleanup_dropped sys =
    {index. \<exists>old blobs containers. repository_cleanup_ready sys old
                                   \<and> repository_cleanup_removals
                                         (system_store (system_common sys))
                                         old
                                         (safe_generation (system_sip sys))
                                         (held_indices (system_sip sys))
                                     =
                                      (blobs, containers)
                                   \<and> index \<in> containers}"

lemma cleanup_dropped_ok:
  assumes "system_guarantee sys" and "link_register_safe sys" and "link_records_active sys"
    and "link_restore_rows sys" and "link_store_minted sys" and "index \<in> cleanup_dropped sys"
  shows "index \<notin> live_indices sys \<and> index \<in> system_minted_indices sys"
proof -
  from assms(6) obtain old blobs containers where ready: "repository_cleanup_ready sys old"
    and list: "repository_cleanup_removals
                   (system_store (system_common sys))
                   old
                   (safe_generation (system_sip sys))
                   (held_indices (system_sip sys))
               =
                (blobs, containers)"
    and member: "index \<in> containers" by (auto simp: cleanup_dropped_def)
  from cleanup_list_containers[OF list member]
  have not_data: "index \<notin> data_indices old" and stored: "\<exists>blob_name. blob_index blob_name = Some index
                                                                     \<and> system_store (system_common sys) blob_name \<noteq> None"
    by blast+
  from stored assms(5) have minted: "index \<in> system_minted_indices sys" by (auto simp: link_store_minted_def)
  from cleanup_ready_entries[OF assms(1) ready] have no_entries: "entries (system_sip sys) = []" .
  from assms(3) no_entries have no_records: "\<And>key shard_record. system_shard sys key \<noteq> Some shard_record"
    by (auto simp: link_records_active_def)
  from ready have data: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some old"
    and idle: "system_finalize sys = None" "system_delete sys = None"
    and pending: "pending_generation (system_metadata (system_common sys))
                    = generation (system_metadata (system_common sys))"
    by (simp_all add: repository_cleanup_ready_def)
  from assms(2) data have register: "register_data sys = Some old"
    by (simp add: link_register_safe_def register_data_def)
  have "index \<notin> restore_indices (system_restore sys)"
  proof
    assume "index \<in> restore_indices (system_restore sys)"
    then obtain key run where "restore_runs (system_restore sys) key = Some run" "index \<in> restore_run_indices run"
      by (auto simp: restore_indices_def)
    with assms(4) register obtain data where "register_data sys = Some data"
      and "restore_run_snapshot run \<in> index_snapshots data index" by (auto simp: link_restore_rows_def)
    with register not_data show False by (auto simp: data_indices_def)
  qed
  moreover from not_data data assms(2) have "index \<notin> register_indices sys"
    by (auto simp: register_indices_def safe_data_indices_def link_register_safe_def)
  ultimately have "index \<notin> live_indices sys"
    using no_entries no_records idle pending
    by (auto simp: live_indices_def entry_indices_def shard_record_indices_def finalize_indices_def
        delete_indices_def unresolved_data_indices_def inflight_data_indices_def)
  with minted show ?thesis by simp
qed

lemma system_step_removal_left:
  assumes "system_step participants sys sys'"
  shows "removal_left (system_removal sys')
           \<subseteq> removal_left (system_removal sys) \<union> delete_dropped (system_delete sys) \<union> cleanup_dropped sys"
proof (cases "Removal_component \<in> participants")
  case False
  with system_step_frame_locals[OF assms] show ?thesis by auto
next
  case True
  from assms True show ?thesis
  proof (cases rule: system_step.cases)
    case (removal_alone removal_after shared_after)
    from removal_alone have step: "system_removal.removal_step
                                       (system_removal sys)
                                       (removal_shared_of sys)
                                       None
                                       removal_after
                                       shared_after"
      and after: "system_removal sys' = removal_after" by auto
    from removal_step_left[OF step] after show ?thesis by auto
  next
    case (finalize_list request finalize_after removal_after)
    from finalize_list have step: "system_removal.removal_step
                                       (system_removal sys)
                                       (removal_shared_of sys)
                                       (Some (Finalize_list_received request))
                                       removal_after
                                       (removal_shared_of sys)"
      and after: "system_removal sys' = removal_after" by auto
    obtain blobs where "request = Cleanup_list blobs" by (cases request)
    with removal_step_left[OF step] after show ?thesis by auto
  next
    case (delete_list request delete_after removal_after)
    from delete_list have dstep: "delete_step
                                      (system_delete sys)
                                      (delete_view (system_common sys))
                                      (Some (Removal_emitted request))
                                      delete_after
                                      (delete_view (system_common sys))"
      and step: "system_removal.removal_step
                     (system_removal sys)
                     (removal_shared_of sys)
                     (Some (Delete_list_received request))
                     removal_after
                     (removal_shared_of sys)"
      and after: "system_removal sys' = removal_after" by auto
    obtain blobs containers where request: "request = Delete_cleanup_list blobs containers"
      by (cases request)
    from delete_step_emit_dropped[OF dstep[unfolded request]]
    have "containers \<subseteq> delete_dropped (system_delete sys)" .
    with removal_step_left[OF step[unfolded request]] after request
    show ?thesis by auto
  next
    case (repository_cleanup_list old blobs containers removal_after)
    from repository_cleanup_list have step: "system_removal.removal_step
                                                 (system_removal sys)
                                                 (removal_shared_of sys)
                                                 (Some (Delete_list_received (Delete_cleanup_list blobs containers)))
                                                 removal_after
                                                 (removal_shared_of sys)"
      and after: "system_removal sys' = removal_after"
      and ready: "repository_cleanup_ready sys old"
      and list: "repository_cleanup_removals
                     (system_store (system_common sys))
                     old
                     (safe_generation (system_sip sys))
                     (held_indices (system_sip sys))
                 =
                  (blobs, containers)"
      by auto
    from removal_step_left[OF step] after
    have "removal_left (system_removal sys') \<subseteq> removal_left (system_removal sys) \<union> containers" by simp
    moreover from ready list have "containers \<subseteq> cleanup_dropped sys" by (auto simp: cleanup_dropped_def)
    ultimately show ?thesis by blast
  qed auto
qed

lemma system_step_delete_dropped:
  assumes "system_step participants sys sys'"
  shows "delete_dropped (system_delete sys') \<subseteq> delete_dropped (system_delete sys)
         \<or> (\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
              root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_answered (Published new_generation)))
                  root_after
                  shared_after
              \<and> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              new_data)
              \<and> delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
                    delete_after
                    (delete_view (system_common sys))
              \<and> sip_step
                    (system_sip sys)
                    (Some (Receive_delete_published new_generation (delete_done_shard_generations new_data)))
                    sip_after
              \<and> sys' = sys\<lparr>
                system_root   := root_after,
                system_delete := delete_after,
                system_sip    := sip_after,
                system_common := root_inject shared_after (system_common sys)
              \<rparr>)"
  using assms
proof (cases rule: system_step.cases)
  case (delete_alone delete_after shared_after)
  from delete_alone have step: "delete_step
                                    (system_delete sys)
                                    (delete_view (system_common sys))
                                    None
                                    delete_after
                                    shared_after"
    and after: "system_delete sys' = delete_after" by auto
  from delete_step_dropped[OF step] after show ?thesis by auto
next
  case (delete_request request sip_after delete_after)
  from delete_request have step: "delete_step
                                      (system_delete sys)
                                      (delete_view (system_common sys))
                                      (Some (Delete_requested request))
                                      delete_after
                                      (delete_view (system_common sys))"
    and after: "system_delete sys' = delete_after" by auto
  from delete_step_dropped[OF step] after show ?thesis by auto
next
  case (root_request_delete request delete_after root_after)
  from root_request_delete have step: "delete_step
                                           (system_delete sys)
                                           (delete_view (system_common sys))
                                           (Some (Delete_write_sent request))
                                           delete_after
                                           (delete_view (system_common sys))"
    and after: "system_delete sys' = delete_after" by auto
  from delete_step_dropped[OF step] after show ?thesis by auto
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
  then show ?thesis by blast
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  from delete_report have step: "delete_step
                                     (system_delete sys)
                                     (delete_view (system_common sys))
                                     (Some (Delete_reported (Delete_done reported_generation reported_shards)))
                                     delete_after
                                     (delete_view (system_common sys))"
    and after: "system_delete sys' = delete_after" by auto
  from delete_step_dropped[OF step] after show ?thesis by auto
next
  case (delete_list request delete_after removal_after)
  from delete_list have step: "delete_step
                                   (system_delete sys)
                                   (delete_view (system_common sys))
                                   (Some (Removal_emitted request))
                                   delete_after
                                   (delete_view (system_common sys))"
    and after: "system_delete sys' = delete_after" by auto
  from delete_step_dropped[OF step] after show ?thesis by auto
next
  case (delete_write_failed key delete_after shared_after sip_after)
  from dc_g3_failed_delete_ends[OF delete_write_failed(2)] delete_write_failed(4)
  show ?thesis by (auto simp: delete_dropped_def)
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  from delete_fault_step_publish_failed[OF root_fail_answer_delete(4)] root_fail_answer_delete(6)
  show ?thesis by (auto simp: delete_dropped_def)
qed (auto simp: delete_dropped_def)

subsection \<open>The commit of a delete fixes the containers to drop\<close>

lemma finalize_indices_idle:
  assumes "link_finalize_slot sys" and "link_delete_slot sys"
    and "system_delete sys = Some position" and "\<not> delete_position_emitting position"
  shows "finalize_indices (system_finalize sys) = {}"
proof (cases "system_finalize sys")
  case None
  then show ?thesis by (simp add: finalize_indices_def)
next
  case (Some finalize_position)
  show ?thesis
  proof (cases "finalize_position_emitting finalize_position")
    case True
    with Some show ?thesis by (cases finalize_position) (auto simp: finalize_indices_def)
  next
    case False
    from slots_exclusive[OF assms(1,2) Some False assms(3,4)]
    show ?thesis by simp
  qed
qed

lemma shard_record_indices_entries:
  assumes "link_records_active sys"
  shows "shard_record_indices (system_shard sys) \<subseteq> entry_indices (system_sip sys)"
proof
  fix index
  assume "index \<in> shard_record_indices (system_shard sys)"
  then obtain shard shard_record where "system_shard sys (index, shard) = Some shard_record"
    by (auto simp: shard_record_indices_def)
  with assms have "\<exists>entry \<in> set (entries (system_sip sys)). has_active entry (index, shard)"
    unfolding link_records_active_def by blast
  then obtain entry where "entry \<in> set (entries (system_sip sys))"
    and "has_active entry (index, shard)" by blast
  then show "index \<in> entry_indices (system_sip sys)"
    by (auto simp: entry_indices_def has_active_def)
qed

lemma sip_step_publish_entry_indices:
  assumes "sip_step state (Some (Receive_delete_published published news)) state'"
  shows "entry_indices state' = entry_indices state"
  using assms
proof (cases rule: sip_step.cases)
  case publish_delete_snapshots
  then have eq: "entries state' = rebase_entries (safe_generation state) published (entries state)"
    by (simp add: publish_delete_state_def Let_def)
  show ?thesis
  proof (intro set_eqI iffI)
    fix index
    assume "index \<in> entry_indices state'"
    then obtain entry shard where "entry \<in> set (entries state')" "shards entry (index, shard) \<noteq> None"
      by (auto simp: entry_indices_def)
    with eq obtain other where other: "other \<in> set (entries state)" "shards other = shards entry"
      using rebase_entries_held by metis
    from other(2) \<open>shards entry (index, shard) \<noteq> None\<close>
    have "shards other (index, shard) \<noteq> None" by simp
    with other(1) show "index \<in> entry_indices state" unfolding entry_indices_def by blast
  next
    fix index
    assume "index \<in> entry_indices state"
    then obtain other shard where other: "other \<in> set (entries state)" "shards other (index, shard) \<noteq> None"
      by (auto simp: entry_indices_def)
    let ?moved = "if repository_state_id other = safe_generation state
                  then other\<lparr>repository_state_id := published\<rparr> else other"
    have "?moved \<in> set (entries state')" using eq other(1) by (auto simp: rebase_entries_def)
    moreover have "shards ?moved (index, shard) \<noteq> None" using other(2) by simp
    ultimately show "index \<in> entry_indices state'" unfolding entry_indices_def by blast
  qed
qed

lemma dropping_commit:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_records_active sys" and "link_runs_minted sys" and "link_restore_data sys"
    and "system_step participants sys sys'"
    and rstep: "root_protocol_step
                    (system_root sys)
                    (root_view (system_common sys))
                    (Some (Root_answered (Published gen)))
                    root_after
                    shared_after"
    and dstep: "delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    (Some (Delete_published (Published gen) (entry_indices (system_sip sys))))
                    delete_after
                    (delete_view (system_common sys))"
    and sipstep: "sip_step (system_sip sys) (Some (Receive_delete_published gen news)) sip_after"
    and eq: "sys' = sys\<lparr>
      system_root   := root_after,
      system_delete := delete_after,
      system_sip    := sip_after,
      system_common := root_inject shared_after (system_common sys)
    \<rparr>"
  shows "\<forall>index \<in> delete_dropped (system_delete sys').
           index \<notin> live_indices sys' \<and> index \<in> system_minted_indices sys'"
proof -
  from dstep have recv: "delete_receive_published
                             gen
                             (entry_indices (system_sip sys))
                             (system_delete sys)
                             (delete_view (system_common sys))
                             delete_after
                             (delete_view (system_common sys))"
    unfolding delete_step_def by auto
  then obtain run rewrite_map new_data where
    pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                        run
                                        rewrite_map
                                        new_data)"
    and gen_ok: "empty_repo_gen < gen"
    and stored: "delete_store (delete_view (system_common sys)) (Index_generation_blob gen)
                   = Some (Repository_data_blob new_data)"
    and pos': "delete_after = Some (Report_deleted
                                        run
                                        rewrite_map
                                        new_data
                                        gen
                                        (delete_removals
                                             run
                                             rewrite_map
                                             new_data
                                             gen
                                             (entry_indices (system_sip sys))))"
    unfolding delete_receive_published_def by blast
  from eq pos' have after: "system_delete sys' = delete_after" by simp
  have sip': "entry_indices (system_sip sys') = entry_indices (system_sip sys)"
    using eq sip_step_publish_entry_indices[OF sipstep] by simp
  have shard': "system_shard sys' = system_shard sys"
    and finalize': "system_finalize sys' = system_finalize sys"
    and restore': "system_restore sys' = system_restore sys"
    using eq by simp_all
  from root_step_published[OF rstep]
  have generation: "generation (root_metadata shared_after) = gen" .
  from root_step_store[OF rstep] stored
  have store_after: "root_store shared_after (Index_generation_blob gen) = Some (Repository_data_blob new_data)"
    by (auto simp: root_view_def delete_view_def split: if_splits)
  from eq generation store_after gen_ok
  have register': "register_indices sys' = data_indices new_data"
    by (simp add: register_indices_def safe_data_indices_def repository_data_at_def root_inject_def)
  from root_step_published_pending[OF rstep]
  have pending: "pending_generation (root_metadata shared_after) = gen" .
  have unresolved': "unresolved_data_indices (system_store (system_common sys')) (system_metadata (system_common sys')) = {}"
    using eq generation pending by (auto simp: unresolved_data_indices_def root_inject_def)
  have inflight': "inflight_data_indices (system_root sys') (system_metadata (system_common sys')) = {}"
    using eq generation pending by (auto simp: inflight_data_indices_def root_inject_def)
  have idle: "finalize_indices (system_finalize sys) = {}"
    by (rule finalize_indices_idle[OF assms(2,3) pos]) simp
  from assms(6)[unfolded link_restore_data_def, rule_format, OF root_published_not_failing[OF rstep]] pos
  have restore_ok: "restore_indices (system_restore sys) \<subseteq> data_indices new_data" by blast
  note records = shard_record_indices_entries[OF assms(4)]
  show ?thesis
  proof (intro ballI conjI)
    fix index
    assume dropped: "index \<in> delete_dropped (system_delete sys')"
    with after pos' have member: "index \<in> removed_containers new_data (run_containers run)
                                             - entry_indices (system_sip sys)"
      by (simp add: delete_dropped_def delete_removals_def)
    then have listed: "index \<in> run_containers run" and not_data: "index \<notin> data_indices new_data"
      and not_entry: "index \<notin> entry_indices (system_sip sys)"
      by (auto simp: removed_containers_def)
    from assms(5) pos listed have "index \<in> system_minted_indices sys"
      by (auto simp: link_runs_minted_def delete_run_containers_def)
    with system_step_minted_mono[OF assms(7)] show "index \<in> system_minted_indices sys'" by blast
    from not_entry records have not_record: "index \<notin> shard_record_indices (system_shard sys)" by blast
    from restore_ok not_data have not_restore: "index \<notin> restore_indices (system_restore sys)" by blast
    show "index \<notin> live_indices sys'"
      using sip' shard' finalize' restore' after pos' register' idle not_data not_entry not_record
        not_restore
      by (auto simp: live_indices_def delete_indices_def unresolved' inflight')
  qed
qed

lemma dropping_containers_initial:
  assumes "system_initial sys"
  shows "dropping_containers sys"
proof -
  from assms have "removal_records (system_removal sys) = Map.empty" and "system_delete sys = None"
    by (simp_all add: system_initial_def system_removal.removal_initial_def delete_initial_def
        delete_view_def)
  then show ?thesis by (simp add: dropping_containers_def dropping_def removal_left_def delete_dropped_def)
qed

lemma dropping_containers_step:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_register_safe sys" and "link_expected_safe sys"
    and "link_snapshot_statuses_init sys" and "link_root_data sys" and "link_records_active sys"
    and "link_runs_minted sys" and "link_restore_data sys" and "dropping_containers sys"
    and "system_step participants sys sys'" and "link_store_minted sys" and "link_restore_rows sys"
  shows "dropping_containers sys'"
proof -
  note mono = system_step_minted_mono[OF assms(12)]
  have old: "\<forall>index \<in> dropping sys.
               index \<notin> live_indices sys' \<and> index \<in> system_minted_indices sys'"
  proof (intro ballI conjI)
    fix index
    assume member: "index \<in> dropping sys"
    with assms(11) have not_live: "index \<notin> live_indices sys"
      and minted: "index \<in> system_minted_indices sys" by (auto simp: dropping_containers_def)
    from minted mono show "index \<in> system_minted_indices sys'" by blast
    show "index \<notin> live_indices sys'"
    proof
      assume "index \<in> live_indices sys'"
      from live_indices_step[OF assms(1-7) assms(12) this] not_live minted
      show False by blast
    qed
  qed
  from system_step_removal_left[OF assms(12)]
  have removal: "removal_left (system_removal sys')
                   \<subseteq> removal_left (system_removal sys) \<union> delete_dropped (system_delete sys)
                       \<union> cleanup_dropped sys" .
  have cleanup: "\<forall>index \<in> cleanup_dropped sys.
                   index \<notin> live_indices sys' \<and> index \<in> system_minted_indices sys'"
  proof (intro ballI conjI)
    fix index
    assume member: "index \<in> cleanup_dropped sys"
    from cleanup_dropped_ok[OF assms(1) assms(4) assms(8) assms(14) assms(13) member]
    have not_live: "index \<notin> live_indices sys" and minted: "index \<in> system_minted_indices sys" by blast+
    from minted mono show "index \<in> system_minted_indices sys'" by blast
    show "index \<notin> live_indices sys'"
    proof
      assume "index \<in> live_indices sys'"
      from live_indices_step[OF assms(1-7) assms(12) this] not_live minted
      show False by blast
    qed
  qed
  from system_step_delete_dropped[OF assms(12)] show ?thesis
  proof
    assume "delete_dropped (system_delete sys') \<subseteq> delete_dropped (system_delete sys)"
    with removal have "dropping sys' \<subseteq> dropping sys \<union> cleanup_dropped sys" by (auto simp: dropping_def)
    with old cleanup show ?thesis by (auto simp: dropping_containers_def)
  next
    assume "\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
              root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_answered (Published new_generation)))
                  root_after
                  shared_after
              \<and> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              new_data)
              \<and> delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
                    delete_after
                    (delete_view (system_common sys))
              \<and> sip_step
                    (system_sip sys)
                    (Some (Receive_delete_published new_generation (delete_done_shard_generations new_data)))
                    sip_after
              \<and> sys' = sys\<lparr>
                system_root   := root_after,
                system_delete := delete_after,
                system_sip    := sip_after,
                system_common := root_inject shared_after (system_common sys)
              \<rparr>"
    then obtain new_generation root_after shared_after delete_after sip_after publish_run publish_rewrite publish_data where
      rstep: "root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_answered (Published new_generation)))
                  root_after
                  shared_after"
      and dstep: "delete_step
                      (system_delete sys)
                      (delete_view (system_common sys))
                      (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
                      delete_after
                      (delete_view (system_common sys))"
      and pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              publish_run
                                              publish_rewrite
                                              publish_data)"
      and sip: "sip_step
                    (system_sip sys)
                    (Some (Receive_delete_published new_generation (delete_done_shard_generations publish_data)))
                    sip_after"
      and eq: "sys' = sys\<lparr>
        system_root   := root_after,
        system_delete := delete_after,
        system_sip    := sip_after,
        system_common := root_inject shared_after (system_common sys)
      \<rparr>" by blast
    from dropping_commit[OF assms(1,2,3,8,9,10,12) rstep dstep sip eq]
    have commit: "\<forall>index \<in> delete_dropped (system_delete sys').
                    index \<notin> live_indices sys' \<and> index \<in> system_minted_indices sys'" .
    from eq have "removal_left (system_removal sys') = removal_left (system_removal sys)" by simp
    then have "dropping sys' \<subseteq> dropping sys \<union> delete_dropped (system_delete sys')"
      by (auto simp: dropping_def)
    with old commit show ?thesis by (auto simp: dropping_containers_def)
  qed
qed

lemma dropping_containers_live_containers:
  assumes "dropping_containers sys"
  shows "live_containers sys"
  using assms
  by (auto simp: live_containers_def dropping_containers_def dropping_def removal_left_def live_indices_def)

end
