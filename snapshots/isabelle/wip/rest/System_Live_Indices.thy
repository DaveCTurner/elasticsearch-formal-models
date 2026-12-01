theory System_Live_Indices
  imports "System_Generation_Step"
begin

section \<open>The indices a finalize or a delete names are live indices\<close>

text \<open>
  The indices that a finalize or a delete names after a step were named before the step: by the
  entries (the results of the snapshot a finalize starts with), by the register (the data both
  read at the generation they expect, which is the register's), or by the operation itself.
\<close>

lemma sip_step_send_finalize_entry:
  assumes "sip_step
               state
               (Some (Send_finalize_request (Finalize_start snapshot_id expected request_results)))
               state'"
  shows "\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id
                                       \<and> request_results = entry_shard_results entry"
  using assms by (cases rule: sip_step.cases) auto

lemma finalizer_step_live:
  assumes "link_finalize_slot sys" and "link_delete_slot sys" and "link_register_safe sys"
    and "link_expected_safe sys"
    and "finalizer_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             event
             local'
             shared'"
    and "\<forall>snapshot_id expected request_results. event = Some (Finalize_requested (Finalize_start
                                                                                      snapshot_id
                                                                                      expected
                                                                                      request_results))
           \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                       \<and> request_results = entry_shard_results entry)"
  shows "finalize_indices local' \<subseteq> live_indices sys"
proof
  fix index
  assume "index \<in> finalize_indices local'"
  with finalizer_step_indices[OF assms(5)] have
    "index \<in> finalize_indices (system_finalize sys)
     \<or> (\<exists>snapshot_id expected request_results shard. system_finalize sys = None
                                                     \<and> event = Some (Finalize_requested (Finalize_start
                                                                                             snapshot_id
                                                                                             expected
                                                                                             request_results))
                                                     \<and> request_results (index, shard) \<noteq> None)
     \<or> (\<exists>snapshot_id results expected. system_finalize sys = Some (Read_existing_data
                                                                       snapshot_id
                                                                       results
                                                                       expected)
                                       \<and> index \<in> safe_data_indices (finalize_store (finalize_view (system_common sys))) expected)"
    by blast
  then show "index \<in> live_indices sys"
  proof (elim disjE exE conjE)
    assume "index \<in> finalize_indices (system_finalize sys)"
    then show ?thesis by (simp add: live_indices_def)
  next
    fix snapshot_id expected request_results shard
    assume "event = Some (Finalize_requested (Finalize_start snapshot_id expected request_results))"
      and results: "request_results (index, shard) \<noteq> None"
    from assms(6) this(1) obtain entry where member: "entry \<in> set (entries (system_sip sys))"
      and named: "request_results = entry_shard_results entry" by blast
    from results named have "shards entry (index, shard) \<noteq> None"
      by (auto simp: entry_shard_results_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
    with member show ?thesis by (auto simp: live_indices_def entry_indices_def)
  next
    fix snapshot_id results expected
    assume position: "system_finalize sys = Some (Read_existing_data snapshot_id results expected)"
      and "index \<in> safe_data_indices (finalize_store (finalize_view (system_common sys))) expected"
    from expected_is_register_generation(1)[OF assms(3,4) position] this
    show ?thesis by (simp add: live_indices_def register_indices_def finalize_view_def)
  qed
qed

lemma delete_step_live:
  assumes "link_finalize_slot sys" and "link_delete_slot sys" and "link_register_safe sys"
    and "link_expected_safe sys"
    and "delete_step (system_delete sys) (delete_view (system_common sys)) event local' shared'"
  shows "delete_indices local' \<subseteq> live_indices sys"
proof
  fix index
  assume "index \<in> delete_indices local'"
  with delete_step_indices[OF assms(5)] have
    "index \<in> delete_indices (system_delete sys)
     \<or> (\<exists>targets expected root_blobs. system_delete sys = Some (Read_old_data
                                                                    targets
                                                                    expected
                                                                    root_blobs)
                                      \<and> index \<in> safe_data_indices (delete_store (delete_view (system_common sys))) expected)"
    by blast
  then show "index \<in> live_indices sys"
  proof (elim disjE exE conjE)
    assume "index \<in> delete_indices (system_delete sys)"
    then show ?thesis by (simp add: live_indices_def)
  next
    fix targets expected root_blobs
    assume position: "system_delete sys = Some (Read_old_data targets expected root_blobs)"
      and "index \<in> safe_data_indices (delete_store (delete_view (system_common sys))) expected"
    from expected_is_register_generation(2)[OF assms(3,4) position] this
    show ?thesis by (simp add: live_indices_def register_indices_def delete_view_def)
  qed
qed


lemma system_step_finalizer:
  assumes "system_step participants sys sys'"
  shows "system_finalize sys' = system_finalize sys
         \<or> (\<exists>event shared'.
              finalizer_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  event
                  (system_finalize sys')
                  shared'
              \<and> (\<forall>snapshot_id expected request_results.
                   event = Some (Finalize_requested (Finalize_start
                                                         snapshot_id
                                                         expected
                                                         request_results))
                   \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                               \<and> request_results = entry_shard_results entry)))
         \<or> (system_finalize sys' = None)"
  using assms
proof (cases rule: system_step.cases)
  case (finalize_request request sip_after finalize_after)
  obtain snapshot_id expected request_results where request: "request = Finalize_start
                                                                            snapshot_id
                                                                            expected
                                                                            request_results"
    by (cases request)
  from sip_step_send_finalize_entry[OF finalize_request(2)[unfolded request]]
  show ?thesis using finalize_request request by auto
next
  case (finalize_write_failed failed_id finalize_after shared_after sip_after)
  then have none: "finalize_after = None" using finalizer_fault_step_failure_ends by blast
  with finalize_write_failed show ?thesis by auto
next
  case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
  then have "finalize_after = None" using finalizer_fault_step_publish_failed by blast
  with root_fail_answer_finalize show ?thesis by auto
next
  case (finalize_alone finalize_after shared_after)
  then show ?thesis by auto
next
  case (root_request_finalize request finalize_after root_after)
  then show ?thesis by auto
next
  case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
  then show ?thesis by auto
next
  case (finalize_list request finalize_after removal_after)
  then show ?thesis by auto
qed auto

lemma system_step_deleter:
  assumes "system_step participants sys sys'"
  shows "system_delete sys' = system_delete sys
         \<or> (\<exists>event shared'.
              delete_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  event
                  (system_delete sys')
                  shared')
         \<or> system_delete sys' = None"
  using assms
proof (cases rule: system_step.cases)
  case (delete_alone delete_after shared_after)
  then show ?thesis by auto
next
  case (delete_request request sip_after delete_after)
  then show ?thesis by auto
next
  case (root_request_delete request delete_after root_after)
  then show ?thesis by auto
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
  then show ?thesis by auto
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  then show ?thesis by auto
next
  case (delete_write_failed key delete_after shared_after sip_after)
  then have "delete_after = None" using dc_g3_failed_delete_ends by blast
  with delete_write_failed show ?thesis by simp
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  then have "delete_after = None" using delete_fault_step_publish_failed by blast
  with root_fail_answer_delete show ?thesis by simp
next
  case (delete_list request delete_after removal_after)
  then show ?thesis by auto
qed auto

text \<open>
  The indices of the data of the writes in flight after a step were live before it: the write was in
  flight (and above the safe generation, which only grows), or it is the write that failed in the
  step (its data is the data an operation awaits, or the data at the safe generation).
\<close>

lemma inflight_data_indices_step:
  assumes "system_guarantee sys" and "link_root_data sys" and "system_step participants sys sys'"
    and "index \<in> inflight_data_indices (system_root sys') (system_metadata (system_common sys'))"
  shows "index \<in> live_indices sys"
proof -
  from assms(4) obtain root_generation data where
    flight': "(root_generation, data) \<in> root_inflight (system_root sys')"
    and range: "generation (system_metadata (system_common sys')) < root_generation"
    and member: "index \<in> data_indices data"
    by (auto simp: inflight_data_indices_def)
  from system_step_generation_mono[OF assms(1,3)] range
  have above: "generation (system_metadata (system_common sys)) < root_generation" by simp
  from system_step_inflight[OF assms(1,3) flight']
  show ?thesis
  proof (elim disjE)
    assume flight: "(root_generation, data) \<in> root_inflight (system_root sys)"
    from assms(1) have "inflight_roots_below (system_root sys) (root_view (system_common sys))"
      by (simp add: system_guarantee_def root_fault_clauses_def root_inflight_ok_def)
    then have "root_generation \<le> pending_generation (system_metadata (system_common sys))"
      using flight unfolding inflight_roots_below_def root_view_def by auto
    with flight above member show ?thesis
      by (auto simp: live_indices_def inflight_data_indices_def)
  next
    assume "\<exists>operation. root_operation (system_root sys) = Some operation
                        \<and> root_write_data operation = Some data"
    then obtain operation where operation: "root_operation (system_root sys) = Some operation"
      and written: "root_write_data operation = Some data" by blast
    from assms(2)[unfolded link_root_data_def, rule_format, OF operation written] member
    show ?thesis by (auto simp: live_indices_def finalize_indices_def delete_indices_def)
  next
    assume "repository_data_at (system_store (system_common sys))
              (generation (system_metadata (system_common sys))) = Some data"
    with member show ?thesis
      by (auto simp: live_indices_def register_indices_def safe_data_indices_def)
  qed
qed

text \<open>
  The live indices of the system do not grow except by the indices of a create that are fresh, or the
  ones that were already named by the data (the guard of the create).
\<close>

lemma live_indices_step:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_register_safe sys" and "link_expected_safe sys"
    and "link_snapshot_statuses_init sys" and "link_root_data sys"
    and "system_step participants sys sys'" and "index \<in> live_indices sys'"
  shows "index \<in> live_indices sys
         \<or> (index \<notin> system_minted_indices sys \<and> index \<in> system_minted_indices sys')"
proof -
  from assms(9) have "index \<in> entry_indices (system_sip sys')
                      \<or> index \<in> shard_record_indices (system_shard sys')
                      \<or> index \<in> finalize_indices (system_finalize sys')
                      \<or> index \<in> delete_indices (system_delete sys')
                      \<or> index \<in> restore_indices (system_restore sys')
                      \<or> index \<in> register_indices sys'
                      \<or> index \<in> unresolved_data_indices (system_store (system_common sys'))
                                                           (system_metadata (system_common sys'))
                      \<or> index \<in> inflight_data_indices (system_root sys') (system_metadata (system_common sys'))"
    by (simp add: live_indices_def)
  then show ?thesis
  proof (elim disjE)
    assume "index \<in> entry_indices (system_sip sys')"
    from live_indices_entries[OF assms(8) this assms(4)[unfolded link_register_safe_def]]
    show ?thesis by (auto simp: live_indices_def)
  next
    assume "index \<in> shard_record_indices (system_shard sys')"
    from live_indices_records[OF assms(6,8) this] show ?thesis by (auto simp: live_indices_def)
  next
    assume "index \<in> finalize_indices (system_finalize sys')"
    from system_step_finalizer[OF assms(8)] show ?thesis
    proof (elim disjE)
      assume "system_finalize sys' = system_finalize sys"
      with \<open>index \<in> finalize_indices (system_finalize sys')\<close>
      show ?thesis by (simp add: live_indices_def)
    next
      assume "\<exists>event shared'. finalizer_step
                                  (system_finalize sys)
                                  (finalize_view (system_common sys))
                                  event
                                  (system_finalize sys')
                                  shared'
                              \<and> (\<forall>snapshot_id expected request_results.
                                   event = Some (Finalize_requested (Finalize_start
                                                                         snapshot_id
                                                                         expected
                                                                         request_results))
                                   \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                                               \<and> request_results = entry_shard_results entry))"
      then obtain event shared' where "finalizer_step
                                           (system_finalize sys)
                                           (finalize_view (system_common sys))
                                           event
                                           (system_finalize sys')
                                           shared'"
        and "\<forall>snapshot_id expected request_results.
                   event = Some (Finalize_requested (Finalize_start
                                                         snapshot_id
                                                         expected
                                                         request_results))
                   \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                               \<and> request_results = entry_shard_results entry)" by blast
      from finalizer_step_live[OF assms(2,3,4,5) this] \<open>index \<in> finalize_indices (system_finalize sys')\<close>
      show ?thesis by auto
    next
      assume "system_finalize sys' = None"
      with \<open>index \<in> finalize_indices (system_finalize sys')\<close>
      show ?thesis by (simp add: finalize_indices_def)
    qed
  next
    assume "index \<in> delete_indices (system_delete sys')"
    from system_step_deleter[OF assms(8)] show ?thesis
    proof (elim disjE)
      assume "system_delete sys' = system_delete sys"
      with \<open>index \<in> delete_indices (system_delete sys')\<close>
      show ?thesis by (simp add: live_indices_def)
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
      from delete_step_live[OF assms(2,3,4,5) this] \<open>index \<in> delete_indices (system_delete sys')\<close>
      show ?thesis by auto
    next
    assume "system_delete sys' = None"
    with \<open>index \<in> delete_indices (system_delete sys')\<close>
    show ?thesis by (simp add: delete_indices_def)
    qed
  next
    assume "index \<in> restore_indices (system_restore sys')"
    from live_indices_restores[OF assms(8) this assms(4)[unfolded link_register_safe_def]]
    show ?thesis by (auto simp: live_indices_def)
  next
    assume "index \<in> register_indices sys'"
    from register_indices_step[OF assms(1,7,8)] this
    show ?thesis by (auto simp: live_indices_def)
  next
    assume "index \<in> unresolved_data_indices (system_store (system_common sys'))
                                              (system_metadata (system_common sys'))"
    from unresolved_data_indices_step[OF assms(1,7,8)] this
    show ?thesis by (auto simp: live_indices_def)
  next
    assume "index \<in> inflight_data_indices (system_root sys') (system_metadata (system_common sys'))"
    from inflight_data_indices_step[OF assms(1,7,8) this]
    show ?thesis by simp
  qed
qed


subsection \<open>The links of the containers\<close>

definition container_links :: "system \<Rightarrow> bool"
  where "container_links sys =
    (link_snapshot_statuses_init sys
     \<and> link_root_data sys
     \<and> link_register_safe sys
     \<and> link_expected_safe sys
     \<and> link_root_requested sys)"

lemma container_links_initial:
  assumes "system_initial sys"
  shows "container_links sys"
  using assms
  by (simp add: container_links_def link_snapshot_statuses_init_initial link_root_data_initial
      link_register_safe_initial link_expected_safe_initial link_root_requested_initial)

lemma container_links_step:
  assumes "system_guarantee sys" and "snapshot_links sys" and "container_links sys"
    and "system_step participants sys sys'"
  shows "container_links sys'"
proof -
  from assms(2) have created: "live_entries_created sys" and finalize_slot: "link_finalize_slot sys"
    and delete_slot: "link_delete_slot sys"
    by (simp_all add: snapshot_links_def)
  from assms(3) have statuses: "link_snapshot_statuses_init sys" and data: "link_root_data sys"
    and register: "link_register_safe sys"
    and expected: "link_expected_safe sys" and requested: "link_root_requested sys"
    by (simp_all add: container_links_def)
  show ?thesis
    unfolding container_links_def
    using link_snapshot_statuses_init_step[OF statuses assms(4)] link_root_data_step[OF data assms(4)]
      link_register_safe_step[OF assms(1) register assms(4)]
      link_expected_safe_step[OF finalize_slot delete_slot expected assms(4) requested]
      link_root_requested_step[OF requested assms(4)]
    by blast
qed

end
