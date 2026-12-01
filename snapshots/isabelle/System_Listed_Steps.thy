theory System_Listed_Steps
  imports System_Listed_Footprints
begin

section \<open>The footprints after a step, per component\<close>

text \<open>
  The shape of a step by the component that moves, and for each component the blobs its footprint
  has after the step: they were protected before, or they are of the kinds of @{text newly_ok}.
\<close>

subsection \<open>The shape of a step by the component that moves\<close>

lemma system_step_shard_cases:
  assumes "system_step participants sys sys'" and "Shard_component \<in> participants"
  shows "(\<exists>shared'. shard_snapshotter_step
                        (system_shard sys)
                        (shard_view (system_common sys))
                        None
                        (system_shard sys')
                        shared'
                    \<and> system_common sys' = shard_inject shared' (system_common sys)
                    \<and> system_sip sys' = system_sip sys)
         \<or> (\<exists>result shared'. shard_snapshotter_step
                                 (system_shard sys)
                                 (shard_view (system_common sys))
                                 (Some result)
                                 (system_shard sys')
                                 shared'
                             \<and> system_common sys' = shard_inject shared' (system_common sys))"
  using assms by (cases rule: system_step.cases) auto

text \<open>
  The adoption of the resolved generation raises the safe generation to a generation of the root blobs
  above it, so what the root protects (the kept roots, the data at the safe generation, the unresolved
  data and the references of the write in flight) does not grow.
\<close>

lemma root_protects_adopt:
  assumes "root_adopt_step local shared local' shared'"
  shows "root_protects local' shared' \<subseteq> root_protects local shared"
proof
  fix blob_name
  assume member: "blob_name \<in> root_protects local' shared'"
  from root_adopt_step_unfold[OF assms] obtain candidate metadata' where
    eq: "(True, metadata') = resolve_generation_task candidate (root_metadata shared)"
    and sh: "shared' = shared\<lparr>root_metadata := metadata'\<rparr>" by blast
  from eq have bounds: "generation (root_metadata shared) \<le> candidate
                        \<and> candidate \<le> pending_generation (root_metadata shared)"
    and meta: "metadata' = (root_metadata shared)\<lparr>generation := candidate\<rparr>"
    unfolding resolve_generation_task_def by (auto split: if_splits)
  have refs: "root_write_references (root_store shared') (root_operation local') = {}"
  proof (cases "root_operation local'")
    case None
    then show ?thesis by (simp add: root_write_references_def)
  next
    case (Some operation)
    from root_adopt_step_no_data[OF assms Some] show ?thesis
      using Some by (simp add: root_write_references_def)
  qed
  have store: "root_store shared' = root_store shared" using sh by simp
  from member show "blob_name \<in> root_protects local shared"
    unfolding root_protects_def
  proof (elim UnE)
    assume "blob_name \<in> root_kept_roots (generation (root_metadata shared'))"
    with sh meta bounds show "blob_name \<in> root_kept_roots (generation (root_metadata shared))
        \<union> safe_generation_blobs (root_store shared) (generation (root_metadata shared))
        \<union> unresolved_blobs (root_store shared) (root_metadata shared)
        \<union> inflight_blobs local (root_store shared) (root_metadata shared)
        \<union> root_write_references (root_store shared) (root_operation local)"
      by (auto simp: root_kept_roots_def)
  next
    assume safe: "blob_name \<in> safe_generation_blobs (root_store shared') (generation (root_metadata shared'))"
    show "blob_name \<in> root_kept_roots (generation (root_metadata shared))
        \<union> safe_generation_blobs (root_store shared) (generation (root_metadata shared))
        \<union> unresolved_blobs (root_store shared) (root_metadata shared)
        \<union> inflight_blobs local (root_store shared) (root_metadata shared)
        \<union> root_write_references (root_store shared) (root_operation local)"
    proof (cases "candidate = generation (root_metadata shared)")
      case True
      with safe sh meta show ?thesis by auto
    next
      case False
      with bounds have "generation (root_metadata shared) < candidate" by simp
      with bounds safe sh meta store show ?thesis
        by (auto simp: unresolved_blobs_def)
    qed
  next
    assume "blob_name \<in> unresolved_blobs (root_store shared') (root_metadata shared')"
    then obtain above where above: "candidate < above" "above \<le> pending_generation (root_metadata shared)"
      and "blob_name \<in> safe_generation_blobs (root_store shared) above"
      using sh meta store by (auto simp: unresolved_blobs_def)
    with bounds have "generation (root_metadata shared) < above" by simp
    with above \<open>blob_name \<in> safe_generation_blobs (root_store shared) above\<close>
    show "blob_name \<in> root_kept_roots (generation (root_metadata shared))
        \<union> safe_generation_blobs (root_store shared) (generation (root_metadata shared))
        \<union> unresolved_blobs (root_store shared) (root_metadata shared)
        \<union> inflight_blobs local (root_store shared) (root_metadata shared)
        \<union> root_write_references (root_store shared) (root_operation local)"
      unfolding unresolved_blobs_def by blast
  next
    assume "blob_name \<in> inflight_blobs local' (root_store shared') (root_metadata shared')"
    then obtain root_generation data where
      range: "generation (root_metadata shared') < root_generation
              \<and> root_generation \<le> pending_generation (root_metadata shared')"
      and flight: "(root_generation, data) \<in> root_inflight local'"
      and reach: "blob_name \<in> reachable_blobs (root_store shared') data"
      by (auto simp: inflight_blobs_def)
    from root_adopt_step_inflight[OF assms] flight
    have flight0: "(root_generation, data) \<in> root_inflight local"
      by simp
    from range sh meta bounds have "generation (root_metadata shared) < root_generation
                                    \<and> root_generation \<le> pending_generation (root_metadata shared)" by auto
    with flight0 reach store show "blob_name \<in> root_kept_roots (generation (root_metadata shared))
        \<union> safe_generation_blobs (root_store shared) (generation (root_metadata shared))
        \<union> unresolved_blobs (root_store shared) (root_metadata shared)
        \<union> inflight_blobs local (root_store shared) (root_metadata shared)
        \<union> root_write_references (root_store shared) (root_operation local)"
      by (auto simp: inflight_blobs_def)
  next
    assume "blob_name \<in> root_write_references (root_store shared') (root_operation local')"
    with refs have False by simp
    then show "blob_name \<in> root_kept_roots (generation (root_metadata shared))
        \<union> safe_generation_blobs (root_store shared) (generation (root_metadata shared))
        \<union> unresolved_blobs (root_store shared) (root_metadata shared)
        \<union> inflight_blobs local (root_store shared) (root_metadata shared)
        \<union> root_write_references (root_store shared) (root_operation local)"
      by simp
  qed
qed

lemma system_step_finalize_cases:
  assumes "system_step participants sys sys'" and "Finalize_component \<in> participants"
    and "\<not> restarted sys sys'"
  shows "(\<exists>shared'. finalizer_step
                        (system_finalize sys)
                        (finalize_view (system_common sys))
                        None
                        (system_finalize sys')
                        shared'
                    \<and> system_common sys' = finalize_inject shared' (system_common sys)
                    \<and> Root_component \<notin> participants)
         \<or> (\<exists>request. finalizer_step
                          (system_finalize sys)
                          (finalize_view (system_common sys))
                          (Some (Finalize_requested request))
                          (system_finalize sys')
                          (finalize_view (system_common sys))
                      \<and> system_common sys' = system_common sys
                      \<and> Root_component \<notin> participants
                      \<and> sip_step
                            (system_sip sys)
                            (Some (Send_finalize_request request))
                            (system_sip sys'))
         \<or> (\<exists>request. finalizer_step
                          (system_finalize sys)
                          (finalize_view (system_common sys))
                          (Some (Root_write_sent request))
                          (system_finalize sys')
                          (finalize_view (system_common sys))
                      \<and> system_common sys' = system_common sys
                      \<and> Root_component \<in> participants)
         \<or> (\<exists>result shared'. finalizer_step
                                 (system_finalize sys)
                                 (finalize_view (system_common sys))
                                 (Some (Root_published result))
                                 (system_finalize sys')
                                 (finalize_view (system_common sys))
                             \<and> root_protocol_step
                                   (system_root sys)
                                   (root_view (system_common sys))
                                   (Some (Root_answered result))
                                   (system_root sys')
                                   shared'
                             \<and> system_common sys' = root_inject shared' (system_common sys))
         \<or> (\<exists>failed_id shared'. finalizer_fault_step
                                    (system_finalize sys)
                                    (finalize_view (system_common sys))
                                    (Some (Finalize_failure_reported failed_id))
                                    (system_finalize sys')
                                    shared'
                                \<and> system_common sys' = finalize_inject shared' (system_common sys)
                                \<and> Root_component \<notin> participants)
         \<or> (finalizer_fault_step
                (system_finalize sys)
                (finalize_view (system_common sys))
                (Some (Root_published Publish_failed))
                (system_finalize sys')
                (finalize_view (system_common sys))
            \<and> system_common sys' = system_common sys)
         \<or> system_takeover sys sys'
         \<or> Removal_component \<in> participants"
  using assms by (cases rule: system_step.cases) (auto simp: restarted_def)

lemma system_step_delete_cases:
  assumes "system_step participants sys sys'" and "Delete_component \<in> participants"
    and "\<not> restarted sys sys'"
  shows "(\<exists>shared'. delete_step
                        (system_delete sys)
                        (delete_view (system_common sys))
                        None
                        (system_delete sys')
                        shared'
                    \<and> system_common sys' = delete_inject shared' (system_common sys)
                    \<and> Root_component \<notin> participants)
         \<or> (\<exists>request. delete_step
                          (system_delete sys)
                          (delete_view (system_common sys))
                          (Some (Delete_requested request))
                          (system_delete sys')
                          (delete_view (system_common sys))
                      \<and> system_common sys' = system_common sys
                      \<and> Root_component \<notin> participants)
         \<or> (\<exists>request. delete_step
                          (system_delete sys)
                          (delete_view (system_common sys))
                          (Some (Delete_write_sent request))
                          (system_delete sys')
                          (delete_view (system_common sys))
                      \<and> system_common sys' = system_common sys
                      \<and> Root_component \<in> participants)
         \<or> (\<exists>result preserved shared'. delete_step
                                           (system_delete sys)
                                           (delete_view (system_common sys))
                                           (Some (Delete_published result preserved))
                                           (system_delete sys')
                                           (delete_view (system_common sys))
                                       \<and> root_protocol_step
                                             (system_root sys)
                                             (root_view (system_common sys))
                                             (Some (Root_answered result))
                                             (system_root sys')
                                             shared'
                                       \<and> system_common sys' = root_inject shared' (system_common sys))
         \<or> (\<exists>response. delete_step
                           (system_delete sys)
                           (delete_view (system_common sys))
                           (Some (Delete_reported response))
                           (system_delete sys')
                           (delete_view (system_common sys))
                       \<and> system_common sys' = system_common sys
                       \<and> Root_component \<notin> participants)
         \<or> (\<exists>key shared'. delete_write_shard_generation_failed
                              key
                              (system_delete sys)
                              (delete_view (system_common sys))
                              (system_delete sys')
                              shared'
                          \<and> system_common sys' = delete_inject shared' (system_common sys)
                          \<and> Root_component \<notin> participants)
         \<or> (\<exists>preserved. delete_fault_step
                            (system_delete sys)
                            (delete_view (system_common sys))
                            (Some (Delete_published Publish_failed preserved))
                            (system_delete sys')
                            (delete_view (system_common sys))
                        \<and> system_common sys' = system_common sys)
         \<or> system_takeover sys sys'
         \<or> Removal_component \<in> participants"
  using assms
proof (cases rule: system_step.cases)
  case (delete_write_failed key delete_after shared_after sip_after)
  have "\<exists>key shared'. delete_write_shard_generation_failed
                          key
                          (system_delete sys)
                          (delete_view (system_common sys))
                          (system_delete sys')
                          shared'
                      \<and> system_common sys' = delete_inject shared' (system_common sys)
                      \<and> Root_component \<notin> participants"
    using delete_write_failed
    by (intro exI[of _ key] exI[of _ shared_after] conjI) auto
  then show ?thesis by blast
qed (auto simp: restarted_def)

lemma system_step_restore_cases':
  assumes "system_step participants sys sys'" and "Restore_component \<in> participants"
    and "\<not> restarted sys sys'"
  shows "(\<exists>shared'. restore_step
                        (system_restore sys)
                        (restore_view (system_common sys))
                        None
                        (system_restore sys')
                        shared'
                    \<and> system_common sys' = restore_inject shared' (system_common sys))
         \<or> (\<exists>marker. restore_step
                         (system_restore sys)
                         (restore_view (system_common sys))
                         (Some (Restore_marker_sent marker))
                         (system_restore sys')
                         (restore_view (system_common sys))
                     \<and> restore_starts_safe sys (system_restore sys')
                     \<and> Root_component \<notin> participants
                     \<and> system_common sys' = system_common sys)"
  using assms by (cases rule: system_step.cases) (auto simp: restarted_def)


subsection \<open>Each footprint after a step\<close>

lemma shard_part:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys" and live': "live_set sys'"
    and step: "system_step participants sys sys'"
    and member: "blob_name \<in> shard_protects (system_shard sys') (shard_view (system_common sys'))"
  shows "blob_name \<in> system_protected (removal_shared_of sys) \<or> newly_ok sys sys' blob_name"
proof (cases "Shard_component \<in> participants")
  case False
  from shard_protects_unmoved[OF reachable guarantee live step False] member
  have "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))" by simp
  then show ?thesis by (simp add: system_protected_views)
next
  case True
  from guarantee have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from system_step_shard_cases[OF step True] show ?thesis
  proof
    assume "\<exists>shared'. shard_snapshotter_step
                          (system_shard sys)
                          (shard_view (system_common sys))
                          None
                          (system_shard sys')
                          shared'
                      \<and> system_common sys' = shard_inject shared' (system_common sys)
                      \<and> system_sip sys' = system_sip sys"
    then obtain shared' where "shard_snapshotter_step
                                   (system_shard sys)
                                   (shard_view (system_common sys))
                                   None
                                   (system_shard sys')
                                   shared'"
      "system_common sys' = shard_inject shared' (system_common sys)" "system_sip sys' = system_sip sys" by blast
    from shard_alone_new[OF guarantee live live' this member]
    show ?thesis by (auto simp: system_protected_views)
  next
    assume "\<exists>result shared'. shard_snapshotter_step
                                 (system_shard sys)
                                 (shard_view (system_common sys))
                                 (Some result)
                                 (system_shard sys')
                                 shared'
                             \<and> system_common sys' = shard_inject shared' (system_common sys)"
    then obtain result shared' where "shard_snapshotter_step
                                          (system_shard sys)
                                          (shard_view (system_common sys))
                                          (Some result)
                                          (system_shard sys')
                                          shared'"
      and common: "system_common sys' = shard_inject shared' (system_common sys)" by blast
    then have "(\<exists>snapshot index shard new. report_shard_result
                                               snapshot
                                               index
                                               shard
                                               new
                                               (system_shard sys)
                                               (shard_view (system_common sys))
                                               (system_shard sys')
                                               shared')
               \<or> (\<exists>snapshot index shard. fail_shard_snapshot
                                             snapshot
                                             index
                                             shard
                                             (system_shard sys)
                                             (shard_view (system_common sys))
                                             (system_shard sys')
                                             shared')"
      unfolding shard_snapshotter_step_def by blast
    then have sub: "shard_protects (system_shard sys') shared'
        \<subseteq> shard_protects (system_shard sys) (shard_view (system_common sys))"
      using shard_protects_report shard_protects_fail[OF shard_g] by blast
    have "shard_view (system_common sys') = shared'" by (simp add: common shard_view_inject)
    with member sub show ?thesis by (auto simp: system_protected_views)
  qed
qed


lemma finalize_send_new_data:
  assumes guarantee: "finalizer_guarantee local shared"
    and send: "finalize_send_write_index_gen new_data expected local shared local' shared'"
  shows "reachable_blobs (finalize_store shared) new_data \<subseteq> finalize_protects local shared"
proof -
  from send obtain snapshot results existing metas where
    "local' = Some (Finalizer_Contract.Await_publication snapshot expected existing new_data)" "shared' = shared"
    by (auto simp: finalize_send_write_index_gen_def)
  then have "reachable_blobs (finalize_store shared) new_data \<subseteq> finalize_protects local' shared'"
    by (auto simp: finalize_protects_def finalize_position_footprint_def)
  with finalize_protects_send_write_index_gen[OF send guarantee]
  show ?thesis by blast
qed

lemma delete_send_new_data:
  assumes guarantee: "delete_guarantee local shared"
    and send: "delete_send_write_index_gen new_data expected local shared local' shared'"
  shows "reachable_blobs (delete_store shared) new_data \<subseteq> delete_protects local shared"
proof -
  from send obtain run rewrite_map where
    "local' = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)" "shared' = shared"
    by (auto simp: delete_send_write_index_gen_def)
  then have "reachable_blobs (delete_store shared) new_data \<subseteq> delete_protects local' shared'"
    by (auto simp: delete_protects_def delete_position_footprint_def)
  with delete_protects_send_write_index_gen[OF send guarantee]
  show ?thesis by blast
qed

lemma root_protects_takeover:
  "root_protects (local\<lparr>
    root_operation := None,
    root_inflight  := root_inflight local \<union> takeover_inflight local
  \<rparr>) shared
   \<subseteq> root_protects local shared"
  by (cases "root_operation local")
     (auto simp: root_protects_def inflight_blobs_def root_write_references_def takeover_inflight_def
       split: root_write.splits option.splits)

lemma root_part:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys" and live': "live_set sys'"
    and step: "system_step participants sys sys'"
    and member: "blob_name \<in> root_protects (system_root sys') (root_view (system_common sys'))"
  shows "blob_name \<in> system_protected (removal_shared_of sys) \<or> newly_ok sys sys' blob_name"
proof (cases "Root_component \<in> participants")
  case False
  from root_protects_unmoved[OF reachable guarantee step False] member
  have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" by simp
  then show ?thesis by (simp add: system_protected_views)
next
  case True
  from guarantee have below: "inflight_roots_below (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_clauses_def root_inflight_ok_def)
  from guarantee have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    and finalize_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    and delete_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from system_step_root_cases[OF step True] show ?thesis
  proof (elim disjE exE conjE)
    fix shared'
    assume "root_protocol_step
                (system_root sys)
                (root_view (system_common sys))
                None
                (system_root sys')
                shared'"
      and common: "system_common sys' = root_inject shared' (system_common sys)"
    have view': "root_view (system_common sys') = shared'" by (simp add: common root_view_inject)
    have "blob_name \<in> root_protects (system_root sys') shared'" using member by (simp add: view')
    from subsetD[OF root_step_new[OF root_g below \<open>root_protocol_step _ _ None _ _\<close>] this]
    have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" by simp
    then show ?thesis by (simp add: system_protected_views)
  next
    fix shared'
    assume fstep: "root_fault_alone_step
                       (system_root sys)
                       (root_view (system_common sys))
                       (system_root sys')
                       shared'"
      and common: "system_common sys' = root_inject shared' (system_common sys)"
    have view': "root_view (system_common sys') = shared'" by (simp add: common root_view_inject)
    have "blob_name \<in> root_protects (system_root sys') shared'" using member by (simp add: view')
    from guarantee have "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
      by (simp add: system_guarantee_def root_fault_guarantee_iff)
    from subsetD[OF root_protects_fault_alone[OF this fstep] \<open>blob_name \<in> root_protects (system_root sys') shared'\<close>]
    have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" by simp
    then show ?thesis by (simp add: system_protected_views)
  next
    fix shared'
    assume astep: "root_adopt_step
                       (system_root sys)
                       (root_view (system_common sys))
                       (system_root sys')
                       shared'"
      and common: "system_common sys' = root_inject shared' (system_common sys)"
    have view': "root_view (system_common sys') = shared'" by (simp add: common root_view_inject)
    have "blob_name \<in> root_protects (system_root sys') shared'" using member by (simp add: view')
    from subsetD[OF root_protects_adopt[OF astep] this]
    have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" by simp
    then show ?thesis by (simp add: system_protected_views)
  next
    fix request
    assume rstep: "root_protocol_step
                       (system_root sys)
                       (root_view (system_common sys))
                       (Some (Root_requested request))
                       (system_root sys')
                       (root_view (system_common sys))"
      and common: "system_common sys' = system_common sys"
      and sender: "either (finalizer_step
                               (system_finalize sys)
                               (finalize_view (system_common sys))
                               (Some (Root_write_sent request))
                               (system_finalize sys')
                               (finalize_view (system_common sys)))
                   (delete_step
                        (system_delete sys)
                        (delete_view (system_common sys))
                        (Some (Delete_write_sent request))
                        (system_delete sys')
                        (delete_view (system_common sys)))"
    have m: "blob_name \<in> root_protects (system_root sys') (root_view (system_common sys))"
      using member by (simp add: common)
    from subsetD[OF root_step_new[OF root_g below rstep] m]
    have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))
          \<or> blob_name \<in> (case request of Write_index_gen request_generation request_data \<Rightarrow> reachable_blobs (system_store (system_common sys)) request_generation)"
      by (cases request) (auto simp: root_view_def)
    then show ?thesis
    proof
      assume "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))"
      then show ?thesis by (simp add: system_protected_views)
    next
      assume reach: "blob_name \<in> (case request of Write_index_gen request_generation request_data \<Rightarrow> reachable_blobs (system_store (system_common sys)) request_generation)"
      from sender[unfolded either_def] show ?thesis
      proof
        assume "finalizer_step
                    (system_finalize sys)
                    (finalize_view (system_common sys))
                    (Some (Root_write_sent request))
                    (system_finalize sys')
                    (finalize_view (system_common sys))"
        then obtain request_generation request_data where "request = Write_index_gen request_generation request_data"
          and "finalize_send_write_index_gen
                   request_generation
                   request_data
                   (system_finalize sys)
                   (finalize_view (system_common sys))
                   (system_finalize sys')
                   (finalize_view (system_common sys))"
          by (cases request) (auto simp: finalizer_step_def)
        from finalize_send_new_data[OF finalize_g this(2)] reach this(1)
        show ?thesis by (auto simp: system_protected_views)
      next
        assume "delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    (Some (Delete_write_sent request))
                    (system_delete sys')
                    (delete_view (system_common sys))"
        then obtain request_generation request_data where "request = Write_index_gen request_generation request_data"
          and "delete_send_write_index_gen
                   request_generation
                   request_data
                   (system_delete sys)
                   (delete_view (system_common sys))
                   (system_delete sys')
                   (delete_view (system_common sys))"
          by (cases request) (auto simp: delete_step_def)
        from delete_send_new_data[OF delete_g this(2)] reach this(1)
        show ?thesis by (auto simp: system_protected_views)
      qed
    qed
  next
    fix result shared'
    assume rstep: "root_protocol_step
                       (system_root sys)
                       (root_view (system_common sys))
                       (Some (Root_answered result))
                       (system_root sys')
                       shared'"
      and common: "system_common sys' = root_inject shared' (system_common sys)"
    have view': "root_view (system_common sys') = shared'" by (simp add: common root_view_inject)
    have "blob_name \<in> root_protects (system_root sys') shared'" using member by (simp add: view')
    from subsetD[OF root_step_new[OF root_g below rstep] this]
    have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" by simp
    then show ?thesis by (simp add: system_protected_views)
  next
    assume fstep: "root_fault_step
                       (system_root sys)
                       (root_view (system_common sys))
                       (Some (Root_answered Publish_failed))
                       (system_root sys')
                       (root_view (system_common sys))"
      and common: "system_common sys' = system_common sys"
    have "blob_name \<in> root_protects (system_root sys') (root_view (system_common sys))"
      using member by (simp add: common)
    from subsetD[OF root_protects_answer_failed[OF fstep] this]
    show ?thesis by (simp add: system_protected_views)
  next
    assume tk: "system_takeover sys sys'"
    then have common: "system_common sys' = system_common sys"
      and root: "system_root sys' = (system_root sys)\<lparr>
        root_operation := None,
        root_inflight  := root_inflight (system_root sys) \<union> takeover_inflight (system_root sys)
      \<rparr>"
      by (simp_all add: system_takeover_def)
    from member have "blob_name \<in> root_protects ((system_root sys)\<lparr>
      root_operation := None,
      root_inflight  := root_inflight (system_root sys) \<union> takeover_inflight (system_root sys)
    \<rparr>)
                    (root_view (system_common sys))" by (simp add: root common)
    from subsetD[OF root_protects_takeover this]
    have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" .
    then show ?thesis by (simp add: system_protected_views)
  next
    assume rs: "system_restart sys sys'"
    then have root: "system_root sys' = (system_root sys)\<lparr>
        root_operation := None,
        root_inflight  := root_inflight (system_root sys) \<union> takeover_inflight (system_root sys)
      \<rparr>"
      and view: "root_view (system_common sys') = root_view (system_common sys)"
      by simp_all
    from member have "blob_name \<in> root_protects ((system_root sys)\<lparr>
      root_operation := None,
      root_inflight  := root_inflight (system_root sys) \<union> takeover_inflight (system_root sys)
    \<rparr>)
                    (root_view (system_common sys))" by (simp add: root view)
    from subsetD[OF root_protects_takeover this]
    have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" .
    then show ?thesis by (simp add: system_protected_views)
  qed
qed


lemma finalize_position_entry:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "system_finalize sys = Some position"
    and "\<not> finalize_position_emitting position"
  shows "finalize_position_snapshot position \<in> entry_snapshots (system_sip sys)"
proof -
  from assms(2,3,4) obtain expected where slot: "write_task (system_sip sys)
      = Write_finalizing (finalize_position_snapshot position) expected"
    by (auto simp: link_finalize_slot_def)
  from assms(1) have "exclusion (system_sip sys)" by (simp add: system_guarantee_def sip_guarantee_def)
  with slot have "\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = finalize_position_snapshot position"
    by (auto simp: exclusion_def write_slot_exclusion_def)
  then obtain entry where request_data: "entry \<in> set (entries (system_sip sys))"
    and s: "snapshot entry = finalize_position_snapshot position" by blast
  show ?thesis unfolding entry_snapshots_def using s by (metis request_data imageI)
qed

lemma snapshot_shard_blobs_cases:
  assumes "root \<in> snapshot_shard_blobs snapshot_id results"
  obtains (snapshot_blob) index shard where "root = Shard_snapshot_blob index shard snapshot_id"
      "results (index, shard) \<noteq> None"
    | (generation_blob) index shard uuid where "root = Shard_generation_blob index shard uuid"
      "results (index, shard) = Some (Shard_generation uuid)"
  using assms by (auto simp: snapshot_shard_blobs_def)

lemma sip_step_send_finalize_same:
  assumes "sip_step state (Some (Send_finalize_request request)) state'"
  shows "entries state' = entries state"
  using assms by (cases rule: sip_step.cases) auto

lemma finalize_results_gap:
  assumes sstep: "sip_step
                      (system_sip sys)
                      (Some (Send_finalize_request (Finalize_start snapshot_id expected results)))
                      (system_sip sys')"
    and store: "system_store (system_common sys') = system_store (system_common sys)"
    and covered: "finalize_results_covered (system_store (system_common sys)) snapshot_id results"
    and member: "blob_name \<in> finalize_results_protects (system_store (system_common sys))
                         (Read_existing_data snapshot_id results expected)"
  shows "newly_ok sys sys' blob_name"
proof -
  from sip_step_send_finalize_entry[OF sstep] obtain entry where entry: "entry \<in> set (entries (system_sip sys))"
    and snap: "snapshot entry = snapshot_id" and results: "results = entry_shard_results entry" by blast
  have entries': "entries (system_sip sys') = entries (system_sip sys)"
    by (rule sip_step_send_finalize_same[OF sstep])
  have held: "\<And>index shard uuid. results (index, shard) = Some (Shard_generation uuid)
      \<Longrightarrow> held_generation sys' index shard uuid
        \<and> shards entry (index, shard)
= Some (Shard_Snapshot_Status.Shard_success (Shard_generation uuid))"proof -
    fix index shard uuid assume "results (index, shard) = Some (Shard_generation uuid)"with results have succ: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_success (Shard_generation uuid))"by (auto simp: entry_shard_results_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
    with entry entries' show "held_generation sys' index shard uuid
                              \<and> shards entry (index, shard)
= Some (Shard_Snapshot_Status.Shard_success (Shard_generation uuid))"by (auto simp: held_generation_def shard_held_def)
  qed
  from member obtain root where root: "root \<in> snapshot_shard_blobs snapshot_id results"and "blob_name = root \<or> blob_name \<in> blob_children (system_store (system_common sys)) root"by (auto simp: finalize_results_protects_def blob_closure_def)
  then consider (self) "blob_name = root"| (child) "blob_name \<in> blob_children (system_store (system_common sys)) root"by blast
  then show ?thesis
  proof cases
    case self
    from root show ?thesis
    proof (cases rule: snapshot_shard_blobs_cases)
      case (snapshot_blob index shard)
      with self entry snap show ?thesis
        by (auto simp: newly_ok_def entry_snapshots_def image_def intro!: bexI[of _ entry])
    next
      case (generation_blob index shard uuid)
      from held[OF generation_blob(2)] self generation_blob show ?thesis
        by (auto simp: newly_ok_def generation_blobs_def store)
    qed
  next
    case child
    from root show ?thesis
    proof (cases rule: snapshot_shard_blobs_cases)
      case (snapshot_blob index shard)
      from results snapshot_blob(2) obtain generation where gen: "results (index, shard) = Some generation"by auto
      from covered[unfolded finalize_results_covered_def, rule_format, OF gen]
      obtain uuid where
        generation: "generation = Shard_generation uuid"and sub: "blob_children (system_store (system_common sys)) (Shard_snapshot_blob
                                                                        index
                                                                        shard
                                                                        snapshot_id)
                  \<subseteq> blob_children (system_store (system_common sys)) (Shard_generation_blob
                                                                          index
                                                                          shard
                                                                          uuid)"by blast
      from child snapshot_blob(1) sub have "blob_name \<in> blob_children (system_store (system_common sys))
          (Shard_generation_blob index shard uuid)" by blast
      with held[of index shard uuid] gen generation
      show ?thesis
        by (auto simp: newly_ok_def generation_blobs_def store)
    next
      case (generation_blob index shard uuid)
      from held[OF generation_blob(2)] child generation_blob
      show ?thesis
        by (auto simp: newly_ok_def generation_blobs_def store)
    qed
  qed
qed

lemma finalize_part:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys" and live': "live_set sys'"
    and step: "system_step participants sys sys'" and not_removal: "Removal_component \<notin> participants"
    and member: "blob_name \<in> finalize_protects (system_finalize sys') (finalize_view (system_common sys'))"
  shows "blob_name \<in> system_protected (removal_shared_of sys) \<or> newly_ok sys sys' blob_name"
proof (cases "Finalize_component \<in> participants")
  case False
  from finalize_protects_unmoved[OF reachable guarantee step False] member
  have "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))" by simp
  then show ?thesis by (simp add: system_protected_views)
next
  case True
  show ?thesis
  proof (cases "restarted sys sys'")
    case True
    with member show ?thesis by (simp add: restarted_def finalize_protects_def)
  next
    case False
  then have not_restart: "\<not> restarted sys sys'" by simp
  show ?thesis
  proof (cases "system_takeover sys sys'")
    case takeover: True
    from takeover member show ?thesis by (simp add: system_takeover_def finalize_protects_def)
  next
    case not_takeover: False
  from guarantee have below: "inflight_roots_below (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_clauses_def root_inflight_ok_def)
  from guarantee have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    and finalize_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from live have base: "live_set_base sys" by (simp add: live_set_def live_set_held_def)
  from live' have base': "live_set_base sys'" by (simp add: live_set_def live_set_held_def)
  from base have links: "snapshot_links sys" by (simp add: live_set_base_def)
  from links have finalize_slot: "link_finalize_slot sys" by (simp add: snapshot_links_def)
  from base' have clinks': "container_links sys'" by (simp add: live_set_base_def)
  from clinks' have register': "link_register_safe sys'" by (simp add: container_links_def)
  have in_finalize: "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))
                     \<Longrightarrow> blob_name \<in> system_protected (removal_shared_of sys)"
    by (simp add: system_protected_views)
  from system_step_finalize_cases[OF step True not_restart] not_removal not_takeover
  have cases: "(\<exists>shared'. finalizer_step
                              (system_finalize sys)
                              (finalize_view (system_common sys))
                              None
                              (system_finalize sys')
                              shared'
                          \<and> system_common sys' = finalize_inject shared' (system_common sys)
                          \<and> Root_component \<notin> participants)
               \<or> (\<exists>request. finalizer_step
                                (system_finalize sys)
                                (finalize_view (system_common sys))
                                (Some (Finalize_requested request))
                                (system_finalize sys')
                                (finalize_view (system_common sys))
                            \<and> system_common sys' = system_common sys
                            \<and> Root_component \<notin> participants
                            \<and> sip_step
                                  (system_sip sys)
                                  (Some (Send_finalize_request request))
                                  (system_sip sys'))
               \<or> (\<exists>request. finalizer_step
                                (system_finalize sys)
                                (finalize_view (system_common sys))
                                (Some (Root_write_sent request))
                                (system_finalize sys')
                                (finalize_view (system_common sys))
                            \<and> system_common sys' = system_common sys
                            \<and> Root_component \<in> participants)
               \<or> (\<exists>result shared'. finalizer_step
                                       (system_finalize sys)
                                       (finalize_view (system_common sys))
                                       (Some (Root_published result))
                                       (system_finalize sys')
                                       (finalize_view (system_common sys))
                                   \<and> root_protocol_step
                                         (system_root sys)
                                         (root_view (system_common sys))
                                         (Some (Root_answered result))
                                         (system_root sys')
                                         shared'
                                   \<and> system_common sys' = root_inject shared' (system_common sys))
               \<or> (\<exists>failed_id shared'. finalizer_fault_step
                                          (system_finalize sys)
                                          (finalize_view (system_common sys))
                                          (Some (Finalize_failure_reported failed_id))
                                          (system_finalize sys')
                                          shared'
                                      \<and> system_common sys' = finalize_inject shared' (system_common sys)
                                      \<and> Root_component \<notin> participants)
               \<or> (finalizer_fault_step
                      (system_finalize sys)
                      (finalize_view (system_common sys))
                      (Some (Root_published Publish_failed))
                      (system_finalize sys')
                      (finalize_view (system_common sys))
                  \<and> system_common sys' = system_common sys)"
    by blast
  from cases show ?thesis
  proof (elim disjE exE conjE)
    fix shared'
    assume fstep: "finalizer_step
                       (system_finalize sys)
                       (finalize_view (system_common sys))
                       None
                       (system_finalize sys')
                       shared'"
      and common: "system_common sys' = finalize_inject shared' (system_common sys)"
    have view': "finalize_view (system_common sys') = shared'" by (simp add: common finalize_view_inject)
    from finalize_step_new[OF finalize_g fstep] member view'
    have "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))
          \<or> (\<exists>snapshot_id results expected existing metas.
                      system_finalize sys = Some (Read_existing_data snapshot_id results expected)
                      \<and> blob_name \<in> snapshot_metadata_blobs snapshot_id metas
                      \<and> repository_data_at (system_store (system_common sys)) expected = Some existing
                      \<and> (\<forall>index uuid. metas index = Some uuid
                            \<longrightarrow> reuses_index_metadata existing index uuid
                              \<or> uuid \<notin> chosen_uuids (system_common sys)))"
      by (auto simp: finalize_view_def)
    then show ?thesis
    proof
      assume "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))"
      then show ?thesis by (rule disjI1[OF in_finalize])
    next
      assume "\<exists>snapshot_id results expected existing metas.
                   system_finalize sys = Some (Read_existing_data snapshot_id results expected)
                   \<and> blob_name \<in> snapshot_metadata_blobs snapshot_id metas
                   \<and> repository_data_at (system_store (system_common sys)) expected = Some existing
                   \<and> (\<forall>index uuid. metas index = Some uuid
                         \<longrightarrow> reuses_index_metadata existing index uuid
                           \<or> uuid \<notin> chosen_uuids (system_common sys))"
      then obtain snapshot_id results expected existing metas where
        position: "system_finalize sys = Some (Read_existing_data snapshot_id results expected)"
        and named: "blob_name \<in> snapshot_metadata_blobs snapshot_id metas"
        and at: "repository_data_at (system_store (system_common sys)) expected = Some existing"
        and fresh: "\<forall>index uuid. metas index = Some uuid
                      \<longrightarrow> reuses_index_metadata existing index uuid
                        \<or> uuid \<notin> chosen_uuids (system_common sys)"
        by blast
      from finalize_position_entry[OF guarantee finalize_slot position]
      have
        entry: "snapshot_id \<in> entry_snapshots (system_sip sys)" by simp
      from named have "blob_name = Snapshot_info_blob snapshot_id
                       \<or> blob_name = Global_metadata_blob snapshot_id
                       \<or> (\<exists>index uuid. blob_name = Index_metadata_blob index uuid
                                       \<and> metas index = Some uuid)"
        by (auto simp: snapshot_metadata_blobs_def)
      then show ?thesis
      proof (elim disjE exE conjE)
        assume "blob_name = Snapshot_info_blob snapshot_id"
        with entry show ?thesis by (auto simp: newly_ok_def)
      next
        assume "blob_name = Global_metadata_blob snapshot_id"
        with entry show ?thesis by (auto simp: newly_ok_def)
      next
        fix index uuid
        assume name: "blob_name = Index_metadata_blob index uuid" and meta: "metas index = Some uuid"
        from fresh meta have "reuses_index_metadata existing index uuid
                              \<or> uuid \<notin> chosen_uuids (system_common sys)"
          by blast
        then show ?thesis
        proof
          assume "reuses_index_metadata existing index uuid"
          then obtain other where "other \<in> snapshots existing"
            and "index_meta_data_generations existing other index = Some uuid"
            by (auto simp: reuses_index_metadata_def)
          then have "blob_name \<in> reachable_blobs (system_store (system_common sys)) existing"
            using name by (auto simp: reachable_blobs_def blob_closure_def referenced_blobs_def
                snapshot_references_def)
          with position at have "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))"
            by (auto simp: finalize_protects_def finalize_position_footprint_def finalize_expected_protects_def
                finalize_view_def)
          then show ?thesis by (rule disjI1[OF in_finalize])
        next
          assume "uuid \<notin> chosen_uuids (system_common sys)"
          with name show ?thesis by (auto simp: newly_ok_def)
        qed
      qed
    qed
  next
    fix request
    assume fstep: "finalizer_step
                       (system_finalize sys)
                       (finalize_view (system_common sys))
                       (Some (Finalize_requested request))
                       (system_finalize sys')
                       (finalize_view (system_common sys))"
      and common: "system_common sys' = system_common sys" and not_root: "Root_component \<notin> participants"
      and sstep: "sip_step (system_sip sys) (Some (Send_finalize_request request)) (system_sip sys')"
    from finalize_step_new[OF finalize_g fstep] member common
    have "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))
          \<or> (\<exists>snapshot_id expected request_results.
                request = Finalize_start snapshot_id expected request_results
                \<and> blob_name \<in> finalize_position_footprint (system_store (system_common sys))
                                     (Read_existing_data snapshot_id request_results expected))"
      by (cases request) auto
    then show ?thesis
    proof
      assume "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))"
      then show ?thesis by (rule disjI1[OF in_finalize])
    next
      assume "\<exists>snapshot_id expected request_results.
               request = Finalize_start snapshot_id expected request_results
               \<and> blob_name \<in> finalize_position_footprint (system_store (system_common sys))
                                    (Read_existing_data snapshot_id request_results expected)"
      then obtain snapshot_id expected request_results where request: "request = Finalize_start
                                                                                     snapshot_id
                                                                                     expected
                                                                                     request_results"
        and footprint: "blob_name \<in> finalize_position_footprint (system_store (system_common sys))
                                    (Read_existing_data snapshot_id request_results expected)" by blast
      from footprint have "blob_name \<in> finalize_results_protects (system_store (system_common sys))
                                              (Read_existing_data
                                                   snapshot_id
                                                   request_results
                                                   expected)
                           \<or> blob_name \<in> finalize_expected_protects (system_store (system_common sys))
                                                               (Read_existing_data
                                                                    snapshot_id
                                                                    request_results
                                                                    expected)"
        by (auto simp: finalize_position_footprint_def)
      then show ?thesis
      proof
        assume results_member: "blob_name \<in> finalize_results_protects (system_store (system_common sys))
                                              (Read_existing_data
                                                   snapshot_id
                                                   request_results
                                                   expected)"
        from sstep request have sstep'': "sip_step
                                              (system_sip sys)
                                              (Some (Send_finalize_request (Finalize_start
                                                                                snapshot_id
                                                                                expected
                                                                                request_results)))
                                              (system_sip sys')"
          by simp
        from sip_step_send_finalize_entry[OF sstep'']
        obtain request_entry where
          request_entry: "request_entry \<in> set (entries (system_sip sys))"
          and "snapshot request_entry = snapshot_id" and "request_results = entry_shard_results request_entry" by blast
        from live have chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
          by (simp_all add: live_set_def live_set_held_def)
        from chain_covered[OF chain held_ok request_entry] \<open>snapshot request_entry = _\<close> \<open>request_results = _\<close>
        have covered: "finalize_results_covered
                           (system_store (system_common sys))
                           snapshot_id
                           request_results" by simp
        from sstep request have sstep': "sip_step
                                             (system_sip sys)
                                             (Some (Send_finalize_request (Finalize_start
                                                                               snapshot_id
                                                                               expected
                                                                               request_results)))
                                             (system_sip sys')"
          by simp
        from finalize_results_gap[OF sstep' _ covered results_member] common
        show ?thesis by simp
      next
        assume "blob_name \<in> finalize_expected_protects (system_store (system_common sys))
                                              (Read_existing_data
                                                   snapshot_id
                                                   request_results
                                                   expected)"
        have eq_store: "system_store (system_common sys') = system_store (system_common sys)" by (simp add: common)
        from fstep have pos': "system_finalize sys' = Some (Read_existing_data
                                                                snapshot_id
                                                                request_results
                                                                expected)"
          using request by (auto simp: finalizer_step_def finalize_start_def)
        from \<open>blob_name \<in> finalize_expected_protects _ _\<close>
        have "blob_name \<in> finalize_expected_protects
            (system_store (system_common sys')) (Read_existing_data
                                                     snapshot_id
                                                     request_results
                                                     expected)"
          by (simp add: eq_store)
        from finalize_expected_in_root[OF base' pos' this]
        have "blob_name \<in> root_protects (system_root sys') (root_view (system_common sys'))" .
        with root_protects_unmoved[OF reachable guarantee step not_root]
        show ?thesis by (simp add: system_protected_views)
      qed
    qed
  next
    fix request
    assume fstep: "finalizer_step
                       (system_finalize sys)
                       (finalize_view (system_common sys))
                       (Some (Root_write_sent request))
                       (system_finalize sys')
                       (finalize_view (system_common sys))"
      and common: "system_common sys' = system_common sys"
    from finalize_step_new[OF finalize_g fstep] member[unfolded common]
    show ?thesis by (cases request) (auto simp: system_protected_views)
  next
    fix result shared'
    assume fstep: "finalizer_step
                       (system_finalize sys)
                       (finalize_view (system_common sys))
                       (Some (Root_published result))
                       (system_finalize sys')
                       (finalize_view (system_common sys))"
      and rstep: "root_protocol_step
                      (system_root sys)
                      (root_view (system_common sys))
                      (Some (Root_answered result))
                      (system_root sys')
                      shared'"
      and common: "system_common sys' = root_inject shared' (system_common sys)"
    from rstep obtain new where rset: "root_set_safe_generation
                                           new
                                           (system_root sys)
                                           (root_view (system_common sys))
                                           (system_root sys')
                                           shared'" and result': "result = Published new"
      by (auto simp: root_protocol_step_def)
    have store_eq: "root_store shared' = system_store (system_common sys)"
      using rset by (auto simp: root_set_safe_generation_def root_view_def)
    have fview: "finalize_view (system_common sys') = finalize_view (system_common sys)"
      by (simp add: common finalize_view_def root_inject_def store_eq)
    have m': "blob_name \<in> finalize_protects (system_finalize sys') (finalize_view (system_common sys))"
      using member fview by simp
    from fstep have "\<exists>new_generation. result = Published new_generation
                                      \<and> finalize_receive_published
                                            new_generation
                                            (system_finalize sys)
                                            (finalize_view (system_common sys))
                                            (system_finalize sys')
                                            (finalize_view (system_common sys))"
      by (cases result) (auto simp: finalizer_step_def)
    then obtain new_generation where
      receive: "finalize_receive_published
                    new_generation
                    (system_finalize sys)
                    (finalize_view (system_common sys))
                    (system_finalize sys')
                    (finalize_view (system_common sys))" by blast
    from finalize_protects_receive_published[OF receive] m'
    have "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))" by blast
    then show ?thesis by (rule disjI1[OF in_finalize])
  next
    fix failed_id shared'
    assume fstep: "finalizer_fault_step
                       (system_finalize sys)
                       (finalize_view (system_common sys))
                       (Some (Finalize_failure_reported failed_id))
                       (system_finalize sys')
                       shared'"
    from finalizer_fault_step_failure_ends[OF fstep] member
    show ?thesis by (simp add: finalize_protects_def)
  next
    assume fstep: "finalizer_fault_step
                       (system_finalize sys)
                       (finalize_view (system_common sys))
                       (Some (Root_published Publish_failed))
                       (system_finalize sys')
                       (finalize_view (system_common sys))"
    from finalizer_fault_step_publish_failed[OF fstep] member
    show ?thesis by (simp add: finalize_protects_def)
  qed
  qed
  qed
qed



end
