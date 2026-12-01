theory System_Copy_Links
  imports "System_Held_Containers"
begin

text \<open>
  The copy of the repository data that a finalize and a delete carry, and the cleanup list of the finalize (K3a): link_finalize_copy and link_delete_copy say the copy is the data of the store, and link_held_cleanup says the finalize cleans up only blobs of generations the data no longer holds.
\<close>

section \<open>K3a: the cleanup list of a finalize\<close>

text \<open>
  What a step does to the finalize and to the master's copy: either the finalize stays and the copy
  stays or a delete reports (which needs the delete's write slot), or the finalize moves and the
  copy stays unless this is its own report.
\<close>

lemma system_step_finalize_copy:
  assumes "system_step participants sys sys'"
  shows "(system_finalize sys' = system_finalize sys
          \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
             \<or> (\<exists>reported reported_shards.
                   sip_step
                       (system_sip sys)
                       (Some (Receive_delete_published reported reported_shards))
                       (system_sip sys')
                   \<and> \<not> root_failing_operation (root_operation (system_root sys)))))
         \<or> (\<exists>event shared_after.
               finalizer_step
                   (system_finalize sys)
                   (finalize_view (system_common sys))
                   event
                   (system_finalize sys')
                   shared_after
               \<and> ((\<forall>response. event \<noteq> Some (Root_published response))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)))
         \<or> system_finalize sys' = None"
  using assms
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  from sip_local_event_cases[OF sip_alone(3)] have nf: "\<forall>snapshot_id reported.
              event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and nd: "\<forall>reported shards. event \<noteq> Some (Receive_delete_published reported shards)" by simp_all
  from sip_step_copy_stays[OF sip_alone(2) nf nd conjunct1[OF sip_local_event_no_failure[OF sip_alone(3)]]] sip_alone(8)
  show ?thesis by simp
next
  case (shard_result result shard_after shared_after sip_after)
  from sip_step_copy_stays[OF shard_result(3)] shard_result(4)
  show ?thesis by simp
next
  case (finalize_alone finalize_after shared_after)
  with finalize_alone show ?thesis by auto
next
  case (finalize_request request finalize_after sip_after)
  from sip_step_copy_stays[OF finalize_request(2)] finalize_request(3,4)
  show ?thesis by auto
next
  case (root_request_finalize request finalize_after root_after)
  then show ?thesis by auto
next
  case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
      finalize_after sip_after)
  then show ?thesis
    by (intro disjI2 disjI1 exI[of _ "Some (Root_published (Published new_generation))"]
        exI[of _ "finalize_view (system_common sys)"]) auto
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  from sip_step_copy_stays[OF delete_report(3)] delete_report(4)
  show ?thesis by auto
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data
      delete_after publish_sip)
  then show ?thesis
    using root_published_not_failing[OF root_publish_delete(2)]
    by (intro disjI1 conjI disjI2 exI[of _ publish_generation] exI[of _ "delete_done_shard_generations publish_data"])
       auto
next
  case (finalize_list request finalize_after removal_after)
  then show ?thesis by auto
next
  case (delete_request request sip_after delete_after)
  from sip_step_copy_stays[OF delete_request(2)] delete_request(3,4)
  show ?thesis by auto
next
  case (restore_marker marker restore_after sip_after)
  from sip_step_copy_stays[OF restore_marker(3)] restore_marker(4,5)
  show ?thesis by auto
next
  case (finalize_write_failed failed_id finalize_after shared_after sip_after)
  from finalizer_fault_step_failure_ends[OF finalize_write_failed(2)] finalize_write_failed(4)
  show ?thesis by simp
next
  case (root_fail_answer_finalize root_after snapshot_j expected_j existing_j new_j finalize_after sip_after)
  from finalizer_fault_step_publish_failed[OF root_fail_answer_finalize(4)] root_fail_answer_finalize(6)
  show ?thesis by simp
next
  case (delete_write_failed key delete_after shared_after sip_after)
  from sip_step_copy_stays[OF delete_write_failed(3)] delete_write_failed(4)
  show ?thesis by auto
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  from sip_step_copy_stays[OF root_fail_answer_delete(5)] root_fail_answer_delete(6)
  show ?thesis by auto
next
  case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
  from sip_step_root_resolved[OF root_resolve_adopt(3)] root_resolve_adopt(4)
  show ?thesis by auto
qed (auto)


lemma sip_step_delete_published_task:
  assumes "sip_step state (Some (Receive_delete_published reported reported_shards)) state'"
  shows "\<exists>expected. write_task state = Write_deleting expected"
  using assms by (cases rule: sip_step.cases) auto

primrec finalize_position_existing :: "finalize_position \<Rightarrow> repository_data option"
  where "finalize_position_existing (Read_existing_data snapshot_id results expected) = None"
  | "finalize_position_existing (Write_snapshot_metadata
                                     snapshot_id
                                     results
                                     expected
                                     existing
                                     metas
                                     outstanding)
     =
      Some existing"
  | "finalize_position_existing (Finalizer_Contract.Await_publication
                                     snapshot_id
                                     expected
                                     existing
                                     new_data)
     =
      Some existing"

  | "finalize_position_existing (Emit_cleanup_list
                                     snapshot_id
                                     expected
                                     existing
                                     new_data
                                     published
                                     cleanup_list)
     =
      None"

text \<open>
  The data a finalize built on (its existing data, from the safe generation it reads) has the shard
  generations of the master's copy, while it holds the write slot.
\<close>

definition link_finalize_copy :: "system \<Rightarrow> bool"
  where "link_finalize_copy sys =
    (\<forall>position existing. system_finalize sys = Some position
       \<longrightarrow> finalize_position_existing position = Some existing
       \<longrightarrow> finalize_copy_agrees sys existing)"

lemma link_finalize_copy_initial:
  assumes "system_initial sys"
  shows "link_finalize_copy sys"
  using assms by (simp add: link_finalize_copy_def system_initial_def finalizer_initial_def)

lemma link_finalize_copy_step:
  assumes slot: "link_finalize_slot sys" and safe: "link_expected_safe sys" and copy: "link_shard_copy sys"
    and fc: "link_finalize_copy sys" and step: "system_step participants sys sys'"
  shows "link_finalize_copy sys'"
  unfolding link_finalize_copy_def
proof (intro allI impI)
  fix position' existing'
  assume new: "system_finalize sys' = Some position'"
    and ex: "finalize_position_existing position' = Some existing'"
  from system_step_handed_grows[OF step] have grows: "system_handed sys \<subseteq> system_handed sys'" .
  have not_emitting: "\<not> finalize_position_emitting position'"
    using ex by (cases position') auto
  from system_step_finalize_copy[OF step] show "finalize_copy_agrees sys' existing'"
  proof (elim disjE)
    assume first: "system_finalize sys' = system_finalize sys
                   \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                      \<or> (\<exists>reported reported_shards.
                             sip_step
                                 (system_sip sys)
                                 (Some (Receive_delete_published reported reported_shards))
                                 (system_sip sys')
                             \<and> \<not> root_failing_operation (root_operation (system_root sys))))"
    then have same: "system_finalize sys' = system_finalize sys"
      and rest: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                 \<or> (\<exists>reported reported_shards.
                        sip_step
                            (system_sip sys)
                            (Some (Receive_delete_published reported reported_shards))
                            (system_sip sys')
                        \<and> \<not> root_failing_operation (root_operation (system_root sys)))"
      by blast+
    from same new have old: "system_finalize sys = Some position'" by simp
    from fc old ex have eq: "finalize_copy_agrees sys existing'"
      using fc[unfolded link_finalize_copy_def] old ex by blast
    show ?thesis
    proof (cases "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)")
      case True
      show ?thesis by (rule finalize_copy_agrees_frame[OF True grows eq])
    next
      case False
      with rest obtain reported reported_shards where
        sipstep: "sip_step
                      (system_sip sys)
                      (Some (Receive_delete_published reported reported_shards))
                      (system_sip sys')"
        by blast
      from sip_step_delete_published_task[OF sipstep]
      obtain expected where
        deleting: "write_task (system_sip sys) = Write_deleting expected" by blast
      from slot old not_emitting obtain expected' where
        "write_task (system_sip sys) = Write_finalizing (finalize_position_snapshot position') expected'"
        by (auto simp: link_finalize_slot_def)
      with deleting show ?thesis by simp
    qed
  next
    assume "\<exists>event shared_after.
               finalizer_step
                   (system_finalize sys)
                   (finalize_view (system_common sys))
                   event
                   (system_finalize sys')
                   shared_after
               \<and> ((\<forall>response. event \<noteq> Some (Root_published response))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys))"
    then obtain event shared_after where
      fstep: "finalizer_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  event
                  (system_finalize sys')
                  shared_after"
      and keep: "(\<forall>response. event \<noteq> Some (Root_published response))
                 \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
      by blast
    note shape = finalizer_step_shape[OF fstep]
    from shape new have shape': "(\<exists>snapshot_id results expected existing metas outstanding.
          system_finalize sys = Some (Read_existing_data snapshot_id results expected)
          \<and> position'
            = Write_snapshot_metadata snapshot_id results expected existing metas outstanding)
                                 \<or> (\<exists>snapshot_id results expected metas outstanding outstanding'.
                                    system_finalize sys = Some (Write_snapshot_metadata
                                                                    snapshot_id
                                                                    results
                                                                    expected
                                                                    existing'
                                                                    metas
                                                                    outstanding)
                                    \<and> position' = Write_snapshot_metadata
                                                      snapshot_id
                                                      results
                                                      expected
                                                      existing'
                                                      metas
                                                      outstanding')
                                 \<or> (\<exists>snapshot_id results expected metas new_data.
                                    system_finalize sys = Some (Write_snapshot_metadata
                                                                    snapshot_id
                                                                    results
                                                                    expected
                                                                    existing'
                                                                    metas
                                                                    {})
                                    \<and> position' = Finalizer_Contract.Await_publication
                                                      snapshot_id
                                                      expected
                                                      existing'
                                                      new_data)"
      using ex by (elim disjE exE conjE) auto
    have no_report: "\<forall>response. event \<noteq> Some (Root_published response)"
      using shape new ex by (elim disjE exE conjE) auto
    with keep have copy_same:
      "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)" by blast
    have old_eq: "\<And>position. system_finalize sys = Some position
         \<Longrightarrow> finalize_position_existing position = Some existing'
         \<Longrightarrow> finalize_copy_agrees sys' existing'"
  proof -
    fix position
    assume "system_finalize sys = Some position" "finalize_position_existing position = Some existing'"
    then have "finalize_copy_agrees sys existing'"
      using fc[unfolded link_finalize_copy_def] by blast
    from finalize_copy_agrees_frame[OF copy_same grows this]
    show "finalize_copy_agrees sys' existing'" .
  qed
    from shape' show ?thesis
    proof (elim disjE exE conjE)
      fix snapshot_id results expected existing metas outstanding
      assume local: "system_finalize sys = Some (Read_existing_data snapshot_id results expected)"
        and pos': "position'
                   = Write_snapshot_metadata snapshot_id results expected existing metas outstanding"
      from pos' ex have existing_eq: "existing = existing'" by simp
      from finalizer_step_read_existing[OF fstep local] new pos'
      obtain metas' outstanding' where
        read: "if expected = empty_repo_gen then existing = empty_repository_data
               else finalize_store (finalize_view (system_common sys)) (Index_generation_blob expected)
                      = Some (Repository_data_blob existing)"
        by (auto split: if_splits)
      have at: "repository_data_at (system_store (system_common sys)) expected = Some existing'"
        using read existing_eq by (cases "expected = empty_repo_gen")
          (auto simp: repository_data_at_def finalize_view_def)
      from safe local have "expected = safe_generation (system_sip sys)"
        by (auto simp: link_expected_safe_def)
      with copy obtain repository_data where
        data: "repository_data_at (system_store (system_common sys)) expected = Some repository_data"
        and gens: "finalize_copy_agrees sys repository_data"
        by (auto simp: link_shard_copy_def finalize_copy_agrees_def)
      from data at have "repository_data = existing'" by simp
      with gens have "finalize_copy_agrees sys existing'" by simp
      from finalize_copy_agrees_frame[OF copy_same grows this]
      show ?thesis .
    next
      fix snapshot_id results expected metas outstanding outstanding'
      assume "system_finalize sys = Some (Write_snapshot_metadata
                                              snapshot_id
                                              results
                                              expected
                                              existing'
                                              metas
                                              outstanding)"
      then show ?thesis by (rule old_eq) simp
    next
      fix snapshot_id results expected metas new_data
      assume "system_finalize sys = Some (Write_snapshot_metadata
                                              snapshot_id
                                              results
                                              expected
                                              existing'
                                              metas
                                              {})"
      then show ?thesis by (rule old_eq) simp
    qed
  next
    assume "system_finalize sys' = None"
    with new show ?thesis by simp
  qed
qed


text \<open>
  A commit of a snapshot that reports a different generation for a shard leaves nothing in the
  master's state that holds the old copy of that shard.
\<close>

lemma sip_commit_no_old_generation:
  assumes queueing: "queueing state" and ordered: "success_chain_ordered state"
    and distinct: "distinct_snapshots state"
    and step: "sip_step
                   state
                   (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                   state'"
    and member: "entry0 \<in> set (entries state)" and snap: "snapshot entry0 = snapshot_id"
    and success: "shards entry0 key = Some (Shard_Snapshot_Status.Shard_success success)"
    and differs: "success \<noteq> repository_shard_generations state key"
  shows "\<not> shard_held state' key (repository_shard_generations state key)"
  using step
proof (cases rule: sip_step.cases)
  case (finalize_snapshot_done before entry after)
  have split: "entries state = before @ entry # after" and entry_snap: "snapshot entry = snapshot_id"
    and state'_eq: "state' = finalize_snapshot_state state before entry after published"
    using finalize_snapshot_done by blast+
  from distinct split have dist: "distinct (map snapshot before @ snapshot entry # map snapshot after)"
    by (simp add: distinct_snapshots_def)
  from member split snap entry_snap dist have same: "entry0 = entry"
    by (auto simp: distinct_append)
  with success have success': "shards entry key = Some (Shard_Snapshot_Status.Shard_success success)" by simp
  show ?thesis
  proof
    assume "shard_held state' key (repository_shard_generations state key)"
    then consider (repository) "repository_shard_generations state' key = repository_shard_generations state key"
      | (held_entry) other where "other \<in> set (entries state')"
          "shards other key = Some (Shard_Snapshot_Status.Shard_init (repository_shard_generations state key))
           \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success (repository_shard_generations state key))"
      by (auto simp: shard_held_def)
    then show False
    proof cases
      case repository
      with state'_eq success' differs show False by (simp add: finalize_snapshot_state_def Let_def)
    next
      case held_entry
      from held_entry(1) state'_eq have "other \<in> set (rebase_entries
                                                          (safe_generation state)
                                                          published
                                                          (map (rewrite_generations entry) before @ after))"
        by (simp add: finalize_snapshot_state_def Let_def)
      from rebase_entries_held[OF this] obtain mid where
        mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" and eq: "shards mid = shards other" by blast
      from held_entry(2) eq have "shards mid key = Some (Shard_Snapshot_Status.Shard_init (repository_shard_generations state key))
                                  \<or> shards mid key = Some (Shard_Snapshot_Status.Shard_success (repository_shard_generations state key))"
        by metis
      from commit_leaves_no_old_generation[OF queueing ordered split success' differs mid this]
      show False by simp
    qed
  qed
qed


text \<open>
  The failure of the finalize of a snapshot that reports a different generation for a shard leaves nothing in the
  master's state that holds the old copy of that shard.
\<close>

lemma sip_failed_finalize_no_old_generation:
  assumes queueing: "queueing state" and ordered: "success_chain_ordered state"
    and distinct: "distinct_snapshots state"
    and step: "sip_step
                   state
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   state'"
    and member: "entry0 \<in> set (entries state)" and snap: "snapshot entry0 = snapshot_id"
    and success: "shards entry0 key = Some (Shard_Snapshot_Status.Shard_success success)"
    and differs: "success \<noteq> repository_shard_generations state key"
  shows "\<not> shard_held state' key (repository_shard_generations state key)"
  using step
proof (cases rule: sip_step.cases)
  case (finalize_snapshot_failed expected before entry after)
  have split: "entries state = before @ entry # after" and entry_snap: "snapshot entry = snapshot_id"
    and state'_eq: "state'
                    = finalize_snapshot_state state before entry after (safe_generation state)"
    using finalize_snapshot_failed by blast+
  from distinct split have dist: "distinct (map snapshot before @ snapshot entry # map snapshot after)"
    by (simp add: distinct_snapshots_def)
  from member split snap entry_snap dist have same: "entry0 = entry"
    by (auto simp: distinct_append)
  with success have success': "shards entry key = Some (Shard_Snapshot_Status.Shard_success success)" by simp
  show ?thesis
  proof
    assume "shard_held state' key (repository_shard_generations state key)"
    then consider (repository) "repository_shard_generations state' key = repository_shard_generations state key"
      | (held_entry) other where "other \<in> set (entries state')"
          "shards other key = Some (Shard_Snapshot_Status.Shard_init (repository_shard_generations state key))
           \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success (repository_shard_generations state key))"
      by (auto simp: shard_held_def)
    then show False
    proof cases
      case repository
      with state'_eq success' differs show False by (simp add: finalize_snapshot_state_def Let_def)
    next
      case held_entry
      from held_entry(1) state'_eq have "other \<in> set (rebase_entries
                                                          (safe_generation state)
                                                          (safe_generation state)
                                                          (map (rewrite_generations entry) before @ after))"
        by (simp add: finalize_snapshot_state_def Let_def)
      from rebase_entries_held[OF this] obtain mid where
        mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" and eq: "shards mid = shards other" by blast
      from held_entry(2) eq have "shards mid key = Some (Shard_Snapshot_Status.Shard_init (repository_shard_generations state key))
                                  \<or> shards mid key = Some (Shard_Snapshot_Status.Shard_success (repository_shard_generations state key))"
        by metis
      from commit_leaves_no_old_generation[OF queueing ordered split success' differs mid this]
      show False by simp
    qed
  qed
qed


lemma finalizer_step_commit_event:
  assumes "finalizer_step local shared event local' shared'"
    and "local = Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)"
    and "local' = Some (Emit_cleanup_list
                            snapshot_id'
                            expected'
                            existing'
                            new_data'
                            published'
                            cleanup_list')"
  shows "event = Some (Root_published (Published published'))
         \<and> snapshot_id' = snapshot_id
         \<and> expected' = expected
         \<and> existing' = existing
         \<and> new_data' = new_data
         \<and> cleanup_list' = cleanup_old_metadata_blobs expected published' existing new_data"
  using finalizer_step_shape[OF assms(1)] assms(2,3) by (elim disjE exE conjE) auto

text \<open>
  A finalize that goes from awaiting the root to handing over its cleanup list does so in the one
  step in which the register commits the new root and the master takes the finalize's response.
\<close>

lemma system_step_finalize_commit:
  assumes step: "system_step participants sys sys'"
    and before: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                 snapshot_id
                                                 expected
                                                 existing
                                                 new_data)"
    and after: "system_finalize sys' = Some (Emit_cleanup_list
                                                 snapshot_id'
                                                 expected'
                                                 existing'
                                                 new_data'
                                                 published'
                                                 cleanup_list')"
  shows "sip_step
             (system_sip sys)
             (Some (Receive_finalize_response (Finalize_done snapshot_id published')))
             (system_sip sys')
         \<and> snapshot_id' = snapshot_id
         \<and> expected' = expected
         \<and> existing' = existing
         \<and> new_data' = new_data
         \<and> cleanup_list' = cleanup_old_metadata_blobs expected published' existing new_data
         \<and> empty_repo_gen < published'
         \<and> system_store (system_common sys') (Index_generation_blob published') = Some (Repository_data_blob new_data)
         \<and> safe_generation (system_sip sys') = published'
         \<and> \<not> root_failing_operation (root_operation (system_root sys))"
  using step
proof (cases rule: system_step.cases)
  case (root_publish_finalize new_generation root_after shared_after snapshot_id0 expected0 existing0 new_data0
      finalize_after sip_after)
  from root_publish_finalize(6) after have fafter: "finalize_after = Some (Emit_cleanup_list
                                                                               snapshot_id'
                                                                               expected'
                                                                               existing'
                                                                               new_data'
                                                                               published'
                                                                               cleanup_list')"
    by simp
  from root_publish_finalize(3) before have eq0: "snapshot_id0 = snapshot_id" "expected0 = expected"
    "existing0 = existing" "new_data0 = new_data" by simp_all
  from finalizer_step_commit_event[OF root_publish_finalize(4) before fafter]
  have eqs: "new_generation = published'" "snapshot_id' = snapshot_id" "expected' = expected"
    "existing' = existing" "new_data' = new_data"
    "cleanup_list' = cleanup_old_metadata_blobs expected published' existing new_data" by simp_all
  from finalizer_step_shape[OF root_publish_finalize(4)] root_publish_finalize(3) before
  have rec: "empty_repo_gen < new_generation
             \<and> system_store (system_common sys) (Index_generation_blob new_generation)
                 = Some (Repository_data_blob new_data0)"
    by (auto simp: finalize_view_def)
  have store_same: "root_store shared_after = system_store (system_common sys)"
    using root_answered_keeps_store[OF root_publish_finalize(2)] by (simp add: root_view_def)
  from sip_step_finalize_done_copy[OF root_publish_finalize(5)]
  have safe: "safe_generation sip_after = new_generation" by blast
  with root_publish_finalize(5,6) eq0 rec store_same eqs root_published_not_failing[OF root_publish_finalize(2)]
  show ?thesis
    by (auto simp: root_inject_def)
next
  case (finalize_alone finalize_after shared_after)
  from finalize_alone(3) after have fafter: "finalize_after = Some (Emit_cleanup_list
                                                                        snapshot_id'
                                                                        expected'
                                                                        existing'
                                                                        new_data'
                                                                        published'
                                                                        cleanup_list')"
    by simp
  from finalizer_step_commit_event[OF finalize_alone(2) before fafter]
  show ?thesis by simp
next
  case (finalize_request request sip_after finalize_after)
  from finalize_request(4) after have fafter: "finalize_after = Some (Emit_cleanup_list
                                                                          snapshot_id'
                                                                          expected'
                                                                          existing'
                                                                          new_data'
                                                                          published'
                                                                          cleanup_list')"
    by simp
  from finalizer_step_commit_event[OF finalize_request(3) before fafter]
  show ?thesis by simp
next
  case (root_request_finalize request finalize_after root_after)
  from root_request_finalize(4) after have fafter: "finalize_after = Some (Emit_cleanup_list
                                                                               snapshot_id'
                                                                               expected'
                                                                               existing'
                                                                               new_data'
                                                                               published'
                                                                               cleanup_list')"
    by simp
  from finalizer_step_commit_event[OF root_request_finalize(2) before fafter]
  show ?thesis by simp
next
  case (finalize_list request finalize_after removal_after)
  from finalize_list(4) after have fafter: "finalize_after = Some (Emit_cleanup_list
                                                                       snapshot_id'
                                                                       expected'
                                                                       existing'
                                                                       new_data'
                                                                       published'
                                                                       cleanup_list')"
    by simp
  from finalizer_step_commit_event[OF finalize_list(2) before fafter]
  show ?thesis by simp
next
  case (finalize_write_failed failed_id finalize_after shared_after sip_after)
  from finalizer_fault_step_failure_ends[OF finalize_write_failed(2)] finalize_write_failed(4) after
  show ?thesis by simp
next
  case (root_fail_answer_finalize root_after snapshot_j expected_j existing_j new_j finalize_after sip_after)
  from finalizer_fault_step_publish_failed[OF root_fail_answer_finalize(4)] root_fail_answer_finalize(6) after
  show ?thesis by simp
qed (use before after in simp_all)

definition link_held_cleanup :: "system \<Rightarrow> bool"
  where "link_held_cleanup sys =
    (\<forall>snapshot_id expected existing new_data published cleanup_list index shard uuid.
       system_finalize sys = Some (Emit_cleanup_list
                                       snapshot_id
                                       expected
                                       existing
                                       new_data
                                       published
                                       cleanup_list)
       \<longrightarrow> Shard_generation_blob index shard uuid \<in> cleanup_list
       \<longrightarrow> \<not> held_generation sys index shard uuid)"

text \<open>
  The data at the safe generation holds none of the shard generations that a pending cleanup list
  names: the list names the generations that the finalized data replaced.
\<close>

definition link_cleanup_unused :: "system \<Rightarrow> bool"
  where "link_cleanup_unused sys =
    (\<forall>snapshot_id expected existing new_data published cleanup_list index shard uuid repository_data.
       system_finalize sys = Some (Emit_cleanup_list
                                       snapshot_id
                                       expected
                                       existing
                                       new_data
                                       published
                                       cleanup_list)
       \<longrightarrow> Shard_generation_blob index shard uuid \<in> cleanup_list
       \<longrightarrow> repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
             = Some repository_data
       \<longrightarrow> shard_generations repository_data index shard \<noteq> Some (Shard_generation uuid))"

lemma link_cleanup_unused_initial:
  assumes "system_initial sys"
  shows "link_cleanup_unused sys"
  using assms by (simp add: link_cleanup_unused_def system_initial_def finalizer_initial_def)

text \<open>
  The data of a failed write that the resolution may adopt holds none of the shard generations that a
  pending cleanup list names either.
\<close>

definition link_unresolved_cleanup :: "system \<Rightarrow> bool"
  where "link_unresolved_cleanup sys =
    (\<forall>repository_data snapshot_id expected existing new_data published cleanup_list index shard uuid.
       repository_data \<in> system_unresolved sys
       \<longrightarrow> system_finalize sys = Some (Emit_cleanup_list
                                         snapshot_id
                                         expected
                                         existing
                                         new_data
                                         published
                                         cleanup_list)
       \<longrightarrow> Shard_generation_blob index shard uuid \<in> cleanup_list
       \<longrightarrow> shard_generations repository_data index shard \<noteq> Some (Shard_generation uuid))"

lemma link_unresolved_cleanup_initial:
  assumes "system_initial sys"
  shows "link_unresolved_cleanup sys"
  using assms by (simp add: link_unresolved_cleanup_def system_initial_def)

text \<open>
  The cleanup list of a finalize names a shard generation blob only when the old data held the
  generation and the new data replaces it, and then the commit that the finalize reports leaves no
  copy of the generation in the master's state.
\<close>

lemma cleanup_list_shard_generation:
  assumes "Shard_generation_blob index shard uuid \<in> cleanup_old_metadata_blobs
                                                        expected
                                                        published
                                                        existing
                                                        new_data"
  shows "shard_generations existing index shard = Some (Shard_generation uuid)
         \<and> (\<exists>updated. shard_generations new_data index shard = Some updated
                      \<and> updated \<noteq> Shard_generation uuid)"
  using assms
  by (auto simp: cleanup_old_metadata_blobs_def obsolete_root_blobs_def obsolete_shard_generation_blobs_def)

lemma existing_at_safe:
  assumes "link_old_data sys" and "link_register_safe sys"
    and "\<not> root_failing_operation (root_operation (system_root sys))"
    and "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                         snapshot_id
                                         expected
                                         existing
                                         new_data)"
  shows "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some existing"
  using link_old_data_awaiting[OF assms(1,3)] assms(2,4)
  by (simp add: old_data_awaiting_def link_register_safe_def register_data_def)

lemma old_at_safe:
  assumes "link_old_data sys" and "link_register_safe sys"
    and "\<not> root_failing_operation (root_operation (system_root sys))"
    and "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                       run
                                       rewrite_map
                                       new_data)"
  shows "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some (run_old run)"
  using link_old_data_awaiting[OF assms(1,3)] assms(2,4)
  by (simp add: old_data_awaiting_def link_register_safe_def register_data_def)

text \<open>
  A completed holder of a generation that is not the master's copy is rewritten by the commit of a
  finalized snapshot that names another generation of the shard: after the commit nothing holds it.
\<close>

lemma holder_commit_not_held:
  assumes queueing: "queueing state" and ordered: "success_chain_ordered state"
    and distinct: "distinct_snapshots state"
    and step: "sip_step
                   state
                   (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                   state'"
    and member: "entry0 \<in> set (entries state)" and snap: "snapshot entry0 = snapshot_id"
    and success: "shards entry0 key = Some (Shard_Snapshot_Status.Shard_success success)"
    and differs: "success \<noteq> shard_gen"
    and holder: "completed_holder state key shard_gen"
    and not_copy: "shard_gen \<noteq> repository_shard_generations state key"
  shows "\<not> shard_held state' key shard_gen"
  using step
proof (cases rule: sip_step.cases)
  case (finalize_snapshot_done before entry after)
  have split: "entries state = before @ entry # after" and entry_snap: "snapshot entry = snapshot_id"
    and state'_eq: "state' = finalize_snapshot_state state before entry after published"
    using finalize_snapshot_done by blast+
  from distinct split have dist: "distinct (map snapshot before @ snapshot entry # map snapshot after)"
    by (simp add: distinct_snapshots_def)
  from member split snap entry_snap dist have same: "entry0 = entry"
    by (auto simp: distinct_append)
  with success have success': "shards entry key = Some (Shard_Snapshot_Status.Shard_success success)" by simp
  from holder obtain earlier_entries holder_entry later_entries
    where split_holder: "entries state = earlier_entries @ holder_entry # later_entries"
      and holder_success: "shards holder_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      and none: "no_success key earlier_entries"
    unfolding completed_holder_def by blast
  from split split_holder have "earlier_entries @ holder_entry # later_entries = before @ entry # after" by simp
  from split_two[OF this] have in_before: "holder_entry \<in> set before"
  proof (elim disjE exE conjE)
    fix middle
    assume "before = earlier_entries @ holder_entry # middle"
    then show ?thesis by simp
  next
    assume "holder_entry = entry"
    with holder_success success' differs show ?thesis by simp
  next
    fix middle
    assume "earlier_entries = before @ entry # middle"
    with none success' show ?thesis by (auto simp: no_success_def)
  qed
  show ?thesis
  proof
    assume "shard_held state' key shard_gen"
    then consider (repository) "repository_shard_generations state' key = shard_gen"
      | (held_entry) other where "other \<in> set (entries state')"
          "shards other key = Some (Shard_Snapshot_Status.Shard_init shard_gen)
           \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      by (auto simp: shard_held_def)
    then show False
    proof cases
      case repository
      with state'_eq success' differs show False by (simp add: finalize_snapshot_state_def Let_def)
    next
      case held_entry
      from held_entry(1) state'_eq have "other \<in> set (rebase_entries
                                                          (safe_generation state)
                                                          published
                                                          (map (rewrite_generations entry) before @ after))"
        by (simp add: finalize_snapshot_state_def Let_def)
      from rebase_entries_held[OF this] obtain mid where
        mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" and eq: "shards mid = shards other" by blast
      from held_entry(2) eq have held: "shards mid key = Some (Shard_Snapshot_Status.Shard_init shard_gen)
                                        \<or> shards mid key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
        by metis
      from commit_leaves_no_rewritten_generation[OF queueing ordered split success' in_before holder_success not_copy mid held]
      show False by simp
    qed
  qed
qed

lemma link_held_cleanup_report:
  assumes guarantee: "system_guarantee sys" and fc: "link_finalize_copy sys" and data: "link_finalize_data sys"
    and fresh: "link_generations_chosen sys" and old_data: "link_old_data sys"
    and register: "link_register_safe sys" and handed: "link_handed_copy sys"
    and step: "system_step participants sys sys'"
    and before: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                 snapshot_id
                                                 expected
                                                 existing
                                                 new_data)"
    and after: "system_finalize sys' = Some (Emit_cleanup_list
                                                 snapshot_id'
                                                 expected'
                                                 existing'
                                                 new_data'
                                                 published
                                                 cleanup_list)"
    and member: "Shard_generation_blob index shard uuid \<in> cleanup_list"
  shows "\<not> held_generation sys' index shard uuid"
proof -
  from guarantee have sip: "queueing (system_sip sys)" "distinct_snapshots (system_sip sys)"
    by (simp_all add: system_guarantee_def sip_guarantee_def)
  from fresh have ordered: "success_chain_ordered (system_sip sys)"
    by (simp add: link_generations_chosen_def generations_fresh_def)
  from system_step_finalize_commit[OF step before after]
  have sstep: "sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                   (system_sip sys')"
    and ok: "cleanup_list = cleanup_old_metadata_blobs expected published existing new_data" by simp_all
  from cleanup_list_shard_generation[of index shard uuid expected published existing new_data] member ok
  obtain updated where old_gen: "shard_generations existing index shard = Some (Shard_generation uuid)"
    and new_gen: "shard_generations new_data index shard = Some updated"
    and differs: "updated \<noteq> Shard_generation uuid" by auto
  from fc before have agrees: "finalize_copy_agrees sys existing" by (simp add: link_finalize_copy_def)
  from system_step_finalize_commit[OF step before after]
  have settled: "\<not> root_failing_operation (root_operation (system_root sys))" by simp
  from existing_at_safe[OF old_data register settled before]
  have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some existing" .
  have dgen: "delete_done_shard_generations existing (index, shard) = Shard_generation uuid"
    using old_gen by (simp add: delete_done_shard_generations_def)
  from data before have "finalize_data_from_entry (system_sip sys) snapshot_id existing new_data"
    by (auto simp: link_finalize_data_def)
  then obtain entry0 where member0: "entry0 \<in> set (entries (system_sip sys))" and snap: "snapshot entry0 = snapshot_id"
    and gens: "\<And>key. delete_done_shard_generations new_data key
         = (case shards entry0 key of Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
            | _ \<Rightarrow> delete_done_shard_generations existing key)"
    by (auto simp: finalize_data_from_entry_def)
  from gens[of "(index, shard)"] new_gen have updated_eq: "updated = (case shards entry0 (index, shard) of
        Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
        | _ \<Rightarrow> delete_done_shard_generations existing (index, shard))"
    by (simp add: delete_done_shard_generations_def)
  then obtain success where success: "shards entry0 (index, shard) = Some (Shard_Snapshot_Status.Shard_success success)"
    and updated_success: "updated = success"
    using differs dgen by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
  show ?thesis
  proof (cases "repository_shard_generations (system_sip sys) (index, shard) = Shard_generation uuid")
    case False
    from handed[unfolded link_handed_copy_def, rule_format, OF at, of "(index, shard)"] False dgen
    have related: "copy_related sys (index, shard) (Shard_generation uuid)" by simp
    from related False have cases: "(generation_extends
                                         (system_store (system_common sys))
                                         (index, shard)
                                         (Shard_generation uuid)
                                         (repository_shard_generations (system_sip sys) (index, shard))
                                     \<and> unheld_generation
                                           (system_sip sys)
                                           (index, shard)
                                           (Shard_generation uuid))
                                    \<or> completed_holder
                                          (system_sip sys)
                                          (index, shard)
                                          (Shard_generation uuid)"
      by (auto simp: copy_related_def)
    show ?thesis
    proof
      assume "held_generation sys' index shard uuid"
      then have held: "shard_held (system_sip sys') (index, shard) (Shard_generation uuid)" by (simp add: held_generation_def)
      from cases show False
      proof
        assume "generation_extends
                    (system_store (system_common sys))
                    (index, shard)
                    (Shard_generation uuid)
                    (repository_shard_generations (system_sip sys) (index, shard))
                \<and> unheld_generation (system_sip sys) (index, shard) (Shard_generation uuid)"
        then have unheld: "\<not> shard_held (system_sip sys) (index, shard) (Shard_generation uuid)"
          by (simp add: unheld_generation_def)
        from sip_step_held[OF sstep held] unheld show False by simp
      next
        assume holder: "completed_holder (system_sip sys) (index, shard) (Shard_generation uuid)"
        from guarantee have distinct_sip: "distinct_snapshots (system_sip sys)" by (simp add: system_guarantee_def sip_guarantee_def)
        from differs updated_success have diff_success: "success \<noteq> Shard_generation uuid" by simp
        from holder_commit_not_held[OF sip(1) ordered distinct_sip sstep member0 snap success diff_success holder False[symmetric]] held
        show False by simp
      qed
    qed
  next
    case True
    note old = True
    from differs old updated_success have diff_success: "success \<noteq> repository_shard_generations (system_sip sys) (index, shard)"
      by simp
    from sip_commit_no_old_generation[OF sip(1) ordered sip(2) sstep member0 snap success diff_success]
    show ?thesis using old by (simp add: held_generation_def)
  qed
qed


section \<open>K3a: the copy and the delete in flight\<close>

lemma sip_step_finalize_done_task:
  assumes "sip_step
               state
               (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
               state'"
  shows "\<exists>expected. write_task state = Write_finalizing snapshot_id expected"
  using assms by (cases rule: sip_step.cases) auto

lemma sip_step_finalize_failed_task:
  assumes "sip_step state (Some (Receive_finalize_response (Finalize_failed snapshot_id))) state'"
  shows "\<exists>expected. write_task state = Write_finalizing snapshot_id expected"
  using assms by (cases rule: sip_step.cases) auto

lemma system_step_delete_copy:
  assumes "system_step participants sys sys'" and "system_delete sys' \<noteq> None"
  shows "(system_delete sys' = system_delete sys
          \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
             \<or> (\<exists>snapshot_id published.
                   sip_step
                       (system_sip sys)
                       (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                       (system_sip sys'))
             \<or> (\<exists>snapshot_id.
                   sip_step
                       (system_sip sys)
                       (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                       (system_sip sys')
                   \<and> failed_finalize_handed (system_sip sys) snapshot_id \<subseteq> system_handed sys')))
         \<or> (\<exists>event shared_after.
               delete_step
                   (system_delete sys)
                   (delete_view (system_common sys))
                   event
                   (system_delete sys')
                   shared_after
               \<and> ((\<forall>result preserved. event \<noteq> Some (Delete_published result preserved))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)))"
  using assms
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  from sip_local_event_cases[OF sip_alone(3)] have nf: "\<forall>snapshot_id reported.
              event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and nd: "\<forall>reported shards. event \<noteq> Some (Receive_delete_published reported shards)" by simp_all
  from sip_step_copy_stays[OF sip_alone(2) nf nd conjunct1[OF sip_local_event_no_failure[OF sip_alone(3)]]] sip_alone(8)
  show ?thesis by simp
next
  case (shard_result result shard_after shared_after sip_after)
  from sip_step_copy_stays[OF shard_result(3)] shard_result(4)
  show ?thesis by simp
next
  case (delete_alone delete_after shared_after)
  with delete_alone show ?thesis by auto
next
  case (delete_request request sip_after delete_after)
  from sip_step_copy_stays[OF delete_request(2)] delete_request(3,4)
  show ?thesis by auto
next
  case (root_request_delete request delete_after root_after)
  then show ?thesis by auto
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
  then show ?thesis
    by (intro disjI2 exI[of _ "Some (Delete_published (Published publish_generation) (entry_indices (system_sip sys)))"]
        exI[of _ "delete_view (system_common sys)"]) auto
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  from sip_step_copy_stays[OF delete_report(3)] delete_report(4) delete_report(2)
  show ?thesis
    by (intro disjI2 exI[of _ "Some (Delete_reported (Delete_done reported_generation reported_shards))"]
        exI[of _ "delete_view (system_common sys)"]) auto
next
  case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
      finalize_after sip_after)
  then show ?thesis by (intro disjI1 conjI disjI2 exI[of _ snapshot_id] exI[of _ new_generation]) auto
next
  case (finalize_write_failed failed_id finalize_after shared_after sip_after)
  then show ?thesis by (intro disjI1 conjI disjI2 exI[of _ failed_id]) auto
next
  case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
  then show ?thesis by (intro disjI1 conjI disjI2 exI[of _ snapshot_id]) auto
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  from delete_fault_step_publish_failed[OF root_fail_answer_delete(4)] root_fail_answer_delete(6) assms(2)
  show ?thesis by simp
next
  case (delete_write_failed key delete_after shared_after sip_after)
  from dc_g3_failed_delete_ends[OF delete_write_failed(2)] delete_write_failed(4) assms(2)
  show ?thesis by simp
next
  case (finalize_request request finalize_after sip_after)
  from sip_step_copy_stays[OF finalize_request(2)] finalize_request(3,4)
  show ?thesis by auto
next
  case (delete_list request delete_after removal_after)
  then show ?thesis by auto
next
  case (restore_marker marker restore_after sip_after)
  from sip_step_copy_stays[OF restore_marker(3)] restore_marker(4,5)
  show ?thesis by auto
next
  case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
  from sip_step_root_resolved[OF root_resolve_adopt(3)] root_resolve_adopt(4)
  show ?thesis by auto
qed (auto)

primrec delete_position_old :: "delete_position \<Rightarrow> repository_data option"
  where "delete_position_old (List_root_blobs targets expected) = None"
  | "delete_position_old (Read_old_data targets expected root_blobs) = None"
  | "delete_position_old (List_index_containers targets expected root_blobs old) = None"
  | "delete_position_old (Rewrite_shards run rewrite_map) = Some (run_old run)"
  | "delete_position_old (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) = Some (run_old run)"
  | "delete_position_old (Report_deleted run rewrite_map new_data published removals) = None"
  | "delete_position_old (Emit_removal_list run rewrite_map new_data published removals) = None"

lemma delete_step_run:
  assumes "delete_step local shared event local' shared'"
  shows "(\<forall>run' rewrite_map'. local' = Some (Rewrite_shards run' rewrite_map')
           \<longrightarrow> (\<exists>rewrite_map. local = Some (Rewrite_shards run' rewrite_map))
             \<or> (\<exists>targets expected root_blobs. local = Some (List_index_containers
                                                                targets
                                                                expected
                                                                root_blobs
                                                                (run_old run'))
                                              \<and> expected = run_expected run'))
         \<and> (\<forall>run' rewrite_map' new_data'. local' = Some (Delete_Snapshots_Contract.Await_publication
                                                             run'
                                                             rewrite_map'
                                                             new_data')
           \<longrightarrow> (\<exists>rewrite_map. local = Some (Rewrite_shards run' rewrite_map))
             \<or> (\<exists>rewrite_map. local = Some (Delete_Snapshots_Contract.Await_publication
                                                run'
                                                rewrite_map
                                                new_data')))
         \<and> (\<forall>run' rewrite_map' new_data' published' removals'. local' = Some (Report_deleted
                                                                                  run'
                                                                                  rewrite_map'
                                                                                  new_data'
                                                                                  published'
                                                                                  removals')
           \<longrightarrow> (\<exists>rewrite_map. local = Some (Delete_Snapshots_Contract.Await_publication
                                              run'
                                              rewrite_map
                                              new_data'))
             \<or> local = Some (Report_deleted run' rewrite_map' new_data' published' removals'))"
  using assms unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE) auto


text \<open>
  The data a delete rewrites (its old data, read at the safe generation) has the shard generations
  of the master's copy until the delete reports.
\<close>

definition link_delete_copy :: "system \<Rightarrow> bool"
  where "link_delete_copy sys =
    (\<forall>position old. system_delete sys = Some position
       \<longrightarrow> delete_position_old position = Some old
       \<longrightarrow> finalize_copy_agrees sys old)"

lemma link_delete_copy_initial:
  assumes "system_initial sys"
  shows "link_delete_copy sys"
  using assms by (simp add: link_delete_copy_def system_initial_def delete_initial_def)

lemma link_delete_copy_step:
  assumes guarantee: "system_guarantee sys" and slot: "link_delete_slot sys" and safe: "link_expected_safe sys"
    and copy: "link_shard_copy sys" and dc: "link_delete_copy sys" and step: "system_step
                                                                                  participants
                                                                                  sys
                                                                                  sys'"
  shows "link_delete_copy sys'"
  unfolding link_delete_copy_def
proof (intro allI impI)
  fix position' old'
  assume new: "system_delete sys' = Some position'"
    and ex: "delete_position_old position' = Some old'"
  from system_step_handed_grows[OF step] have grows: "system_handed sys \<subseteq> system_handed sys'" .
  have not_emitting: "\<not> delete_position_emitting position'"
    using ex by (cases position') auto
  from guarantee have dg: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp add: system_guarantee_def)
  have present: "system_delete sys' \<noteq> None" using new by simp
  from system_step_delete_copy[OF step present] show "finalize_copy_agrees sys' old'"
  proof (rule disjE)
    assume first: "system_delete sys' = system_delete sys
                   \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                      \<or> (\<exists>snapshot_id published.
                             sip_step
                                 (system_sip sys)
                                 (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                                 (system_sip sys'))
                      \<or> (\<exists>snapshot_id.
                             sip_step
                                 (system_sip sys)
                                 (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                                 (system_sip sys')
                             \<and> failed_finalize_handed (system_sip sys) snapshot_id \<subseteq> system_handed sys'))"
    then have same: "system_delete sys' = system_delete sys"
      and rest: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                 \<or> (\<exists>snapshot_id published.
                        sip_step
                            (system_sip sys)
                            (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                            (system_sip sys'))
                 \<or> (\<exists>snapshot_id.
                        sip_step
                            (system_sip sys)
                            (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                            (system_sip sys')
                        \<and> failed_finalize_handed (system_sip sys) snapshot_id \<subseteq> system_handed sys')"
      by blast+
    from same new have old: "system_delete sys = Some position'" by simp
    from dc old ex have eq: "finalize_copy_agrees sys old'"
      using dc[unfolded link_delete_copy_def] old ex by blast
    show ?thesis
    proof (cases "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)")
      case True
      show ?thesis by (rule finalize_copy_agrees_frame[OF True grows eq])
    next
      case False
      from slot old not_emitting obtain expected' where
        deleting: "write_task (system_sip sys) = Write_deleting expected'"
        by (auto simp: link_delete_slot_def)
      from False rest consider
        (committed) snapshot_id published where
          "sip_step
               (system_sip sys)
               (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
               (system_sip sys')"
        | (aborted) snapshot_id where
          "sip_step
               (system_sip sys)
               (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
               (system_sip sys')"
        by blast
      then show ?thesis
      proof cases
        case committed
        from sip_step_finalize_done_task[OF committed] deleting
        show ?thesis by auto
      next
        case aborted
        from sip_step_finalize_failed_task[OF aborted] deleting
        show ?thesis by auto
      qed
    qed
  next
    assume "\<exists>event shared_after.
               delete_step
                   (system_delete sys)
                   (delete_view (system_common sys))
                   event
                   (system_delete sys')
                   shared_after
               \<and> ((\<forall>result preserved. event \<noteq> Some (Delete_published result preserved))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys))"
    then obtain event shared_after where
      fstep: "delete_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  event
                  (system_delete sys')
                  shared_after"
      and keep: "(\<forall>result preserved. event \<noteq> Some (Delete_published result preserved))
                 \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
      by blast
    have no_report: "\<forall>result preserved. event \<noteq> Some (Delete_published result preserved)"
      using delete_step_shape[OF fstep] new ex by (elim disjE exE conjE) auto
    with keep have copy_same:
      "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)" by blast
    note run = delete_step_run[OF fstep]
    have old_eq: "\<And>position. system_delete sys = Some position
         \<Longrightarrow> delete_position_old position = Some old'
         \<Longrightarrow> finalize_copy_agrees sys' old'"
    proof -
      fix position
      assume "system_delete sys = Some position" "delete_position_old position = Some old'"
      then have "finalize_copy_agrees sys old'"
        using dc[unfolded link_delete_copy_def] by blast
      from finalize_copy_agrees_frame[OF copy_same grows this]
      show "finalize_copy_agrees sys' old'" .
    qed
    show ?thesis
    proof (cases position')
      case (Rewrite_shards run' rewrite_map')
      with run new have "(\<exists>rewrite_map. system_delete sys = Some (Rewrite_shards run' rewrite_map))
                         \<or> (\<exists>targets expected root_blobs.
                               system_delete sys = Some (List_index_containers
                                                             targets
                                                             expected
                                                             root_blobs
                                                             (run_old run'))
                               \<and> expected = run_expected run')" by blast
      then show ?thesis
      proof (elim disjE exE conjE)
        fix rewrite_map
        assume pos: "system_delete sys = Some (Rewrite_shards run' rewrite_map)"
        from ex Rewrite_shards have "delete_position_old (Rewrite_shards run' rewrite_map) = Some old'" by simp
        from old_eq[OF pos this] show ?thesis .
      next
        fix targets expected root_blobs
        assume pos: "system_delete sys = Some (List_index_containers
                                                   targets
                                                   expected
                                                   root_blobs
                                                   (run_old run'))"
          and expected: "expected = run_expected run'"
        from dg pos have ok: "repository_data_at (system_store (system_common sys)) expected = Some (run_old run')"
          by (auto simp: delete_guarantee_def delete_view_def)
        from safe pos have "expected = safe_generation (system_sip sys)"
          by (auto simp: link_expected_safe_def)
        with copy obtain repository_data where
          data: "repository_data_at (system_store (system_common sys)) expected = Some repository_data"
          and gens: "finalize_copy_agrees sys repository_data"
          by (auto simp: link_shard_copy_def finalize_copy_agrees_def)
        from data ok have "repository_data = run_old run'" by simp
        with ex Rewrite_shards have old'_eq: "repository_data = old'" by simp
        with gens have "finalize_copy_agrees sys old'" by simp
        from finalize_copy_agrees_frame[OF copy_same grows this]
        show ?thesis .
      qed
    next
      case (Await_publication run' rewrite_map' new_data')
      with run new have "(\<exists>rewrite_map. system_delete sys = Some (Rewrite_shards run' rewrite_map))
                         \<or> (\<exists>rewrite_map. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                                        run'
                                                                        rewrite_map
                                                                        new_data'))"
        by blast
      then show ?thesis
      proof (elim disjE exE)
        fix rewrite_map
        assume pos: "system_delete sys = Some (Rewrite_shards run' rewrite_map)"
        from ex Await_publication have "delete_position_old (Rewrite_shards run' rewrite_map) = Some old'" by simp
        from old_eq[OF pos this] show ?thesis .
      next
        fix rewrite_map
        assume pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                   run'
                                                   rewrite_map
                                                   new_data')"
        from ex Await_publication have "delete_position_old (Delete_Snapshots_Contract.Await_publication
                                                                 run'
                                                                 rewrite_map
                                                                 new_data')
                                        =
                                         Some old'" by simp
        from old_eq[OF pos this] show ?thesis .
      qed
    next
      case (Report_deleted run' rewrite_map' new_data' published' removals')
      with ex show ?thesis by simp
    qed (use ex in simp_all)
  qed
qed

end
