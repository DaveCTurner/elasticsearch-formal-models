theory System_Metadata_Whole
  imports "Elasticsearch_Snapshots.System_Snapshot_Safety"
begin

section \<open>A snapshot with an entry has no partial metadata blob\<close>

text \<open>
  The root @{text "snap-"} and @{text "meta-"} blobs of a snapshot are written only by the finalizer, one
  blob at a time. A write that fails part-way leaves a partial blob under a name that held none, and the
  failure is reported in the same step in which the finalizer drops its position (the rule
  @{text finalize_write_failed}): the master removes the snapshot's entry in that step. So a snapshot with
  an entry never has a partial root metadata blob. The fact is by induction over the reachable states,
  from the writer of a new blob (@{thm store_new_blob}), the blobs that stay (@{thm system_step_store}) and
  the removal of the entry by the failure report (@{thm sip_step_finalize_failed_removes}).
\<close>

text \<open>
  A new partial blob in a step of the finalizer is the failure of a metadata write: the step reports it for
  the snapshot of the position that wrote it.
\<close>

lemma finalizer_fault_step_new_partial:
  assumes step: "finalizer_fault_step local shared event local' shared'"
    and absent: "finalize_store shared blob_name = None"
    and partial: "finalize_store shared' blob_name = Some Partial_blob_content"
  shows "\<exists>snapshot_id position. event = Some (Finalize_failure_reported snapshot_id)
                                \<and> local = Some position
                                \<and> finalize_position_snapshot position = snapshot_id"
proof -
  from step have "finalizer_step local shared event local' shared'
                  \<or> (\<exists>snapshot. event = Some (Finalize_failure_reported snapshot)
                                \<and> (\<exists>results expected existing metas outstanding.
                                     local = Some (Write_snapshot_metadata
                                                       snapshot
                                                       results
                                                       expected
                                                       existing
                                                       metas
                                                       outstanding)))
                  \<or> finalize_receive_publish_failed local shared local' shared'"
    unfolding finalizer_fault_step_def by blast
  then show ?thesis
  proof (elim disjE)
    assume "finalizer_step local shared event local' shared'"
    then have False
      unfolding finalizer_step_def
    proof (elim disjE conjE exE)
      assume "finalize_read_existing_data local shared local' shared'"
      with absent partial show False
        by (auto simp: finalize_read_existing_data_def dest!: read_blob_store split: if_splits)
    next
      assume "finalize_write_metadata_blob local shared local' shared'"
      then obtain name repository_store' where
        written: "(Write_succeeded, repository_store') \<in> write_blob
                                                             False
                                                             name
                                                             (metadata_blob_content name)
                                                             (finalize_store shared)"
        and shared': "shared' = shared\<lparr>
          finalize_store := repository_store',
          overwrote_blob := (overwrote_blob shared
                             \<or> metadata_overwritten (finalize_store shared) name)
        \<rparr>"
        unfolding finalize_write_metadata_blob_def by blast
      show False
      proof (cases "blob_name = name")
        case True
        from write_blob_succeeded[OF written] True shared' partial
        show False by simp
      next
        case False
        from write_blob_frame[OF written] False shared' absent partial
        show False by simp
      qed
    next
      fix snapshot expected request_results
      assume "finalize_start snapshot expected request_results local shared local' shared'"
      with absent partial show False by (auto simp: finalize_start_def)
    next
      fix new_data expected
      assume "finalize_send_write_index_gen new_data expected local shared local' shared'"
      with absent partial show False by (auto simp: finalize_send_write_index_gen_def)
    next
      fix new_generation
      assume "finalize_receive_published new_generation local shared local' shared'"
      with absent partial show False by (auto simp: finalize_receive_published_def)
    next
      fix cleanup_list
      assume "finalize_emit_cleanup_list cleanup_list local shared local' shared'"
      with absent partial show False by (auto simp: finalize_emit_cleanup_list_def)
    qed
    then show ?thesis by blast
  next
    assume "\<exists>snapshot. event = Some (Finalize_failure_reported snapshot)
                       \<and> (\<exists>results expected existing metas outstanding.
                            local = Some (Write_snapshot_metadata
                                              snapshot
                                              results
                                              expected
                                              existing
                                              metas
                                              outstanding))"
    then show ?thesis by auto
  next
    assume "finalize_receive_publish_failed local shared local' shared'"
    with absent partial show ?thesis by (auto simp: finalize_receive_publish_failed_def)
  qed
qed


theorem snapshot_metadata_whole:
  assumes "system_reachable sys" and "snapshot_id \<in> entry_snapshots (system_sip sys)"
    and "blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}"
  shows "system_store (system_common sys) blob_name \<noteq> Some Partial_blob_content"
  using assms
proof (induction arbitrary: snapshot_id blob_name rule: system.reachable.induct)
  case (reachable_initial state)
  then show ?case by (simp add: system_initial_def shard_initial_def shard_view_def)
next
  case (reachable_step state state')
  from reachable_step(2) obtain participants where step: "system_step participants state state'"
    by (auto simp: system_any_step_def)
  from system_guarantee_and_live_set[OF reachable_step(1)]
  have guarantee: "system_guarantee state" and live: "live_set state" by blast+
  from live have store_link: "link_store state"
    by (simp add: live_set_def live_set_held_def live_set_base_def snapshot_links_def)
  from guarantee have distinct: "distinct_snapshots (system_sip state)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  have derived: "blob_derived_snapshot blob_name = Some snapshot_id"
    using reachable_step.prems(2) by auto
  show ?case
  proof
    assume partial: "system_store (system_common state') blob_name = Some Partial_blob_content"
    show False
    proof (cases "system_store (system_common state) blob_name")
      case (Some content)
      from system_step_store(1)[OF guarantee step] Some partial
      have same: "system_store (system_common state) blob_name = Some Partial_blob_content" by auto
      from store_link Some reachable_step.prems(2)
      have "snapshot_id \<in> system_created state"
        by (auto simp: link_store_def)
      from step_entry_snapshots[OF this reachable_step.prems(1) step]
      have "snapshot_id \<in> entry_snapshots (system_sip state)" .
      from reachable_step.IH[OF this reachable_step.prems(2)] same
      show False by simp
    next
      case None
      from system_step_store(2)[OF guarantee step] None partial
      have written: "new_blob_written
                         participants
                         (system_common state)
                         (system_common state')
                         blob_name"
        by auto
      from written reachable_step.prems(2) have fin_in: "Finalize_component \<in> participants"
        by (auto simp: new_blob_written_def)
      from store_new_blob[OF guarantee step None _ derived] partial
      obtain position where position: "system_finalize state = Some position"
        and named: "finalize_position_snapshot position = snapshot_id"
        using reachable_step.prems(2) by auto
      from step fin_in show False
      proof (cases rule: system_step.cases)
        case (finalize_alone finalize_after shared_after)
        from finalize_alone have fstep: "finalizer_step
                                             (system_finalize state)
                                             (finalize_view (system_common state))
                                             None
                                             finalize_after
                                             shared_after"
          and eq: "state' = state\<lparr>
            system_finalize := finalize_after,
            system_common   := finalize_inject shared_after (system_common state)
          \<rparr>" by blast+
        from fstep have "finalizer_fault_step
                             (system_finalize state)
                             (finalize_view (system_common state))
                             None
                             finalize_after
                             shared_after"
          by (simp add: finalizer_fault_step_def)
        from finalizer_fault_step_new_partial[OF this, of blob_name] None partial eq
        show False by (auto simp: finalize_inject_def finalize_view_def)
      next
        case (finalize_write_failed failed_id finalize_after shared_after sip_after)
        from finalize_write_failed have fstep: "finalizer_fault_step
                                                    (system_finalize state)
                                                    (finalize_view (system_common state))
                                                    (Some (Finalize_failure_reported failed_id))
                                                    finalize_after
                                                    shared_after"
          and sip: "sip_step
                        (system_sip state)
                        (Some (Receive_finalize_response (Finalize_failed failed_id)))
                        sip_after"
          and eq: "state' = state\<lparr>
            system_finalize := finalize_after,
            system_sip      := sip_after,
            system_orphans  := system_orphans state \<union> failed_finalize_orphans (system_finalize state),
            system_handed   := system_handed state \<union> failed_finalize_handed (system_sip state) failed_id,
            system_common   := finalize_inject shared_after (system_common state)
          \<rparr>" by blast+
        from finalizer_fault_step_new_partial[OF fstep, of blob_name] None partial eq position
        obtain other_position where "system_finalize state = Some other_position"
          and "finalize_position_snapshot other_position = failed_id"
          by (auto simp: finalize_inject_def finalize_view_def)
        with position named have "failed_id = snapshot_id" by simp
        with sip_step_finalize_failed_removes[OF distinct sip] eq reachable_step.prems(1)
        show False by simp
      next
        case (root_publish_finalize new_generation root_after shared_after fin_snapshot expected existing new_data
            finalize_after sip_after)
        from root_publish_finalize have rstep: "root_protocol_step
                                                    (system_root state)
                                                    (root_view (system_common state))
                                                    (Some (Root_answered (Published new_generation)))
                                                    root_after
                                                    shared_after"
          and eq: "state' = state\<lparr>
            system_root     := root_after,
            system_finalize := finalize_after,
            system_sip      := sip_after,
            system_common   := root_inject shared_after (system_common state)
          \<rparr>"
          by blast+
        from root_step_store[OF rstep] None partial eq reachable_step.prems(2)
        show False by (auto simp: root_inject_def root_view_def split: if_splits)
      qed (use None partial in auto)
    qed
  qed
qed

text \<open>
  The guard of the finalize start that the state implies and that @{thm finalize_start_guards_implied} left
  out (the master offers the finalize of a snapshot it has an entry for): the root @{text "snap-"} and @{text "meta-"} blobs of the snapshot are clear
  (@{const metadata_clear}), because each is absent or holds the complete content of its name.
\<close>

theorem finalize_start_metadata_clear:
  assumes reachable: "system_reachable sys"
    and "sip_step
             (system_sip sys)
             (Some (Send_finalize_request (Finalize_start snapshot_id expected request_results)))
             sip_after"
  shows "metadata_clear (system_store (system_common sys)) (Snapshot_info_blob snapshot_id)
         \<and> metadata_clear (system_store (system_common sys)) (Global_metadata_blob snapshot_id)"
proof -
  from sip_step_send_finalize_entry[OF assms(2)] obtain entry where
    "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id" by blast
  then have member: "snapshot_id \<in> entry_snapshots (system_sip sys)" by (auto simp: entry_snapshots_def)
  from system_guarantee_and_live_set[OF reachable]
  have live: "live_set sys" by blast
  then have "link_store_typed sys" by (simp add: live_set_def live_set_held_def live_set_base_def)
  then have typed: "\<forall>blob_name content. system_store (system_common sys) blob_name = Some content
                       \<longrightarrow> content_fits blob_name content"
    by (simp add: link_store_typed_def store_typed_def)
  have clear: "\<And>blob_name. blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}
      \<Longrightarrow> metadata_clear (system_store (system_common sys)) blob_name"
  proof -
    fix blob_name
    assume named: "blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}"
    from snapshot_metadata_whole[OF reachable member named]
    have whole: "system_store (system_common sys) blob_name \<noteq> Some Partial_blob_content" .
    show "metadata_clear (system_store (system_common sys)) blob_name"
    proof (cases "system_store (system_common sys) blob_name")
      case None
      then show ?thesis by (simp add: metadata_clear_def)
    next
      case (Some content)
      from typed Some have fits: "content_fits blob_name content" by blast
      from Some whole have complete: "content \<noteq> Partial_blob_content" by simp
      from named have "blob_name = Snapshot_info_blob snapshot_id
                       \<or> blob_name = Global_metadata_blob snapshot_id"
        by simp
      then show ?thesis
        using Some fits complete by (auto simp: metadata_clear_def content_fits_def metadata_blob_content_def)
    qed
  qed
  show ?thesis using clear by simp
qed

end
