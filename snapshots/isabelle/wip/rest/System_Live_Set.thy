theory System_Live_Set
  imports "System_Live_Uuids"
begin

section \<open>The snapshot ids of the lists are minted and have no entry\<close>

text \<open>
  The snapshot ids of the lists are minted and have no entry (live_fresh_snapshots, L1b), and the live set (live_set) as the conjunction of the clauses, with its induction over the system steps.
\<close>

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
  case (abandon key blobs containers)
  from system_removal.removal_abandon_effect[OF abandon(2)]
  obtain entry
    where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                         (key \<mapsto> entry\<lparr>
                           removal_blobs_left      := removal_blobs_left entry - blobs,
                           removal_containers_left := removal_containers_left entry - containers
                         \<rparr>)\<rparr>"
    by blast
  from assms(2) local' have "record' \<in> ran ((removal_records local)
      (key \<mapsto> entry\<lparr>
        removal_blobs_left      := removal_blobs_left entry - blobs,
        removal_containers_left := removal_containers_left entry - containers
      \<rparr>))" by simp
  from removal_update_blobs[OF has_entry _ this, of "listable_blobs local (removal_store shared)"] show ?thesis
    by (auto simp: removal_record_blobs_def)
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
    next
      case (repository_cleanup_list old blobs containers removal_after)
      from repository_cleanup_list have rstep: "system_removal.removal_step
                                                    (system_removal sys)
                                                    (removal_shared_of sys)
                                                    (Some (Delete_list_received (Delete_cleanup_list blobs containers)))
                                                    removal_after
                                                    (removal_shared_of sys)"
        and ready: "repository_cleanup_ready sys old"
        and list: "repository_cleanup_removals
                       (system_store (system_common sys))
                       old
                       (safe_generation (system_sip sys))
                       (held_indices (system_sip sys))
                   =
                    (blobs, containers)"
        and new: "sys' = sys\<lparr>system_removal := removal_after\<rparr>"
        by blast+
      from rstep have create: "system_removal.removal_create_record
                                   blobs
                                   containers
                                   (system_removal sys)
                                   (removal_shared_of sys)
                                   removal_after
                                   (removal_shared_of sys)"
        by (cases rule: system_removal.removal_step_cases) auto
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
          from cleanup_list_fresh[OF assms(1) store ready list this derived] new
          show ?thesis by simp
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)). record' = record"
          with member derived old_ok show ?thesis by blast
        qed
      qed
    qed auto
  qed
qed

end
