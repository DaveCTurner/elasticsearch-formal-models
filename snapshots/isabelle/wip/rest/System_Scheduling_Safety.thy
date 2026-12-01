theory System_Scheduling_Safety
  imports "System_Concurrent_Safety"
begin

section \<open>A snapshot and a delete together: scheduling exclusion\<close>

text \<open>
  The master serialises its work on the repository: at most one shard snapshot per shard is active, a
  delete executes only when no snapshot is in progress and while it executes nothing else works on
  the repository, a repository cleanup runs only when nothing else is in progress, and at most one
  write holds the root write slot. Each of the four predicates is defined over the state of the
  system, not only over the master's entries: it also says that the components that do the work (the
  shard snapshotters, the finalizer, the delete) are idle when the master says they must be.
\<close>

definition at_most_one_active_shard_snapshot :: "system \<Rightarrow> bool"
  where "at_most_one_active_shard_snapshot sys = (\<forall>key. active_shard_snapshots sys key \<le> 1)"

text \<open>
  While a delete executes (a deletion entry of the master is started), it is the only one (the queue
  holds at most the started delete and one waiting), no shard snapshot is active (in the entries or at
  a data node), no finalize holds the write slot (a finalize that already reported may still be
  cleaning up its blobs), and the delete in flight, if any, is the executing one.
\<close>

definition no_delete_overlap :: "system \<Rightarrow> bool"
  where "no_delete_overlap sys =
    (deletion_queue_shape (deletions (system_sip sys))
     \<and> (executing_deletion (deletions (system_sip sys))
         \<longrightarrow> (\<forall>entry \<in> set (entries (system_sip sys)). \<not> has_init entry)
           \<and> (\<forall>key. system_shard sys key = None)
           \<and> (\<forall>snapshot_id expected. write_task (system_sip sys) \<noteq> Write_finalizing snapshot_id expected)
           \<and> (\<forall>position. system_finalize sys = Some position \<longrightarrow> finalize_position_emitting position))
     \<and> (\<forall>position. system_delete sys = Some position \<longrightarrow> \<not> delete_position_emitting position
          \<longrightarrow> executing_deletion (deletions (system_sip sys))))"

text \<open>
  A repository cleanup runs only with no snapshot entry and no deletion entry, so nothing is in flight:
  no shard snapshot, no finalize and no delete that has not reported, and the write slot is free.
\<close>

definition cleanup_exclusive :: "system \<Rightarrow> bool"
  where "cleanup_exclusive sys =
    (\<forall>cleanup_generation. cleanup (system_sip sys) = Some cleanup_generation
       \<longrightarrow> cleanup_generation = safe_generation (system_sip sys)
         \<and> entries (system_sip sys) = []
         \<and> deletions (system_sip sys) = []
         \<and> (write_task (system_sip sys) = Write_idle \<or> write_task (system_sip sys) = Write_choosing)
         \<and> (\<forall>key. system_shard sys key = None)
         \<and> (\<forall>position. system_finalize sys = Some position \<longrightarrow> finalize_position_emitting position)
         \<and> (\<forall>position. system_delete sys = Some position \<longrightarrow> delete_position_emitting position))"

text \<open>
  At most one writer holds the root write slot: the slot holds one write, it expects a generation not above the safe
  generation (the resolution of an indeterminate write moves the safe generation under a waiting write), no cleanup runs with it, the finalize in it is for a completed entry and the delete in
  it is the executing one, every entry and deletion expects the safe generation, and a finalize and a
  delete that have not reported are never both in flight.
\<close>

definition at_most_one_root_writer :: "system \<Rightarrow> bool"
  where "at_most_one_root_writer sys =
    ((\<forall>snapshot_id expected. write_task (system_sip sys) = Write_finalizing snapshot_id expected
        \<longrightarrow> expected \<le> safe_generation (system_sip sys)
          \<and> cleanup (system_sip sys) = None
          \<and> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id \<and> completed entry))
     \<and> (\<forall>expected. write_task (system_sip sys) = Write_deleting expected
        \<longrightarrow> expected \<le> safe_generation (system_sip sys)
          \<and> cleanup (system_sip sys) = None
          \<and> executing_deletion (deletions (system_sip sys)))
     \<and> (\<forall>entry \<in> set (entries (system_sip sys)). repository_state_id entry = safe_generation (system_sip sys))
     \<and> (\<forall>deletion \<in> set (deletions (system_sip sys)).
           deletion_repository_state_id deletion = safe_generation (system_sip sys))
     \<and> (\<forall>finalize_pos delete_pos. system_finalize sys = Some finalize_pos \<longrightarrow> system_delete sys = Some delete_pos
          \<longrightarrow> finalize_position_emitting finalize_pos \<or> delete_position_emitting delete_pos))"

lemma sip_guarantee_of_reachable:
  assumes "system_reachable sys"
  shows "queueing (system_sip sys)" and "exclusion (system_sip sys)" and "executing_queued (system_sip sys)"
  using system_guarantee_holds_unconditional[OF assms] by (simp_all add: system_guarantee_def sip_guarantee_def)

lemma links_of_reachable:
  assumes "system_reachable sys"
  shows "link_finalize_slot sys" and "link_delete_slot sys" and "link_records_active sys"
proof -
  from system_guarantee_and_live_set[OF assms] have "live_set sys" by blast
  then show "link_finalize_slot sys" and "link_delete_slot sys" and "link_records_active sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def snapshot_links_def)
qed

lemma no_records_without_active:
  assumes "system_reachable sys" and "\<forall>entry \<in> set (entries (system_sip sys)). \<not> has_init entry"
  shows "system_shard sys key = None"
proof (rule ccontr)
  assume "system_shard sys key \<noteq> None"
  then obtain shard_record where "system_shard sys key = Some shard_record" by auto
  then have "\<exists>entry \<in> set (entries (system_sip sys)). has_active entry key"
    using links_of_reachable(3)[OF assms(1)] unfolding link_records_active_def by (cases key) force
  then obtain entry where "entry \<in> set (entries (system_sip sys))" "has_active entry key" ..
  with assms(2) show False by (cases key) (force simp: has_active_def has_init_def)
qed

lemma no_finalize_in_flight_when_slot_not_finalizing:
  assumes "system_reachable sys" and "\<forall>snapshot_id expected. write_task (system_sip sys) \<noteq> Write_finalizing snapshot_id expected"
    and "system_finalize sys = Some position"
  shows "finalize_position_emitting position"
proof (rule ccontr)
  assume "\<not> finalize_position_emitting position"
  with links_of_reachable(1)[OF assms(1)] assms(3)
  obtain expected where
    "write_task (system_sip sys) = Write_finalizing (finalize_position_snapshot position) expected"
    by (auto simp: link_finalize_slot_def)
  with assms(2) show False by blast
qed

theorem scheduling_exclusion:
  assumes "system_reachable sys"
  shows "at_most_one_active_shard_snapshot sys" and "no_delete_overlap sys"
    and "cleanup_exclusive sys" and "at_most_one_root_writer sys"
proof -
  note queueing = sip_guarantee_of_reachable(1)[OF assms] and exclusion = sip_guarantee_of_reachable(2)[OF assms]
    and executing = sip_guarantee_of_reachable(3)[OF assms]
  note slot = links_of_reachable(1)[OF assms] and delete_slot = links_of_reachable(2)[OF assms]
  show "at_most_one_active_shard_snapshot sys"
    using at_most_one_active_shard_snapshot[OF assms] by (simp add: at_most_one_active_shard_snapshot_def)
  from exclusion have shape: "deletion_queue_shape (deletions (system_sip sys))"
    and excludes: "executing_deletion (deletions (system_sip sys))
                   \<longrightarrow> (\<forall>entry \<in> set (entries (system_sip sys)). \<not> has_init entry)
                     \<and> (\<forall>snapshot_id generation. write_task (system_sip sys) \<noteq> Write_finalizing snapshot_id generation)"
    and slot_excl: "write_slot_exclusion (system_sip sys)"
    by (simp_all add: exclusion_def delete_excludes_work_def no_active_shard_while_executing_def)
  show "no_delete_overlap sys"
    unfolding no_delete_overlap_def
  proof (intro conjI)
    from shape show "deletion_queue_shape (deletions (system_sip sys))" .
    show "executing_deletion (deletions (system_sip sys))
          \<longrightarrow> (\<forall>entry \<in> set (entries (system_sip sys)). \<not> has_init entry)
            \<and> (\<forall>key. system_shard sys key = None)
            \<and> (\<forall>snapshot_id expected. write_task (system_sip sys) \<noteq> Write_finalizing snapshot_id expected)
            \<and> (\<forall>position. system_finalize sys = Some position \<longrightarrow> finalize_position_emitting position)"
    proof
      assume exec: "executing_deletion (deletions (system_sip sys))"
      from excludes exec have no_active: "\<forall>entry \<in> set (entries (system_sip sys)). \<not> has_init entry" by blast
      from excludes exec have not_finalizing:
        "\<forall>snapshot_id expected. write_task (system_sip sys) \<noteq> Write_finalizing snapshot_id expected" by blast
      from no_records_without_active[OF assms no_active]
      have "\<forall>key. system_shard sys key = None" by blast
      with no_active not_finalizing no_finalize_in_flight_when_slot_not_finalizing[OF assms not_finalizing]
      show "(\<forall>entry \<in> set (entries (system_sip sys)). \<not> has_init entry)
            \<and> (\<forall>key. system_shard sys key = None)
            \<and> (\<forall>snapshot_id expected. write_task (system_sip sys) \<noteq> Write_finalizing snapshot_id expected)
            \<and> (\<forall>position. system_finalize sys = Some position \<longrightarrow> finalize_position_emitting position)"
        by blast
    qed
    show "\<forall>position. system_delete sys = Some position \<longrightarrow> \<not> delete_position_emitting position
          \<longrightarrow> executing_deletion (deletions (system_sip sys))"
    proof (intro allI impI)
      fix position
      assume "system_delete sys = Some position" and "\<not> delete_position_emitting position"
      with delete_slot obtain expected where "write_task (system_sip sys) = Write_deleting expected"
        by (auto simp: link_delete_slot_def)
      with slot_excl show "executing_deletion (deletions (system_sip sys))" by (auto simp: write_slot_exclusion_def)
    qed
  qed
  show "cleanup_exclusive sys"
    unfolding cleanup_exclusive_def
  proof (intro allI impI)
    fix cleanup_generation
    assume cleaning: "cleanup (system_sip sys) = Some cleanup_generation"
    from exclusion cleaning have base: "cleanup_generation = safe_generation (system_sip sys)
                                        \<and> entries (system_sip sys) = []
                                        \<and> deletions (system_sip sys) = []"
      by (auto simp: exclusion_def cleanup_excludes_operations_def)
    from cleanup_not_with_write[OF exclusion cleaning]
    have free:
      "write_task (system_sip sys) = Write_idle \<or> write_task (system_sip sys) = Write_choosing" .
    from base have no_entries: "\<forall>entry \<in> set (entries (system_sip sys)). \<not> has_init entry" by simp
    from free have not_finalizing: "\<forall>snapshot_id expected. write_task (system_sip sys) \<noteq> Write_finalizing snapshot_id expected"
      and not_deleting: "\<forall>expected. write_task (system_sip sys) \<noteq> Write_deleting expected" by auto
    have "\<forall>position. system_delete sys = Some position \<longrightarrow> delete_position_emitting position"
    proof (intro allI impI)
      fix position
      assume "system_delete sys = Some position"
      show "delete_position_emitting position"
      proof (rule ccontr)
        assume "\<not> delete_position_emitting position"
        with delete_slot \<open>system_delete sys = Some position\<close> not_deleting
        show False
          by (auto simp: link_delete_slot_def)
      qed
    qed
    with base free no_records_without_active[OF assms no_entries]
      no_finalize_in_flight_when_slot_not_finalizing[OF assms not_finalizing]
    show "cleanup_generation = safe_generation (system_sip sys)
          \<and> entries (system_sip sys) = []
          \<and> deletions (system_sip sys) = []
          \<and> (write_task (system_sip sys) = Write_idle \<or> write_task (system_sip sys) = Write_choosing)
          \<and> (\<forall>key. system_shard sys key = None)
          \<and> (\<forall>position. system_finalize sys = Some position \<longrightarrow> finalize_position_emitting position)
          \<and> (\<forall>position. system_delete sys = Some position \<longrightarrow> delete_position_emitting position)"
      by blast
  qed
  show "at_most_one_root_writer sys"
    unfolding at_most_one_root_writer_def
  proof (intro conjI; intro allI impI ballI)
    fix snapshot_id expected
    assume "write_task (system_sip sys) = Write_finalizing snapshot_id expected"
    with slot_excl show "expected \<le> safe_generation (system_sip sys)
                         \<and> cleanup (system_sip sys) = None
                         \<and> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                                     \<and> completed entry)"
      by (auto simp: write_slot_exclusion_def)
  next
    fix expected
    assume "write_task (system_sip sys) = Write_deleting expected"
    with slot_excl show "expected \<le> safe_generation (system_sip sys)
                         \<and> cleanup (system_sip sys) = None
                         \<and> executing_deletion (deletions (system_sip sys))"
      by (auto simp: write_slot_exclusion_def)
  next
    fix entry
    assume "entry \<in> set (entries (system_sip sys))"
    with exclusion show "repository_state_id entry = safe_generation (system_sip sys)"
      by (auto simp: exclusion_def operations_expect_safe_generation_def)
  next
    fix deletion
    assume "deletion \<in> set (deletions (system_sip sys))"
    with exclusion show "deletion_repository_state_id deletion = safe_generation (system_sip sys)"
      by (auto simp: exclusion_def operations_expect_safe_generation_def)
  next
    fix finalize_pos delete_pos
    assume fin: "system_finalize sys = Some finalize_pos" and del: "system_delete sys = Some delete_pos"
    show "finalize_position_emitting finalize_pos \<or> delete_position_emitting delete_pos"
    proof (rule ccontr)
      assume "\<not> (finalize_position_emitting finalize_pos \<or> delete_position_emitting delete_pos)"
      then have "\<not> finalize_position_emitting finalize_pos" "\<not> delete_position_emitting delete_pos" by simp_all
      with slot delete_slot fin del show False by (auto simp: link_finalize_slot_def link_delete_slot_def)
    qed
  qed
qed

subsection \<open>The delete waits, and a snapshot that arrives during a delete is queued\<close>

text \<open>
  A delete starts to execute only when no snapshot is in progress: in every step that makes a deletion
  entry started where none was, the entries are empty afterwards (a delete request with no entry
  writing, or the end of the operation that was running).
\<close>

theorem delete_waits_for_snapshots:
  assumes "system_reachable sys" and "system_step participants sys sys'"
    and "\<not> executing_deletion (deletions (system_sip sys))"
    and "executing_deletion (deletions (system_sip sys'))"
  shows "entries (system_sip sys') = []"
proof -
  from system_step_sip_indices[OF assms(2)] show ?thesis
  proof (elim disjE)
    assume "same_except_slot (system_sip sys) (system_sip sys')"
    with assms(3,4) show ?thesis by (simp add: same_except_slot_def)
  next
    assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> event_indices event \<subseteq> system_minted_indices sys'
                    \<and> (event_indices event \<noteq> {} \<longrightarrow> create_indices_ok sys event)"
    then obtain event where "sip_step (system_sip sys) event (system_sip sys')" by blast
    from delete_start_no_entries[OF sip_guarantee_of_reachable(1)[OF assms(1)] assms(3) this assms(4)]
    show ?thesis .
  qed
qed

text \<open>
  While a delete executes, every shard of every entry is queued (a snapshot that arrives then has all
  its shards queued, and none starts until the delete ends), and no shard snapshotter has a shard
  snapshot of any of them running.
\<close>

theorem snapshot_during_delete_queued:
  assumes "system_reachable sys" and "executing_deletion (deletions (system_sip sys))"
    and "entry \<in> set (entries (system_sip sys))" and "shards entry key = Some status"
  shows "status = Shard_Snapshot_Status.Shard_queued"
    and "\<forall>other_key. system_shard sys other_key = None"
proof -
  from sip_guarantee_of_reachable(3)[OF assms(1)] assms
  show "status = Shard_Snapshot_Status.Shard_queued"
    by (cases key) (auto simp: executing_queued_def)
  from scheduling_exclusion(2)[OF assms(1)] assms(2)
  show "\<forall>other_key. system_shard sys other_key = None"
    by (auto simp: no_delete_overlap_def)
qed

subsection \<open>Dedup against delete\<close>

text \<open>
  A shard snapshot reuses the data blobs of the shard generation it builds on (the generation the
  master handed over, SIP-G2). A delete of an earlier snapshot removes blobs that the snapshots it
  removes used and no remaining snapshot uses. The two cannot race: a shard generation that an entry
  or the master holds is complete in the store (K1), and no blob of it (the generation blob and the
  data blobs it lists) is on a removal list, on a removal still to run, or in a container the delete
  is about to drop (K2, K3), so a shard snapshot that reuses one of them finds it present and no
  removal takes it.
\<close>

theorem held_generation_never_listed:
  assumes "system_reachable sys" and "held_generation sys index shard uuid"
  shows "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
    and "\<And>key removal_entry. removal_records (system_removal sys) key = Some removal_entry
           \<Longrightarrow> removal_blobs_left removal_entry
               \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}
             \<and> index \<notin> removal_containers_left removal_entry"
    and "pending_blobs sys \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}"
    and "index \<notin> pending_containers sys"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have live: "live_set sys" by blast
  then have ok: "link_held_ok sys" and unlisted: "link_held_unlisted sys" and containers: "link_held_containers sys"
    and pending: "link_held_pending_blobs sys" and pending_containers: "link_held_pending_containers sys"
    by (simp_all add: live_set_def live_set_held_def)
  from ok assms(2) show "shard_generation_blob_ok
                             (system_store (system_common sys))
                             index
                             shard
                             uuid"
    by (simp add: link_held_ok_def)
  show "\<And>key removal_entry. removal_records (system_removal sys) key = Some removal_entry
           \<Longrightarrow> removal_blobs_left removal_entry
               \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}
             \<and> index \<notin> removal_containers_left removal_entry"
  proof -
    fix key removal_entry
    assume record_found: "removal_records (system_removal sys) key = Some removal_entry"
    from unlisted record_found assms(2) have "removal_blobs_left removal_entry
                 \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}"
      unfolding link_held_unlisted_def by blast
    moreover from containers record_found assms(2) have "index \<notin> removal_containers_left removal_entry"
      unfolding link_held_containers_def by blast
    ultimately show "removal_blobs_left removal_entry
                 \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}
                     \<and> index \<notin> removal_containers_left removal_entry" by blast
  qed
  from pending assms(2) show "pending_blobs sys \<inter> generation_blobs
                                                      (system_store (system_common sys))
                                                      index
                                                      shard
                                                      uuid
                              =
                               {}"
    by (simp add: link_held_pending_blobs_def)
  from pending_containers assms(2) show "index \<notin> pending_containers sys"
    unfolding link_held_pending_containers_def by blast
qed

text \<open>
  The race as a theorem about the shard snapshot in flight: an entry that has a shard started on the
  generation @{text uuid} (the generation blob the shard snapshot builds on, and so the source of
  the data blobs it may reuse) has every data blob of that generation present, on no removal list and
  on no list still to be emitted.
\<close>

theorem dedup_blobs_not_removed:
  assumes "system_reachable sys"
    and "entry \<in> set (entries (system_sip sys))"
    and "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init (Shard_generation uuid))"
    and "data_blob \<in> blob_children (system_store (system_common sys)) (Shard_generation_blob
                                                                           index
                                                                           shard
                                                                           uuid)"
  shows "data_blob \<in> present_blobs (system_store (system_common sys))"
    and "\<And>key removal_entry. removal_records (system_removal sys) key = Some removal_entry
           \<Longrightarrow> data_blob \<notin> removal_blobs_left removal_entry"
    and "data_blob \<notin> pending_blobs sys"
proof -
  from assms(2,3) have held: "held_generation sys index shard uuid"
    by (auto simp: held_generation_def shard_held_def)
  note facts = held_generation_never_listed[OF assms(1) held]
  have in_blobs: "data_blob \<in> generation_blobs (system_store (system_common sys)) index shard uuid"
    using assms(4) by (simp add: generation_blobs_def)
  from facts(1) assms(4) show "data_blob \<in> present_blobs (system_store (system_common sys))"
    by (auto simp: shard_generation_blob_ok_def blob_children_def)
  from facts(2) in_blobs show "\<And>key removal_entry. removal_records (system_removal sys) key = Some removal_entry
           \<Longrightarrow> data_blob \<notin> removal_blobs_left removal_entry" by blast
  from facts(3) in_blobs show "data_blob \<notin> pending_blobs sys" by blast
qed

end
