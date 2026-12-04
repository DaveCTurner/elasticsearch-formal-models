theory Snapshots_In_Progress_Write_Slot
  imports Snapshots_In_Progress_Exclusion
begin

section \<open>The write slot, the cleanup and the restores (SIP-G4, SIP-G5, SIP-G7)\<close>

text \<open>
  The preservation of the remaining clauses of @{text exclusion} by every rule, and the lemma
  that puts the six together.
\<close>

subsection \<open>Preservation of the other clauses\<close>

lemma init_not_completed: "shards entry key = Some (Shard_init generation) \<Longrightarrow> \<not> completed entry"
proof
  assume started: "shards entry key = Some (Shard_init generation)" and finished: "completed entry"
  from completed_not_init[OF finished] started show False by blast
qed

lemma hand_over_shard_ids:
  "\<forall>entry \<in> set (hand_over_shard key generation entry_list). \<exists>original \<in> set entry_list.
      repository_state_id entry = repository_state_id original"
  by (induction entry_list) auto

lemma start_queued_shards_ids:
  "\<forall>entry \<in> set (start_queued_shards start_generation started_keys entry_list). \<exists>original \<in> set entry_list.
      repository_state_id entry = repository_state_id original"
proof (induction entry_list arbitrary: started_keys)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof
    fix entry
    assume "entry \<in> set (start_queued_shards start_generation started_keys (first # rest))"
    then consider (head) "repository_state_id entry = repository_state_id first"
      | (tail) started where "entry \<in> set (start_queued_shards start_generation started rest)"
      by (auto simp: Let_def)
    then show "\<exists>original \<in> set (first # rest). repository_state_id entry = repository_state_id original"
    proof cases
      case head
      then show ?thesis by auto
    next
      case tail
      with Cons.IH show ?thesis by (metis list.set_intros(2))
    qed
  qed
qed

lemma rebase_entries_ids:
  "\<forall>entry \<in> set (rebase_entries old_generation new_generation entry_list). \<exists>original \<in> set entry_list.
      (repository_state_id original = old_generation \<longrightarrow> repository_state_id entry = new_generation)
      \<and> (repository_state_id original \<noteq> old_generation \<longrightarrow> repository_state_id entry = repository_state_id original)"
  by (auto simp: rebase_entries_def)

lemma deletions_without_snapshots_fields:
  "\<forall>deletion \<in> set (deletions_without_snapshots deleted deletion_list). \<exists>original \<in> set deletion_list.
      deletion_snapshots deletion \<subseteq> deletion_snapshots original
      \<and> deletion_repository_state_id deletion = deletion_repository_state_id original"
  by (auto simp: deletions_without_snapshots_def)

text \<open>
  Where a delete entry after a commit step comes from: it has the snapshot ids of an entry before
  the step started the ready delete and re-based the expected generation, and the generation is
  the new one if the original expected the old one.
\<close>

lemma rebase_ready_deletions_origin:
  assumes "deletion \<in> set (rebase_deletions
                               old_generation
                               new_generation
                               (start_ready_deletions entry_list deletion_list))"
  shows "\<exists>original \<in> set deletion_list.
      deletion_snapshots deletion = deletion_snapshots original
      \<and> (deletion_repository_state_id original = old_generation \<longrightarrow>
          deletion_repository_state_id deletion = new_generation)
      \<and> (deletion_repository_state_id original \<noteq> old_generation \<longrightarrow>
          deletion_repository_state_id deletion = deletion_repository_state_id original)"
proof -
  from assms rebase_deletions_fields obtain ready where ready:
    "ready \<in> set (start_ready_deletions entry_list deletion_list)"
    "deletion_snapshots deletion = deletion_snapshots ready"
    "deletion_repository_state_id ready = old_generation \<longrightarrow> deletion_repository_state_id deletion = new_generation"
    "deletion_repository_state_id ready \<noteq> old_generation \<longrightarrow>
      deletion_repository_state_id deletion = deletion_repository_state_id ready"
    by metis
  from start_ready_deletions_snapshots ready(1) obtain original where
    "original \<in> set deletion_list" "deletion_snapshots ready = deletion_snapshots original"
    "deletion_repository_state_id ready = deletion_repository_state_id original" by blast
  with ready show ?thesis by auto
qed

lemma write_slot_exclusion_abort:
  assumes "write_slot_exclusion state" and "write_task state' = write_task state"
    and "safe_generation state' = safe_generation state" and "cleanup state' = cleanup state"
    and "entries state' = abort_entries targets (entries state)"
    and "executing_deletion (deletions state) \<Longrightarrow> executing_deletion (deletions state')"
  shows "write_slot_exclusion state'"
proof -
  from assms(1) have finalizing: "\<And>snapshot_id generation.
      write_task state = Write_finalizing snapshot_id generation \<Longrightarrow>
      generation \<le> safe_generation state
      \<and> cleanup state = None
      \<and> (\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id \<and> completed entry)"
    and deleting: "\<And>generation. write_task state = Write_deleting generation \<Longrightarrow>
      generation \<le> safe_generation state
      \<and> cleanup state = None
      \<and> executing_deletion (deletions state)"
    by (auto simp: write_slot_exclusion_def)
  show ?thesis unfolding write_slot_exclusion_def
  proof (rule conjI)
    show "\<forall>snapshot_id generation. write_task state' = Write_finalizing snapshot_id generation \<longrightarrow>
        generation \<le> safe_generation state'
        \<and> cleanup state' = None
        \<and> (\<exists>entry \<in> set (entries state'). snapshot entry = snapshot_id \<and> completed entry)"
    proof (intro allI impI)
    fix snapshot_id generation
    assume slot: "write_task state' = Write_finalizing snapshot_id generation"
    with assms(2) have "write_task state = Write_finalizing snapshot_id generation" by simp
    from finalizing[OF this] obtain entry
      where "generation \<le> safe_generation state" "cleanup state = None" "entry \<in> set (entries state)"
        "snapshot entry = snapshot_id" "completed entry" by blast
    then have "entry \<in> set (entries state')"
      using assms(5) abort_entries_completed[of entry "entries state" targets] by simp
    show "generation \<le> safe_generation state'
          \<and> cleanup state' = None
          \<and> (\<exists>entry \<in> set (entries state'). snapshot entry = snapshot_id \<and> completed entry)"
    proof (intro conjI)
      show "generation \<le> safe_generation state'" using \<open>generation \<le> safe_generation state\<close> assms(3) by simp
      show "cleanup state' = None" using \<open>cleanup state = None\<close> assms(4) by simp
      show "\<exists>entry \<in> set (entries state'). snapshot entry = snapshot_id \<and> completed entry"
        using \<open>entry \<in> set (entries state')\<close> \<open>snapshot entry = snapshot_id\<close> \<open>completed entry\<close> by blast
    qed
    qed
  next
    show "\<forall>generation. write_task state' = Write_deleting generation \<longrightarrow>
        generation \<le> safe_generation state'
        \<and> cleanup state' = None
        \<and> executing_deletion (deletions state')"
    proof (intro allI impI)
    fix generation
    assume slot: "write_task state' = Write_deleting generation"
    with assms(2) have "write_task state = Write_deleting generation" by simp
    from deleting[OF this] assms(3,4,6) show
      "generation \<le> safe_generation state'
       \<and> cleanup state' = None
       \<and> executing_deletion (deletions state')"
      by simp
    qed
  qed
qed

lemma write_slot_exclusion_preserved:
  assumes "exclusion state" and "sip_step state event state'"
  shows "write_slot_exclusion state'"
proof -
  from assms(1) have write_slot: "write_slot_exclusion state" by (simp add: exclusion_def)
  from assms(1) have finalizing: "\<And>snapshot_id generation. write_task state = Write_finalizing snapshot_id generation \<Longrightarrow>
      generation \<le> safe_generation state
      \<and> cleanup state = None
      \<and> (\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id \<and> completed entry)"
    and deleting: "\<And>generation. write_task state = Write_deleting generation \<Longrightarrow>
      generation \<le> safe_generation state
      \<and> cleanup state = None
      \<and> executing_deletion (deletions state)"
    and cleanup_clause: "\<And>generation. cleanup state = Some generation \<Longrightarrow>
      generation = safe_generation state \<and> entries state = [] \<and> deletions state = []"
    by (auto simp: exclusion_def write_slot_exclusion_def cleanup_excludes_operations_def)
  from assms(2) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id source keys)
    then show ?thesis using finalizing deleting by (auto simp: write_slot_exclusion_def)
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    have entry_not_completed: "\<not> completed entry"
      using update_shard_snapshot_status init_not_completed by blast
    show ?thesis unfolding write_slot_exclusion_def
    proof (rule conjI)
      show "\<forall>finalizing_snapshot finalizing_generation.
          write_task state' = Write_finalizing finalizing_snapshot finalizing_generation \<longrightarrow>
          finalizing_generation \<le> safe_generation state'
          \<and> cleanup state' = None
          \<and> (\<exists>entry \<in> set (entries state'). snapshot entry = finalizing_snapshot \<and> completed entry)"
      proof (intro allI impI)
        fix finalizing_snapshot finalizing_generation
        assume slot: "write_task state' = Write_finalizing finalizing_snapshot finalizing_generation"
        with update_shard_snapshot_status have "write_task state = Write_finalizing finalizing_snapshot finalizing_generation"
          by simp
        from finalizing[OF this] obtain witness where witness: "witness \<in> set (entries state)"
          "snapshot witness = finalizing_snapshot" "completed witness" and rest:
          "finalizing_generation \<le> safe_generation state" "cleanup state = None" by blast
        from witness(1) update_shard_snapshot_status
        have
          "witness \<in> set before \<or> witness = entry \<or> witness \<in> set after" by auto
        with witness(3) entry_not_completed have
          "witness \<in> set (before @ hand_over_shard (index, shard) generation after)"
          using hand_over_keeps_completed[rule_format, of witness after "(index, shard)" generation] by auto
        then have "witness \<in> set (entries state')" using update_shard_snapshot_status by simp
        with witness rest update_shard_snapshot_status
        show
          "finalizing_generation \<le> safe_generation state'
           \<and> cleanup state' = None
           \<and> (\<exists>entry \<in> set (entries state'). snapshot entry = finalizing_snapshot \<and> completed entry)"
          by auto
      qed
    next
      show "\<forall>deleting_generation. write_task state' = Write_deleting deleting_generation \<longrightarrow>
          deleting_generation \<le> safe_generation state'
          \<and> cleanup state' = None
          \<and> executing_deletion (deletions state')"
      proof (intro allI impI)
        fix deleting_generation
        assume "write_task state' = Write_deleting deleting_generation"
        with update_shard_snapshot_status have "write_task state = Write_deleting deleting_generation" by simp
        from deleting[OF this] update_shard_snapshot_status
        show
          "deleting_generation \<le> safe_generation state'
           \<and> cleanup state' = None
           \<and> executing_deletion (deletions state')" by simp
      qed
    qed
    next
    case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
    have entry_not_completed: "\<not> completed entry"
      using update_shard_snapshot_failed init_not_completed by blast
    show ?thesis unfolding write_slot_exclusion_def
    proof (rule conjI)
      show "\<forall>finalizing_snapshot finalizing_generation.
          write_task state' = Write_finalizing finalizing_snapshot finalizing_generation \<longrightarrow>
          finalizing_generation \<le> safe_generation state'
          \<and> cleanup state' = None
          \<and> (\<exists>entry \<in> set (entries state'). snapshot entry = finalizing_snapshot \<and> completed entry)"
      proof (intro allI impI)
        fix finalizing_snapshot finalizing_generation
        assume slot: "write_task state' = Write_finalizing finalizing_snapshot finalizing_generation"
        with update_shard_snapshot_failed have "write_task state = Write_finalizing finalizing_snapshot finalizing_generation"
          by simp
        from finalizing[OF this] obtain witness where witness: "witness \<in> set (entries state)"
          "snapshot witness = finalizing_snapshot" "completed witness" and rest:
          "finalizing_generation \<le> safe_generation state" "cleanup state = None" by blast
        from witness(1) update_shard_snapshot_failed
        have
          "witness \<in> set before \<or> witness = entry \<or> witness \<in> set after" by auto
        with witness(3) entry_not_completed have
          "witness \<in> set (before @ hand_over_shard (index, shard) previous after)"
          using hand_over_keeps_completed[rule_format, of witness after "(index, shard)" previous] by auto
        then have "witness \<in> set (entries state')" using update_shard_snapshot_failed by simp
        with witness rest update_shard_snapshot_failed
        show
          "finalizing_generation \<le> safe_generation state'
           \<and> cleanup state' = None
           \<and> (\<exists>entry \<in> set (entries state'). snapshot entry = finalizing_snapshot \<and> completed entry)"
          by auto
      qed
    next
      show "\<forall>deleting_generation. write_task state' = Write_deleting deleting_generation \<longrightarrow>
          deleting_generation \<le> safe_generation state'
          \<and> cleanup state' = None
          \<and> executing_deletion (deletions state')"
      proof (intro allI impI)
        fix deleting_generation
        assume "write_task state' = Write_deleting deleting_generation"
        with update_shard_snapshot_failed have "write_task state = Write_deleting deleting_generation" by simp
        from deleting[OF this] update_shard_snapshot_failed
        show
          "deleting_generation \<le> safe_generation state'
           \<and> cleanup state' = None
           \<and> executing_deletion (deletions state')" by simp
      qed
    qed
  next
    case (mark_shard_missing before entry after index shard)
    have entry_not_completed: "\<not> completed entry"
      using mark_shard_missing completed_not_queued by blast
    show ?thesis unfolding write_slot_exclusion_def
    proof (rule conjI)
      show "\<forall>finalizing_snapshot finalizing_generation.
          write_task state' = Write_finalizing finalizing_snapshot finalizing_generation \<longrightarrow>
          finalizing_generation \<le> safe_generation state'
          \<and> cleanup state' = None
          \<and> (\<exists>entry \<in> set (entries state'). snapshot entry = finalizing_snapshot \<and> completed entry)"
      proof (intro allI impI)
        fix finalizing_snapshot finalizing_generation
        assume slot: "write_task state' = Write_finalizing finalizing_snapshot finalizing_generation"
        with mark_shard_missing have "write_task state = Write_finalizing finalizing_snapshot finalizing_generation"
          by simp
        from finalizing[OF this] obtain witness where witness: "witness \<in> set (entries state)"
          "snapshot witness = finalizing_snapshot" "completed witness" and rest:
          "finalizing_generation \<le> safe_generation state" "cleanup state = None" by blast
        from witness(1) mark_shard_missing
        have "witness \<in> set before \<or> witness = entry \<or> witness \<in> set after" by auto
        with witness(3) entry_not_completed have "witness \<in> set (before @ after)" by auto
        then have "witness \<in> set (entries state')" using mark_shard_missing by auto
        with witness rest mark_shard_missing
        show
          "finalizing_generation \<le> safe_generation state'
           \<and> cleanup state' = None
           \<and> (\<exists>entry \<in> set (entries state'). snapshot entry = finalizing_snapshot \<and> completed entry)"
          by auto
      qed
    next
      show "\<forall>deleting_generation. write_task state' = Write_deleting deleting_generation \<longrightarrow>
          deleting_generation \<le> safe_generation state'
          \<and> cleanup state' = None
          \<and> executing_deletion (deletions state')"
      proof (intro allI impI)
        fix deleting_generation
        assume "write_task state' = Write_deleting deleting_generation"
        with mark_shard_missing have "write_task state = Write_deleting deleting_generation" by simp
        from deleting[OF this] mark_shard_missing
        show
          "deleting_generation \<le> safe_generation state'
           \<and> cleanup state' = None
           \<and> executing_deletion (deletions state')" by simp
      qed
    qed
    next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    show ?thesis
      by (rule write_slot_exclusion_abort[OF write_slot]) (use delete_snapshots_add_to_waiting in \<open>auto simp: executing_deletion_def\<close>)
  next
    case (delete_snapshots_new_entry targets)
    show ?thesis
      by (rule write_slot_exclusion_abort[OF write_slot]) (use delete_snapshots_new_entry in \<open>auto simp: executing_deletion_def\<close>)
  next
    case (delete_snapshots_aborted_only targets)
    show ?thesis
      by (rule write_slot_exclusion_abort[OF write_slot])(use delete_snapshots_aborted_only in \<open>auto\<close>)
  next
    case (delete_snapshots_covered targets)
    then show ?thesis using assms(1) by (simp add: exclusion_def)
  next
    case (begin_delete_snapshots deletion)
    from begin_delete_snapshots have "deletions state \<noteq> []" by auto
    with cleanup_none_if_deletions[OF assms(1)] have "cleanup state = None" by simp
    with begin_delete_snapshots show ?thesis
      by (auto simp: write_slot_exclusion_def executing_deletion_def)
  next
    case (begin_finalize_snapshot before entry after)
    from begin_finalize_snapshot have "entries state \<noteq> []" by auto
    with cleanup_none_if_entries[OF assms(1)] have "cleanup state = None" by simp
    with begin_finalize_snapshot show ?thesis
      by (auto simp: write_slot_exclusion_def)
  next
    case end_repository_data_write_task
    then show ?thesis by (simp add: write_slot_exclusion_def)
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    then show ?thesis by (simp add: write_slot_exclusion_def finalize_snapshot_state_def Let_def)
    next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    then show ?thesis by (simp add: write_slot_exclusion_def finalize_snapshot_state_def Let_def)
  next
    case (publish_delete_snapshots generation new_shard_generations)
    from publish_delete_snapshots have "deletions state \<noteq> []" by (auto simp: executing_deletion_def)
    with cleanup_none_if_deletions[OF assms(1)] have "cleanup state = None" by simp
    with publish_delete_snapshots show ?thesis
      by (simp add: write_slot_exclusion_def publish_delete_state_def Let_def executing_rebase_deletions)
  next
    case (finish_delete_snapshots generation before deletion after)
    then show ?thesis by (simp add: write_slot_exclusion_def finish_delete_state_def Let_def)
    next
    case (finish_delete_failed expected before deletion after)
    then show ?thesis by (simp add: write_slot_exclusion_def fail_delete_state_def Let_def)
  next
    case (resolve_safe_generation generation)
    show ?thesis unfolding write_slot_exclusion_def
    proof (rule conjI)
      show "\<forall>finalizing_snapshot finalizing_generation.
          write_task state' = Write_finalizing finalizing_snapshot finalizing_generation \<longrightarrow>
          finalizing_generation \<le> safe_generation state'
          \<and> cleanup state' = None
          \<and> (\<exists>entry \<in> set (entries state'). snapshot entry = finalizing_snapshot \<and> completed entry)"
      proof (intro allI impI)
        fix finalizing_snapshot finalizing_generation
        assume "write_task state' = Write_finalizing finalizing_snapshot finalizing_generation"
        with resolve_safe_generation have slot: "write_task state = Write_finalizing finalizing_snapshot finalizing_generation"
          by simp
        from finalizing[OF slot] obtain entry where
          entry: "entry \<in> set (entries state)" "snapshot entry = finalizing_snapshot" "completed entry" by blast
        from rebase_entries_member[OF entry(1), of "safe_generation state" generation] obtain rebased where
          rebased: "rebased \<in> set (rebase_entries (safe_generation state) generation (entries state))"
          "snapshot rebased = snapshot entry" "shards rebased = shards entry" by blast
        from entry(3) rebased(3) have complete: "completed rebased" by (simp add: completed_def)
        from finalizing[OF slot] resolve_safe_generation
        have bounds: "finalizing_generation \<le> safe_generation state'" "cleanup state' = None" by simp_all
        from rebased resolve_safe_generation entry(2)
        have kept: "rebased \<in> set (entries state')" "snapshot rebased = finalizing_snapshot" by simp_all
        show "finalizing_generation \<le> safe_generation state'
              \<and> cleanup state' = None
              \<and> (\<exists>entry \<in> set (entries state'). snapshot entry = finalizing_snapshot
                                                \<and> completed entry)"
        proof (intro conjI)
          show "finalizing_generation \<le> safe_generation state'" by (rule bounds(1))
          show "cleanup state' = None" by (rule bounds(2))
          show "\<exists>entry \<in> set (entries state'). snapshot entry = finalizing_snapshot
                                               \<and> completed entry"
            by (rule bexI[of _ rebased]; simp add: kept complete)
        qed
      qed
    next
      show "\<forall>deleting_generation. write_task state' = Write_deleting deleting_generation \<longrightarrow>
          deleting_generation \<le> safe_generation state'
          \<and> cleanup state' = None
          \<and> executing_deletion (deletions state')"
      proof (intro allI impI)
        fix deleting_generation
        assume "write_task state' = Write_deleting deleting_generation"
        with resolve_safe_generation have slot: "write_task state = Write_deleting deleting_generation" by simp
        with deleting[OF slot] resolve_safe_generation
        show "deleting_generation \<le> safe_generation state'
              \<and> cleanup state' = None
              \<and> executing_deletion (deletions state')"
          by (simp add: executing_rebase_deletions_same)
      qed
    qed
  next
    case start_repository_cleanup
    then have "entries state = []" "deletions state = []" by simp_all
    with finalizing deleting show ?thesis
      using start_repository_cleanup by (auto simp: write_slot_exclusion_def executing_deletion_def)
  next
    case (finish_repository_cleanup generation expected)
    with finalizing deleting show ?thesis by (auto simp: write_slot_exclusion_def)
  next
    case (start_restore snapshot_id)
    then show ?thesis using finalizing deleting by (auto simp: write_slot_exclusion_def)
  next
    case (finish_restore snapshot_id)
    then show ?thesis using finalizing deleting by (auto simp: write_slot_exclusion_def)
  qed
qed

lemma operations_expect_safe_generation_preserved:
  assumes "exclusion state" and "sip_step state event state'"
  shows "operations_expect_safe_generation state'"
proof -
  from assms(1) have entries_ok: "\<And>entry. entry \<in> set (entries state) \<Longrightarrow> repository_state_id entry = safe_generation state"
    and deletions_ok: "\<And>deletion. deletion \<in> set (deletions state) \<Longrightarrow>
      deletion_repository_state_id deletion = safe_generation state"
    and cleanup_clause: "\<And>generation. cleanup state = Some generation \<Longrightarrow> entries state = []
                                                                        \<and> deletions state = []"
    by (auto simp: exclusion_def operations_expect_safe_generation_def cleanup_excludes_operations_def)
  from assms(2) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id source keys)
    then show ?thesis using entries_ok deletions_ok by (auto simp: operations_expect_safe_generation_def)
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    show ?thesis unfolding operations_expect_safe_generation_def
    proof (intro conjI ballI)
      fix updated assume "updated \<in> set (entries state')"
      with update_shard_snapshot_status have "updated \<in> set before
                                              \<or> updated = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_success generation)\<rparr>
                                              \<or> updated \<in> set (hand_over_shard
                                                                   (index, shard)
                                                                   generation
                                                                   after)" by auto
      then show "repository_state_id updated = safe_generation state'"
      proof (elim disjE)
        assume "updated \<in> set before"
        with update_shard_snapshot_status entries_ok
        show ?thesis by auto
      next
        assume "updated = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_success generation)\<rparr>"
        with update_shard_snapshot_status entries_ok
        show ?thesis by auto
      next
        assume "updated \<in> set (hand_over_shard (index, shard) generation after)"
        with hand_over_shard_ids obtain original where "original \<in> set after"
          "repository_state_id updated = repository_state_id original" by blast
        with update_shard_snapshot_status entries_ok
        show ?thesis by auto
      qed
    next
      fix deletion assume "deletion \<in> set (deletions state')"
      with update_shard_snapshot_status deletions_ok
      show "deletion_repository_state_id deletion = safe_generation state'"
        by simp
    qed
    next
    case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
    show ?thesis unfolding operations_expect_safe_generation_def
    proof (intro conjI ballI)
      fix updated assume "updated \<in> set (entries state')"
      with update_shard_snapshot_failed have "updated \<in> set before
                                              \<or> updated = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>
                                              \<or> updated \<in> set (hand_over_shard
                                                                   (index, shard)
                                                                   previous
                                                                   after)" by auto
      then show "repository_state_id updated = safe_generation state'"
      proof (elim disjE)
        assume "updated \<in> set before"
        with update_shard_snapshot_failed entries_ok
        show ?thesis by auto
      next
        assume "updated = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>"
        with update_shard_snapshot_failed entries_ok
        show ?thesis by auto
      next
        assume "updated \<in> set (hand_over_shard (index, shard) previous after)"
        with hand_over_shard_ids obtain original where "original \<in> set after"
          "repository_state_id updated = repository_state_id original" by blast
        with update_shard_snapshot_failed entries_ok
        show ?thesis by auto
      qed
    next
      fix deletion assume "deletion \<in> set (deletions state')"
      with update_shard_snapshot_failed deletions_ok
      show "deletion_repository_state_id deletion = safe_generation state'"
        by simp
    qed
  next
    case (mark_shard_missing before entry after index shard)
    show ?thesis unfolding operations_expect_safe_generation_def
      using mark_shard_missing entries_ok deletions_ok by auto
    next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    then show ?thesis using entries_ok deletions_ok
      by (auto simp: operations_expect_safe_generation_def dest: abort_entries_member)
  next
    case (delete_snapshots_new_entry targets)
    then show ?thesis using entries_ok deletions_ok
      by (auto simp: operations_expect_safe_generation_def dest: abort_entries_member)
  next
    case (delete_snapshots_aborted_only targets)
    then show ?thesis using entries_ok deletions_ok
      by (auto simp: operations_expect_safe_generation_def dest: abort_entries_member)
  next
    case (delete_snapshots_covered targets)
    then show ?thesis using assms(1) by (simp add: exclusion_def)
  next
    case (begin_delete_snapshots deletion)
    then show ?thesis using entries_ok deletions_ok by (auto simp: operations_expect_safe_generation_def)
  next
    case (begin_finalize_snapshot before entry after)
    then show ?thesis using entries_ok deletions_ok by (auto simp: operations_expect_safe_generation_def)
  next
    case end_repository_data_write_task
    then show ?thesis using entries_ok deletions_ok by (auto simp: operations_expect_safe_generation_def)
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    let ?remaining = "map (rewrite_generations entry) before @ after"
    have remaining_ok: "\<And>remaining. remaining \<in> set ?remaining \<Longrightarrow> repository_state_id remaining = safe_generation state"
      using finalize_snapshot_done entries_ok by (auto simp: rewrite_generations_def)
    show ?thesis unfolding operations_expect_safe_generation_def
    proof (intro conjI ballI)
      fix updated assume "updated \<in> set (entries state')"
      with finalize_snapshot_done have "updated \<in> set (rebase_entries (safe_generation state) generation ?remaining)"
        by (simp add: finalize_snapshot_state_def Let_def)
      with rebase_entries_ids obtain original where "original \<in> set ?remaining"
        "repository_state_id original = safe_generation state \<longrightarrow> repository_state_id updated = generation"
        by blast
      with remaining_ok finalize_snapshot_done show "repository_state_id updated = safe_generation state'"
        by (auto simp: finalize_snapshot_state_def Let_def)
    next
      fix deletion assume "deletion \<in> set (deletions state')"
      with finalize_snapshot_done have "deletion \<in> set (rebase_deletions
                                                            (safe_generation state)
                                                            generation
                                                            (start_ready_deletions ?remaining (deletions state)))"
        by (simp add: finalize_snapshot_state_def Let_def)
      from rebase_ready_deletions_origin[OF this] obtain original where
        "original \<in> set (deletions state)"
        "deletion_repository_state_id original = safe_generation state \<longrightarrow>
          deletion_repository_state_id deletion = generation"
        "deletion_repository_state_id original \<noteq> safe_generation state \<longrightarrow>
          deletion_repository_state_id deletion = deletion_repository_state_id original" by blast
      with deletions_ok show "deletion_repository_state_id deletion = safe_generation state'"
        using finalize_snapshot_done by (auto simp: finalize_snapshot_state_def Let_def)
    qed
    next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    let ?remaining = "map (rewrite_generations entry) before @ after"
    have remaining_ok: "\<And>remaining. remaining \<in> set ?remaining \<Longrightarrow> repository_state_id remaining = safe_generation state"
      using finalize_snapshot_failed entries_ok by (auto simp: rewrite_generations_def)
    show ?thesis unfolding operations_expect_safe_generation_def
    proof (intro conjI ballI)
      fix updated assume "updated \<in> set (entries state')"
      with finalize_snapshot_failed have "updated \<in> set (rebase_entries (safe_generation state) (safe_generation state) ?remaining)"
        by (simp add: finalize_snapshot_state_def Let_def)
      with rebase_entries_ids obtain original where "original \<in> set ?remaining"
        "repository_state_id original = safe_generation state \<longrightarrow> repository_state_id updated = (safe_generation state)"
        by blast
      with remaining_ok finalize_snapshot_failed show "repository_state_id updated = safe_generation state'"
        by (auto simp: finalize_snapshot_state_def Let_def)
    next
      fix deletion assume "deletion \<in> set (deletions state')"
      with finalize_snapshot_failed have "deletion \<in> set (rebase_deletions
                                                              (safe_generation state)
                                                              (safe_generation state)
                                                              (start_ready_deletions ?remaining (deletions state)))"
        by (simp add: finalize_snapshot_state_def Let_def)
      from rebase_ready_deletions_origin[OF this] obtain original where
        "original \<in> set (deletions state)"
        "deletion_repository_state_id original = safe_generation state \<longrightarrow>
          deletion_repository_state_id deletion = (safe_generation state)"
        "deletion_repository_state_id original \<noteq> safe_generation state \<longrightarrow>
          deletion_repository_state_id deletion = deletion_repository_state_id original" by blast
      with deletions_ok show "deletion_repository_state_id deletion = safe_generation state'"
        using finalize_snapshot_failed by (auto simp: finalize_snapshot_state_def Let_def)
    qed
  next
    case (publish_delete_snapshots generation new_shard_generations)
    show ?thesis unfolding operations_expect_safe_generation_def
    proof (intro conjI ballI)
      fix updated assume "updated \<in> set (entries state')"
      with publish_delete_snapshots have "updated \<in> set (rebase_entries
                                                             (safe_generation state)
                                                             generation
                                                             (entries state))"
        by (simp add: publish_delete_state_def Let_def)
      with rebase_entries_ids obtain original where original: "original \<in> set (entries state)"
        "repository_state_id original = safe_generation state \<longrightarrow> repository_state_id updated = generation"
        "repository_state_id original \<noteq> safe_generation state \<longrightarrow> repository_state_id updated = repository_state_id original"
        by blast
      with entries_ok publish_delete_snapshots
      show "repository_state_id updated = safe_generation state'"
        by (auto simp: publish_delete_state_def Let_def)
    next
      fix updated assume "updated \<in> set (deletions state')"
      with publish_delete_snapshots have "updated \<in> set (rebase_deletions
                                                             (safe_generation state)
                                                             generation
                                                             (deletions state))"
        by (simp add: publish_delete_state_def Let_def)
      with rebase_deletions_fields obtain original where original: "original \<in> set (deletions state)"
        "deletion_repository_state_id original = safe_generation state \<longrightarrow> deletion_repository_state_id updated = generation"
        "deletion_repository_state_id original \<noteq> safe_generation state \<longrightarrow>
          deletion_repository_state_id updated = deletion_repository_state_id original" by metis
      with deletions_ok publish_delete_snapshots
      show "deletion_repository_state_id updated = safe_generation state'"
        by (auto simp: publish_delete_state_def Let_def)
    qed
  next
    case (finish_delete_snapshots generation before deletion after)
    let ?started = "start_queued_shards
                        (inflight_generation (repository_shard_generations state) (entries state))
                        {}
                        (entries state)"
    let ?remaining = "deletions_without_snapshots (deletion_snapshots deletion) (before @ after)"
    show ?thesis unfolding operations_expect_safe_generation_def
    proof (intro conjI ballI)
      fix updated assume "updated \<in> set (entries state')"
      with finish_delete_snapshots have started: "updated \<in> set ?started"
        by (simp add: finish_delete_state_def Let_def)
      from start_queued_shards_ids[rule_format, OF started]
      obtain original where "original \<in> set (entries state)"
        "repository_state_id updated = repository_state_id original" by blast
      with entries_ok finish_delete_snapshots
      show "repository_state_id updated = safe_generation state'"
        by (auto simp: finish_delete_state_def Let_def)
    next
      fix updated assume "updated \<in> set (deletions state')"
      with finish_delete_snapshots have "updated \<in> set (start_ready_deletions ?started ?remaining)"
        by (simp add: finish_delete_state_def Let_def)
      from start_ready_deletions_snapshots[rule_format, OF this]
      obtain remaining where remaining: "remaining \<in> set ?remaining"
        "deletion_repository_state_id updated = deletion_repository_state_id remaining" by blast
      from deletions_without_snapshots_fields remaining(1)
      obtain original where original: "original \<in> set (before @ after)"
        "deletion_repository_state_id remaining = deletion_repository_state_id original" by blast
      from original(1) finish_delete_snapshots have "original \<in> set (deletions state)" by auto
      with deletions_ok remaining(2) original(2) finish_delete_snapshots
      show "deletion_repository_state_id updated = safe_generation state'"
        by (auto simp: finish_delete_state_def Let_def)
    qed
    next
    case (finish_delete_failed expected before deletion after)
    let ?started = "start_queued_shards
                        (inflight_generation (repository_shard_generations state) (entries state))
                        {}
                        (entries state)"
    let ?remaining = "(before @ after)"
    show ?thesis unfolding operations_expect_safe_generation_def
    proof (intro conjI ballI)
      fix updated assume "updated \<in> set (entries state')"
      with finish_delete_failed have started: "updated \<in> set ?started"
        by (simp add: fail_delete_state_def Let_def)
      from start_queued_shards_ids[rule_format, OF started]
      obtain original where "original \<in> set (entries state)"
        "repository_state_id updated = repository_state_id original" by blast
      with entries_ok finish_delete_failed
      show "repository_state_id updated = safe_generation state'"
        by (auto simp: fail_delete_state_def Let_def)
    next
      fix updated assume "updated \<in> set (deletions state')"
      with finish_delete_failed have "updated \<in> set (start_ready_deletions ?started ?remaining)"
        by (simp add: fail_delete_state_def Let_def)
      from start_ready_deletions_snapshots[rule_format, OF this]
      obtain remaining where remaining: "remaining \<in> set ?remaining"
        "deletion_repository_state_id updated = deletion_repository_state_id remaining" by blast
      from deletions_without_snapshots_fields remaining(1)
      obtain original where original: "original \<in> set (before @ after)"
        "deletion_repository_state_id remaining = deletion_repository_state_id original" by blast
      from original(1) finish_delete_failed have "original \<in> set (deletions state)" by auto
      with deletions_ok remaining(2) original(2) finish_delete_failed
      show "deletion_repository_state_id updated = safe_generation state'"
        by (auto simp: fail_delete_state_def Let_def)
    qed
  next
    case (resolve_safe_generation generation)
    show ?thesis unfolding operations_expect_safe_generation_def
    proof (intro conjI ballI)
      fix updated assume "updated \<in> set (entries state')"
      with resolve_safe_generation have "updated \<in> set (rebase_entries
                                                            (safe_generation state)
                                                            generation
                                                            (entries state))"
        by simp
      from rebase_entries_ids[rule_format, OF this]
      obtain original where
        "original \<in> set (entries state)"
        "repository_state_id original = safe_generation state \<longrightarrow> repository_state_id updated = generation" by blast
      with entries_ok resolve_safe_generation show "repository_state_id updated = safe_generation state'" by auto
    next
      fix updated assume "updated \<in> set (deletions state')"
      with resolve_safe_generation have "updated \<in> set (rebase_deletions
                                                            (safe_generation state)
                                                            generation
                                                            (deletions state))"
        by simp
      from rebase_deletions_fields[rule_format, OF this]
      obtain original where
        "original \<in> set (deletions state)"
        "deletion_repository_state_id original = safe_generation state
         \<longrightarrow> deletion_repository_state_id updated = generation" by blast
      with deletions_ok resolve_safe_generation show "deletion_repository_state_id updated = safe_generation state'" by auto
    qed
  next
    case start_repository_cleanup
    then show ?thesis using entries_ok deletions_ok by (auto simp: operations_expect_safe_generation_def)
  next
    case (finish_repository_cleanup generation expected)
    with cleanup_clause have "entries state = []" "deletions state = []" by auto
    with finish_repository_cleanup show ?thesis by (simp add: operations_expect_safe_generation_def)
  next
    case (start_restore snapshot_id)
    then show ?thesis using entries_ok deletions_ok by (auto simp: operations_expect_safe_generation_def)
  next
    case (finish_restore snapshot_id)
    then show ?thesis using entries_ok deletions_ok by (auto simp: operations_expect_safe_generation_def)
  qed
qed

lemma cleanup_excludes_operations_preserved:
  assumes "exclusion state" and "sip_step state event state'"
  shows "cleanup_excludes_operations state'"
proof -
  from assms(1) have cleanup_clause: "\<And>generation. cleanup state = Some generation \<Longrightarrow>
      generation = safe_generation state \<and> entries state = [] \<and> deletions state = []"
    by (auto simp: exclusion_def cleanup_excludes_operations_def)
  have none_if_entry: "\<And>entry before after. entries state = before @ entry # after \<Longrightarrow> cleanup state = None"
    using cleanup_clause by (metis Nil_is_append_conv list.distinct(1) not_None_eq)
  have none_if_deletion: "\<And>deletion before after. deletions state = before @ deletion # after \<Longrightarrow> cleanup state = None"
    using cleanup_clause by (metis Nil_is_append_conv list.distinct(1) not_None_eq)
  from assms(2) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id source keys)
    then show ?thesis by (simp add: cleanup_excludes_operations_def)
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    with none_if_entry show ?thesis by (simp add: cleanup_excludes_operations_def)
    next
    case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
    with none_if_entry show ?thesis by (simp add: cleanup_excludes_operations_def)
  next
    case (mark_shard_missing before entry after index shard)
    with none_if_entry show ?thesis by (simp add: cleanup_excludes_operations_def)
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    then show ?thesis by (simp add: cleanup_excludes_operations_def delete_request_allowed_def)
  next
    case (delete_snapshots_new_entry targets)
    then show ?thesis by (simp add: cleanup_excludes_operations_def delete_request_allowed_def)
  next
    case (delete_snapshots_aborted_only targets)
    then show ?thesis by (simp add: cleanup_excludes_operations_def delete_request_allowed_def)
  next
    case (delete_snapshots_covered targets)
    then show ?thesis using assms(1) by (simp add: exclusion_def)
  next
    case (begin_delete_snapshots deletion)
    from begin_delete_snapshots have "deletions state \<noteq> []" by auto
    with cleanup_none_if_deletions[OF assms(1)] begin_delete_snapshots
    show ?thesis
      by (simp add: cleanup_excludes_operations_def)
  next
    case (begin_finalize_snapshot before entry after)
    from begin_finalize_snapshot have "entries state \<noteq> []" by auto
    with cleanup_none_if_entries[OF assms(1)] begin_finalize_snapshot
    show ?thesis
      by (simp add: cleanup_excludes_operations_def)
  next
    case end_repository_data_write_task
    then show ?thesis using cleanup_clause by (auto simp: cleanup_excludes_operations_def)
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    with none_if_entry show ?thesis by (simp add: cleanup_excludes_operations_def finalize_snapshot_state_def Let_def)
    next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    with none_if_entry show ?thesis by (simp add: cleanup_excludes_operations_def finalize_snapshot_state_def Let_def)
  next
    case (publish_delete_snapshots generation new_shard_generations)
    then obtain deletion where "deletion \<in> set (deletions state)" by (auto simp: executing_deletion_def)
    then obtain before after where "deletions state = before @ deletion # after" by (metis split_list)
    from none_if_deletion[OF this] publish_delete_snapshots
    show ?thesis
      by (simp add: cleanup_excludes_operations_def publish_delete_state_def Let_def)
  next
    case (finish_delete_snapshots generation before deletion after)
    with none_if_deletion show ?thesis by (simp add: cleanup_excludes_operations_def finish_delete_state_def Let_def)
    next
    case (finish_delete_failed expected before deletion after)
    with none_if_deletion show ?thesis by (simp add: cleanup_excludes_operations_def fail_delete_state_def Let_def)
  next
    case (resolve_safe_generation generation)
    from resolve_safe_generation assms(1) have "cleanup state = None"
      by (auto simp: exclusion_def write_slot_exclusion_def)
    with resolve_safe_generation show ?thesis by (simp add: cleanup_excludes_operations_def)
  next
    case start_repository_cleanup
    then show ?thesis by (simp add: cleanup_excludes_operations_def)
  next
    case (finish_repository_cleanup generation expected)
    then show ?thesis by (simp add: cleanup_excludes_operations_def)
  next
    case (start_restore snapshot_id)
    then show ?thesis using cleanup_clause by (auto simp: cleanup_excludes_operations_def)
  next
    case (finish_restore snapshot_id)
    then show ?thesis using cleanup_clause by (auto simp: cleanup_excludes_operations_def)
  qed
qed

lemma restores_not_deleted_preserved:
  assumes "exclusion state" and "sip_step state event state'"
  shows "restores_not_deleted state'"
proof -
  from assms(1) have not_deleted: "\<And>snapshot_id deletion. snapshot_id \<in> set (restores state) \<Longrightarrow>
      deletion \<in> set (deletions state) \<Longrightarrow> snapshot_id \<notin> deletion_snapshots deletion"
    by (auto simp: exclusion_def restores_not_deleted_def)
  from assms(2) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id source keys)
    then show ?thesis using not_deleted by (auto simp: restores_not_deleted_def)
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    then show ?thesis using not_deleted by (auto simp: restores_not_deleted_def)
    next
    case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
    then show ?thesis using not_deleted by (auto simp: restores_not_deleted_def)
  next
    case (mark_shard_missing before entry after index shard)
    then show ?thesis using not_deleted by (auto simp: restores_not_deleted_def)
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    show ?thesis unfolding restores_not_deleted_def
    proof (intro ballI)
      fix restored updated
      assume restored: "restored \<in> set (restores state')" and updated: "updated \<in> set (deletions state')"
      from restored delete_snapshots_add_to_waiting
      have in_restores: "restored \<in> set (restores state)" by simp
      from delete_snapshots_add_to_waiting have not_target: "restored \<notin> targets"
        using in_restores by (auto simp: delete_request_allowed_def)
      from updated delete_snapshots_add_to_waiting
      have
        "updated \<in> set before
         \<or> updated \<in> set after
         \<or> updated = deletion\<lparr>deletion_snapshots := deletion_snapshots deletion \<union> cleanup_targets targets (entries state)\<rparr>" by auto
      then show "restored \<notin> deletion_snapshots updated"
      proof (elim disjE)
        assume "updated \<in> set before"
        with delete_snapshots_add_to_waiting not_deleted[OF in_restores]
        show ?thesis by auto
      next
        assume "updated \<in> set after"
        with delete_snapshots_add_to_waiting not_deleted[OF in_restores]
        show ?thesis by auto
      next
        assume "updated = deletion\<lparr>deletion_snapshots := deletion_snapshots deletion \<union> cleanup_targets targets (entries state)\<rparr>"
        with delete_snapshots_add_to_waiting not_deleted[OF in_restores] not_target
        show ?thesis by (auto simp: cleanup_targets_def)
      qed
    qed
  next
    case (delete_snapshots_aborted_only targets)
    then show ?thesis using not_deleted by (auto simp: restores_not_deleted_def)
  next
    case (delete_snapshots_new_entry targets)
    then show ?thesis using not_deleted
      by (auto simp: restores_not_deleted_def delete_request_allowed_def cleanup_targets_def)
  next
    case (delete_snapshots_covered targets)
    then show ?thesis using assms(1) by (simp add: exclusion_def)
  next
    case (begin_delete_snapshots deletion)
    then show ?thesis using not_deleted by (auto simp: restores_not_deleted_def)
  next
    case (begin_finalize_snapshot before entry after)
    then show ?thesis using not_deleted by (auto simp: restores_not_deleted_def)
  next
    case end_repository_data_write_task
    then show ?thesis using not_deleted by (auto simp: restores_not_deleted_def)
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    let ?remaining = "map (rewrite_generations entry) before @ after"
    show ?thesis unfolding restores_not_deleted_def
    proof (intro ballI)
      fix restored updated
      assume "restored \<in> set (restores state')" and "updated \<in> set (deletions state')"
      with finalize_snapshot_done have restored: "restored \<in> set (restores state)"
        and updated: "updated \<in> set (rebase_deletions
                                         (safe_generation state)
                                         generation
                                         (start_ready_deletions ?remaining (deletions state)))"
        by (simp_all add: finalize_snapshot_state_def Let_def)
      from rebase_ready_deletions_origin[OF updated]
      obtain original where
        "original \<in> set (deletions state)" "deletion_snapshots updated = deletion_snapshots original" by blast
      with not_deleted[OF restored] show "restored \<notin> deletion_snapshots updated" by simp
    qed
    next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    let ?remaining = "map (rewrite_generations entry) before @ after"
    show ?thesis unfolding restores_not_deleted_def
    proof (intro ballI)
      fix restored updated
      assume "restored \<in> set (restores state')" and "updated \<in> set (deletions state')"
      with finalize_snapshot_failed have restored: "restored \<in> set (restores state)"
        and updated: "updated \<in> set (rebase_deletions
                                         (safe_generation state)
                                         (safe_generation state)
                                         (start_ready_deletions ?remaining (deletions state)))"
        by (simp_all add: finalize_snapshot_state_def Let_def)
      from rebase_ready_deletions_origin[OF updated]
      obtain original where
        "original \<in> set (deletions state)" "deletion_snapshots updated = deletion_snapshots original" by blast
      with not_deleted[OF restored] show "restored \<notin> deletion_snapshots updated" by simp
    qed
  next
    case (publish_delete_snapshots generation new_shard_generations)
    show ?thesis unfolding restores_not_deleted_def
    proof (intro ballI)
      fix restored updated
      assume "restored \<in> set (restores state')" and "updated \<in> set (deletions state')"
      with publish_delete_snapshots have restored: "restored \<in> set (restores state)"
        and updated: "updated \<in> set (rebase_deletions
                                         (safe_generation state)
                                         generation
                                         (deletions state))"
        by (simp_all add: publish_delete_state_def Let_def)
      from rebase_deletions_fields[rule_format, OF updated]
      obtain original where
        "original \<in> set (deletions state)" "deletion_snapshots updated = deletion_snapshots original" by metis
      with not_deleted[OF restored] show "restored \<notin> deletion_snapshots updated" by simp
    qed
  next
    case (finish_delete_snapshots generation before deletion after)
    let ?started = "start_queued_shards
                        (inflight_generation (repository_shard_generations state) (entries state))
                        {}
                        (entries state)"
    let ?remaining = "deletions_without_snapshots (deletion_snapshots deletion) (before @ after)"
    show ?thesis unfolding restores_not_deleted_def
    proof (intro ballI)
      fix restored updated
      assume "restored \<in> set (restores state')" and "updated \<in> set (deletions state')"
      with finish_delete_snapshots have restored: "restored \<in> set (restores state)"
        and updated: "updated \<in> set (start_ready_deletions ?started ?remaining)"
        by (simp_all add: finish_delete_state_def Let_def)
      from start_ready_deletions_snapshots[rule_format, OF updated]
      obtain remaining where remaining:
        "remaining \<in> set ?remaining" "deletion_snapshots updated = deletion_snapshots remaining" by blast
      from deletions_without_snapshots_fields remaining(1)
      obtain original where original:
        "original \<in> set (before @ after)" "deletion_snapshots remaining \<subseteq> deletion_snapshots original" by blast
      from original(1) finish_delete_snapshots have "original \<in> set (deletions state)" by auto
      with not_deleted[OF restored] remaining(2) original(2)
      show "restored \<notin> deletion_snapshots updated"
        by auto
    qed
    next
    case (finish_delete_failed expected before deletion after)
    let ?started = "start_queued_shards
                        (inflight_generation (repository_shard_generations state) (entries state))
                        {}
                        (entries state)"
    let ?remaining = "(before @ after)"
    show ?thesis unfolding restores_not_deleted_def
    proof (intro ballI)
      fix restored updated
      assume "restored \<in> set (restores state')" and "updated \<in> set (deletions state')"
      with finish_delete_failed have restored: "restored \<in> set (restores state)"
        and updated: "updated \<in> set (start_ready_deletions ?started ?remaining)"
        by (simp_all add: fail_delete_state_def Let_def)
      from start_ready_deletions_snapshots[rule_format, OF updated]
      obtain remaining where remaining:
        "remaining \<in> set ?remaining" "deletion_snapshots updated = deletion_snapshots remaining" by blast
      from deletions_without_snapshots_fields remaining(1)
      obtain original where original:
        "original \<in> set (before @ after)" "deletion_snapshots remaining \<subseteq> deletion_snapshots original" by blast
      from original(1) finish_delete_failed have "original \<in> set (deletions state)" by auto
      with not_deleted[OF restored] remaining(2) original(2)
      show "restored \<notin> deletion_snapshots updated"
        by auto
    qed
  next
    case (resolve_safe_generation generation)
    show ?thesis unfolding restores_not_deleted_def
    proof (intro ballI)
      fix restored updated
      assume "restored \<in> set (restores state')" and "updated \<in> set (deletions state')"
      with resolve_safe_generation have restored: "restored \<in> set (restores state)"
        and updated: "updated \<in> set (rebase_deletions
                                         (safe_generation state)
                                         generation
                                         (deletions state))"
        by simp_all
      from rebase_deletions_fields[rule_format, OF updated]
      obtain original where
        "original \<in> set (deletions state)" "deletion_snapshots updated = deletion_snapshots original" by metis
      with not_deleted[OF restored] show "restored \<notin> deletion_snapshots updated" by simp
    qed
  next
    case start_repository_cleanup
    then show ?thesis using not_deleted by (auto simp: restores_not_deleted_def)
  next
    case (finish_repository_cleanup generation expected)
    then show ?thesis using not_deleted by (auto simp: restores_not_deleted_def)
  next
    case (start_restore snapshot_id)
    then show ?thesis using not_deleted by (auto simp: restores_not_deleted_def)
  next
    case (finish_restore snapshot_id)
    then show ?thesis using not_deleted
      by (auto simp: restores_not_deleted_def dest: subsetD[OF set_remove1_subset])
  qed
qed

lemma exclusion_preserved:
  assumes "exclusion state" and "sip_step state event state'"
  shows "exclusion state'"
  using shape_preserved[OF assms] delete_excludes_work_preserved[OF assms]
    write_slot_exclusion_preserved[OF assms] operations_expect_safe_generation_preserved[OF assms]
    cleanup_excludes_operations_preserved[OF assms] restores_not_deleted_preserved[OF assms]
  by (simp add: exclusion_def)

text \<open>
  By @{text write_slot_exclusion} and @{text cleanup_excludes_operations} a repository cleanup is
  never concurrent with a write of the slot: SIP-G4 in the terms of the slot.
\<close>

lemma cleanup_not_with_write:
  assumes "exclusion state" and "cleanup state = Some generation"
  shows "write_task state = Write_idle \<or> write_task state = Write_choosing"
proof (cases "write_task state")
  case Write_idle
  then show ?thesis by simp
next
  case (Write_finalizing snapshot_id expected)
  with assms have False
    by (auto simp: exclusion_def write_slot_exclusion_def)
  then show ?thesis by simp
next
  case (Write_deleting expected)
  with assms have False by (auto simp: exclusion_def write_slot_exclusion_def)
  then show ?thesis by simp
next
  case Write_choosing
  then show ?thesis by simp
qed

subsection \<open>A completed entry stays as it is while its finalization is in the slot\<close>

text \<open>
  While the write slot holds a finalization, no rule changes a completed entry (the finalization
  itself is the one that removes it, and a delete cannot run), so the shard statuses that the
  finalization was started from are the ones that it finishes with.
\<close>

lemma sip_step_finalizing_keeps_entry:
  assumes "sip_step state event state'" and "exclusion state"
    and "write_task state = Write_finalizing finalizing_snapshot expected"
    and "entry \<in> set (entries state)" and "completed entry"
  shows "(\<exists>snapshot_id new_generation.
            event = Some (Receive_finalize_response (Finalize_done snapshot_id new_generation)))
         \<or> (\<exists>snapshot_id. event = Some (Receive_finalize_response (Finalize_failed snapshot_id)))
         \<or> (write_task state' = write_task state
            \<and> (\<exists>kept \<in> set (entries state'). snapshot kept = snapshot entry
                                             \<and> shards kept = shards entry))"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (update_shard_snapshot_status snapshot_id index shard generation before entry0 after previous)
  from update_shard_snapshot_status have init0: "shards entry0 (index, shard) = Some (Shard_init previous)" by simp
  have "entry \<noteq> entry0"
  proof
    assume same: "entry = entry0"
    with init0 completed_not_init[OF assms(5), of "(index, shard)" previous] show False by simp
  qed
  with update_shard_snapshot_status assms(4) have "entry \<in> set before \<or> entry \<in> set after" by auto
  then have "entry \<in> set (before @ hand_over_shard (index, shard) generation after)"
    using hand_over_keeps_completed[rule_format, of entry after "(index, shard)" generation] assms(5) by auto
  with update_shard_snapshot_status show ?thesis by (auto intro: bexI[of _ entry])
  next
  case (update_shard_snapshot_failed snapshot_id index shard before entry0 after previous)
  from update_shard_snapshot_failed have init0: "shards entry0 (index, shard) = Some (Shard_init previous)" by simp
  have "entry \<noteq> entry0"
  proof
    assume same: "entry = entry0"
    with init0 completed_not_init[OF assms(5), of "(index, shard)" previous] show False by simp
  qed
  with update_shard_snapshot_failed assms(4) have "entry \<in> set before \<or> entry \<in> set after" by auto
  then have "entry \<in> set (before @ hand_over_shard (index, shard) previous after)"
    using hand_over_keeps_completed[rule_format, of entry after "(index, shard)" previous] assms(5) by auto
  with update_shard_snapshot_failed show ?thesis by (auto intro: bexI[of _ entry])
next
  case (mark_shard_missing before entry0 after index shard)
  from mark_shard_missing have queued0: "shards entry0 (index, shard) = Some Shard_queued" by simp
  have "entry \<noteq> entry0"
  proof
    assume same: "entry = entry0"
    with queued0 completed_not_queued[OF assms(5), of "(index, shard)"] show False by simp
  qed
  with mark_shard_missing assms(4) have "entry \<in> set before \<or> entry \<in> set after" by auto
  then have "entry \<in> set (before @ after)" by auto
  with mark_shard_missing show ?thesis by (auto intro: bexI[of _ entry])
next
  case (delete_snapshots_add_to_waiting targets before deletion after)
  have "entry \<in> set (abort_entries targets (entries state))"
    using abort_entries_completed[OF assms(5) assms(4)] by simp
  with delete_snapshots_add_to_waiting show ?thesis by (auto intro: bexI[of _ entry])
next
  case (delete_snapshots_new_entry targets)
  have "entry \<in> set (abort_entries targets (entries state))"
    using abort_entries_completed[OF assms(5) assms(4)] by simp
  with delete_snapshots_new_entry show ?thesis by (auto intro: bexI[of _ entry])
next
  case (delete_snapshots_aborted_only targets)
  have "entry \<in> set (abort_entries targets (entries state))"
    using abort_entries_completed[OF assms(5) assms(4)] by simp
  with delete_snapshots_aborted_only show ?thesis by (auto intro: bexI[of _ entry])
next
  case (finalize_snapshot_done snapshot_id generation before entry0 after)
  then show ?thesis by blast
  next
  case (finalize_snapshot_failed snapshot_id expected before entry0 after)
  then show ?thesis by blast
next
  case (publish_delete_snapshots generation new_shard_generations)
  with assms(2,3) have False
    by (auto simp: exclusion_def delete_excludes_work_def executing_deletion_def)
  then show ?thesis by simp
next
  case (finish_delete_snapshots generation before deletion after)
  with assms(2,3) have False
    by (auto simp: exclusion_def delete_excludes_work_def executing_deletion_def)
  then show ?thesis by simp
  next
  case (finish_delete_failed expected before deletion after)
  with assms(2,3) have False
    by (auto simp: exclusion_def delete_excludes_work_def executing_deletion_def)
  then show ?thesis by simp
next
  case (resolve_safe_generation generation)
  from rebase_entries_member[OF assms(4), of "safe_generation state" generation] obtain rebased where
    "rebased \<in> set (rebase_entries (safe_generation state) generation (entries state))"
    "snapshot rebased = snapshot entry" "shards rebased = shards entry" by blast
  with resolve_safe_generation show ?thesis by auto
qed (use assms(2,3,4) in \<open>auto simp: exclusion_def write_slot_exclusion_def cleanup_excludes_operations_def\<close>)

end
