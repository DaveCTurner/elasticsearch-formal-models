theory Snapshots_In_Progress_Guarantees
  imports Snapshots_In_Progress_Write_Slot
begin

section \<open>The guarantees of the snapshots-in-progress machine\<close>

text \<open>
  The guarantee of the machine is the conjunction of the queueing clauses (SIP-G1, SIP-G2,
  @{text Snapshots_In_Progress_Queueing}), the exclusion clauses (SIP-G3, SIP-G4, SIP-G5, SIP-G7,
  @{text Snapshots_In_Progress_Exclusion}) and the uniqueness of the snapshots in progress, which
  SIP-G10 reads off. It mentions only the machine's own state. The three obligations of the
  framework are proved below, and @{text sip.guarantee_holds} gives the guarantee in every
  reachable state. Each named guarantee is then stated for a reachable state.

  Not modelled, as they need failures: SIP-G6 (a late or duplicate result), SIP-G8 (failed, aborted
  or missing shards, node loss) and abort, SIP-G9 (names are unique across the repository data,
  which needs the blobs, although the entries' own names are distinct here).

  The machine is its own contract at this layer, so there is no separate contract machine to
  refine: the guarantee is stated on the machine, over the events that cross its boundary.
\<close>

definition distinct_snapshots :: "sip_state \<Rightarrow> bool"
  where "distinct_snapshots state \<longleftrightarrow> distinct (map snapshot (entries state))"

definition sip_guarantee :: "sip_state \<Rightarrow> unit \<Rightarrow> bool"
  where "sip_guarantee state shared \<longleftrightarrow> queueing state \<and> exclusion state \<and> distinct_snapshots state"

subsection \<open>Facts used for the distinct snapshots\<close>

lemma map_snapshot_hand_over: "map snapshot (hand_over_shard key generation entry_list) = map snapshot entry_list"
  by (induction entry_list) auto

lemma map_snapshot_start_queued_shards:
  "map snapshot (start_queued_shards start_generation started_keys entry_list) = map snapshot entry_list"
proof (induction entry_list arbitrary: started_keys)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  then show ?case by (simp add: Let_def)
qed

lemma map_snapshot_rebase_entries:
  "map snapshot (rebase_entries old_generation new_generation entry_list) = map snapshot entry_list"
  by (induction entry_list) (auto simp: rebase_entries_def)

lemma snapshot_rewrite_generations [simp]: "snapshot (rewrite_generations finished entry) = snapshot entry"
  by (simp add: rewrite_generations_def)

lemma distinct_snapshots_initial: "distinct_snapshots initial_sip_state"
  by (simp add: distinct_snapshots_def initial_sip_state_def)

lemma distinct_snapshots_preserved:
  assumes "distinct_snapshots state" and "sip_step state event state'"
  shows "distinct_snapshots state'"
proof -
  from assms(1) have distinct: "distinct (map snapshot (entries state))" by (simp add: distinct_snapshots_def)
  from assms(2) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id keys)
    then have "snapshot_id \<notin> snapshot ` set (entries state)"
      by (auto simp: image_iff)
    with create_snapshot distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    with distinct show ?thesis by (simp add: distinct_snapshots_def map_snapshot_hand_over)
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (delete_snapshots_new_entry targets)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (delete_snapshots_covered targets)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (begin_delete_snapshots deletion)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (begin_finalize_snapshot before entry after)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case end_repository_data_write_task
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    from distinct finalize_snapshot_done have "distinct (map snapshot before @ snapshot entry # map snapshot after)"
      by simp
    then have "distinct (map snapshot before @ map snapshot after)" by (auto simp: distinct_append)
    moreover from finalize_snapshot_done have "map snapshot (entries state') = map snapshot before @ map snapshot after"
      by (simp add: finalize_snapshot_state_def Let_def map_snapshot_rebase_entries o_def)
    ultimately show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (finish_delete_snapshots generation new_shard_generations before deletion after)
    with distinct show ?thesis
      by (simp add: distinct_snapshots_def finish_delete_state_def Let_def map_snapshot_rebase_entries
          map_snapshot_start_queued_shards)
  next
    case start_repository_cleanup
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (finish_repository_cleanup generation expected)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (start_restore snapshot_id)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (finish_restore snapshot_id)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  qed
qed

subsection \<open>The queueing clauses under every rule\<close>

lemma queueing_preserved:
  assumes "queueing state" and "exclusion state" and "sip_step state event state'"
  shows "queueing state'"
proof -
  from assms(2) have no_active: "executing_deletion (deletions state) \<Longrightarrow> \<forall>entry \<in> set (entries state). \<not> has_init entry"
    by (simp add: exclusion_def delete_excludes_work_def no_active_shard_while_executing_def)
  from assms(3) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id keys)
    have "queueing (state\<lparr>entries := entries state @
        [\<lparr>
          snapshot            = snapshot_id,
          shards              = \<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None,
          repository_state_id = safe_generation state
        \<rparr>]\<rparr>)"
      by (rule queueing_append_entry[OF assms(1)]) (auto split: if_splits)
    with create_snapshot show ?thesis by simp
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    have eq: "entries state = before @ entry # after"
      and started: "shards entry (index, shard) = Some (Shard_init previous)"
      using update_shard_snapshot_status by simp_all
    from queueing_update_shard[OF assms(1) eq started, of generation]
    show ?thesis using update_shard_snapshot_status by simp
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    then show ?thesis
      using queueing_same_entries[OF assms(1), of state'] executing_replaced_waiting
      by (auto simp: executing_deletion_def)
  next
    case (delete_snapshots_new_entry targets)
    then show ?thesis
      using queueing_same_entries[OF assms(1), of state'] by (auto simp: executing_deletion_def)
  next
    case (delete_snapshots_covered targets)
    then show ?thesis using assms(1) by simp
  next
    case (begin_delete_snapshots deletion)
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case (begin_finalize_snapshot before entry after)
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case end_repository_data_write_task
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    have eq: "entries state = before @ entry # after" and finished: "completed entry"
      using finalize_snapshot_done by simp_all
    from queueing_finalize[OF assms(1) eq finished, of generation]
    show ?thesis using finalize_snapshot_done by simp
  next
    case (finish_delete_snapshots generation new_shard_generations before deletion after)
    have executing: "executing_deletion (deletions state)"
      using finish_delete_snapshots by (auto simp: executing_deletion_def)
    have "no_active_shard_while_executing state"
      using no_active by (simp add: no_active_shard_while_executing_def)
    from queueing_finish_delete[OF assms(1) this executing, of before deletion after generation new_shard_generations]
    show ?thesis using finish_delete_snapshots by simp
  next
    case start_repository_cleanup
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case (finish_repository_cleanup generation expected)
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case (start_restore snapshot_id)
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case (finish_restore snapshot_id)
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  qed
qed

subsection \<open>The three obligations\<close>

lemma sip_guarantee_initial: "sip.guarantee_initial sip_guarantee"
  by (auto simp: sip.guarantee_initial_def sip_initial_def sip_guarantee_def queueing_initial
      exclusion_initial distinct_snapshots_initial)

lemma sip_guarantee_local_step: "sip.guarantee_local_step sip_guarantee"
  unfolding sip.guarantee_local_step_def sip.local_step_def sip_labelled_step_def sip_guarantee_def
  using queueing_preserved exclusion_preserved distinct_snapshots_preserved by blast

lemma sip_guarantee_environment_step: "sip.guarantee_environment_step sip_guarantee"
  by (simp add: sip.guarantee_environment_step_def sip_guarantee_def)

theorem sip_guarantee_holds: "sip.reachable_state state shared \<Longrightarrow> sip_guarantee state shared"
  using sip.guarantee_holds[OF sip_guarantee_initial sip_guarantee_local_step sip_guarantee_environment_step] .

subsection \<open>The named guarantees\<close>

text \<open>
  SIP-G1: at most one shard snapshot of a shard is active, and later ones are queued in start
  order. In every reachable state, each shard's statuses across the entries in start order have
  an active or queued status followed only by queued ones.
\<close>

theorem sip_g1_one_active_shard_snapshot:
  "sip.reachable_state state shared \<Longrightarrow>
    \<forall>key. sorted_wrt chain_before (chain key (entries state))"
  using sip_guarantee_holds by (simp add: sip_guarantee_def queueing_def shard_queueing_def)

text \<open>
  SIP-G2: the generation in a shard's started marker is the generation of the latest completed shard
  snapshot of that shard before it, or the repository's generation for the shard if there is none.
\<close>

theorem sip_g2_generation_hand_over:
  assumes "sip.reachable_state state shared"
    and "chain key (entries state) = before @ Shard_init generation # after"
  shows "generation = latest_generation (repository_shard_generations state key) before"
proof -
  from sip_guarantee_holds[OF assms(1)] have "generation_hand_over state"
    by (simp add: sip_guarantee_def queueing_def)
  with assms(2) show ?thesis unfolding generation_hand_over_def by blast
qed

text \<open>
  SIP-G3: while a delete is executing no shard snapshot is active (so a snapshot created then has
  every shard queued) and no finalization is running. A delete reaches the executing state only in
  @{text delete_snapshots_new_entry} and @{text start_ready_deletions}, which require that no entry
  is writing to the repository.
\<close>

theorem sip_g3_delete_excludes_work:
  assumes "sip.reachable_state state shared" and "executing_deletion (deletions state)"
  shows "\<forall>entry \<in> set (entries state). \<not> has_init entry"
    and "\<forall>snapshot_id generation. write_task state \<noteq> Write_finalizing snapshot_id generation"
  using sip_guarantee_holds[OF assms(1)] assms(2)
  by (auto simp: sip_guarantee_def exclusion_def delete_excludes_work_def no_active_shard_while_executing_def)

text \<open>
  SIP-G4: a repository cleanup runs only when there is no snapshot entry and no delete entry, and
  then no write holds the slot.
\<close>

theorem sip_g4_cleanup_excludes_everything:
  assumes "sip.reachable_state state shared" and "cleanup state = Some generation"
  shows "entries state = []" and "deletions state = []"
    and "write_task state = Write_idle \<or> write_task state = Write_choosing"
proof -
  from sip_guarantee_holds[OF assms(1)] have exclusion: "exclusion state" by (simp add: sip_guarantee_def)
  with assms(2) show "entries state = []" "deletions state = []"
    by (auto simp: exclusion_def cleanup_excludes_operations_def)
  from cleanup_not_with_write[OF exclusion assms(2)]
  show "write_task state = Write_idle \<or> write_task state = Write_choosing" .
qed

text \<open>
  SIP-G5: at most one write holds the slot (it has one value). The write in the slot expects the
  safe generation, no cleanup runs with it, a finalization in the slot is of a completed entry that
  is still there, and a delete in the slot is the executing one. Every snapshot and delete entry
  expects the safe generation.
\<close>

theorem sip_g5_one_root_writer:
  assumes "sip.reachable_state state shared"
  shows "write_task state = Write_finalizing snapshot_id generation \<Longrightarrow>
      generation = safe_generation state
      \<and> cleanup state = None
      \<and> (\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id \<and> completed entry)"
    and "write_task state = Write_deleting generation \<Longrightarrow>
      generation = safe_generation state
      \<and> cleanup state = None
      \<and> executing_deletion (deletions state)"
    and "\<forall>entry \<in> set (entries state). repository_state_id entry = safe_generation state"
    and "\<forall>deletion \<in> set (deletions state). deletion_repository_state_id deletion = safe_generation state"
  using sip_guarantee_holds[OF assms]
  by (auto simp: sip_guarantee_def exclusion_def write_slot_exclusion_def operations_expect_safe_generation_def)

text \<open>
  SIP-G7: a delete entry never covers a snapshot that has a restore in progress, and a restore never
  starts for a snapshot that a delete entry covers. The first half is the clause; the second is
  the guard of @{text start_restore}, which no step can bypass, since the clause says the
  restores and the deletes stay disjoint.
\<close>

theorem sip_g7_restore_and_delete_disjoint:
  assumes "sip.reachable_state state shared"
  shows "\<forall>snapshot_id \<in> set (restores state). \<forall>deletion \<in> set (deletions state).
    snapshot_id \<notin> deletion_snapshots deletion"
  using sip_guarantee_holds[OF assms] by (simp add: sip_guarantee_def exclusion_def restores_not_deleted_def)

lemma sip_g7_restore_start_refused:
  assumes "deletion \<in> set (deletions state)" and "snapshot_id \<in> deletion_snapshots deletion"
  shows "\<not> sip_step state (Some (Receive_restore_marker (Restore_in_use snapshot_id))) state'"
  using assms by (auto elim: sip_step.cases)

text \<open>
  SIP-G10: the commit of a finalization removes the snapshot's entry at once. Nothing waits for the
  cleanup tail that follows it: the machine has no state for the tail, and its next steps (a
  delete, a snapshot, a restore, the choice of the next write) do not consult one.
\<close>

theorem sip_g10_finalize_done_removes_entry:
  assumes "sip.reachable_state state shared"
    and "sip_step
             state
             (Some (Receive_finalize_response (Finalize_done snapshot_id generation)))
             state'"
  shows "snapshot_id \<notin> snapshot ` set (entries state')"
proof -
  from sip_guarantee_holds[OF assms(1)] have "distinct (map snapshot (entries state))"
    by (simp add: sip_guarantee_def distinct_snapshots_def)
  from assms(2) show ?thesis
  proof (cases rule: sip_step.cases)
    case (finalize_snapshot_done before entry after)
    with \<open>distinct (map snapshot (entries state))\<close>
    show ?thesis
      by (auto simp: finalize_snapshot_state_def Let_def rebase_entries_def rewrite_generations_def)
  qed
qed

end
