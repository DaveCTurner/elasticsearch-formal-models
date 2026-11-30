theory Snapshots_In_Progress_Exclusion
  imports Snapshots_In_Progress_Commit
begin

section \<open>What cannot run together (SIP-G3, SIP-G4, SIP-G5, SIP-G7)\<close>

text \<open>
  The clauses about the delete entries, the write slot, the repository cleanup and the restores.
  Each is preserved by every rule, assuming the others in the pre-state.

  \<^item> @{text deletion_queue_shape}: the delete entries are @{text "[]"}, one entry, or an executing
    entry followed by a waiting one. This is what the Java's rules give (a new delete joins the
    waiting one, a new executing one is made only when none is waiting or executing) and it is
    what makes "the" executing delete and "the" waiting delete well defined.
  \<^item> @{text delete_excludes_work} (SIP-G3): while a delete is executing no shard snapshot is
    active, and no finalization is running. A delete reaches the executing state only when no entry
    is writing to the repository, which is the condition of @{text delete_snapshots_new_entry} and
    @{text start_ready_deletions}. A snapshot created while a delete is executing has all its shards
    queued, so it does no shard work until the delete has run. (A snapshot created while a delete
    is only waiting does start its shards, and then the delete keeps waiting: the contract's
    sentence is true only of an executing delete, see the Java notes.)
  \<^item> @{text write_slot_exclusion} (SIP-G5): the slot is held by one write, the finalization of an
    entry that is completed and is still there, or the executing delete, and the generation the
    write expects is not above the safe generation (the resolution of an indeterminate root write
    moves the safe generation under a write that waits). No cleanup runs then.
  \<^item> @{text operations_expect_safe_generation} (SIP-G5, re-basing): every snapshot entry and every
    delete entry expects the safe generation. The commit steps re-base them.
  \<^item> @{text cleanup_excludes_operations} (SIP-G4): a repository cleanup runs only when there is no
    snapshot entry and no delete entry. By @{text write_slot_exclusion} the slot is then not held
    by a write: see @{text cleanup_not_with_write}.
  \<^item> @{text restores_not_deleted} (SIP-G7): no delete entry covers a snapshot that has a restore in
    progress.
\<close>

definition deletion_queue_shape :: "deletion_entry list \<Rightarrow> bool"
  where "deletion_queue_shape deletion_list \<longleftrightarrow>
    (case deletion_list of
      [] \<Rightarrow> True
    | [_] \<Rightarrow> True
    | [first, second] \<Rightarrow> deletion_state first = Delete_started
      \<and> deletion_state second = Delete_waiting
    | _ \<Rightarrow> False)"

definition delete_excludes_work :: "sip_state \<Rightarrow> bool"
  where "delete_excludes_work state \<longleftrightarrow>
    no_active_shard_while_executing state
    \<and> (executing_deletion (deletions state) \<longrightarrow>
        (\<forall>snapshot_id generation. write_task state \<noteq> Write_finalizing snapshot_id generation))"

definition write_slot_exclusion :: "sip_state \<Rightarrow> bool"
  where "write_slot_exclusion state \<longleftrightarrow>
    (\<forall>snapshot_id generation. write_task state = Write_finalizing snapshot_id generation \<longrightarrow>
        generation \<le> safe_generation state
        \<and> cleanup state = None
        \<and> (\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id \<and> completed entry))
    \<and> (\<forall>generation. write_task state = Write_deleting generation \<longrightarrow>
        generation \<le> safe_generation state
        \<and> cleanup state = None
        \<and> executing_deletion (deletions state))"

definition operations_expect_safe_generation :: "sip_state \<Rightarrow> bool"
  where "operations_expect_safe_generation state \<longleftrightarrow>
    (\<forall>entry \<in> set (entries state). repository_state_id entry = safe_generation state)
    \<and> (\<forall>deletion \<in> set (deletions state). deletion_repository_state_id deletion = safe_generation state)"

definition cleanup_excludes_operations :: "sip_state \<Rightarrow> bool"
  where "cleanup_excludes_operations state \<longleftrightarrow>
    (\<forall>generation. cleanup state = Some generation \<longrightarrow>
      generation = safe_generation state \<and> entries state = [] \<and> deletions state = [])"

definition restores_not_deleted :: "sip_state \<Rightarrow> bool"
  where "restores_not_deleted state \<longleftrightarrow>
    (\<forall>snapshot_id \<in> set (restores state). \<forall>deletion \<in> set (deletions state).
      snapshot_id \<notin> deletion_snapshots deletion)"

definition exclusion :: "sip_state \<Rightarrow> bool"
  where "exclusion state \<longleftrightarrow>
    deletion_queue_shape (deletions state)
    \<and> delete_excludes_work state
    \<and> write_slot_exclusion state
    \<and> operations_expect_safe_generation state
    \<and> cleanup_excludes_operations state
    \<and> restores_not_deleted state"

lemma cleanup_none_if_entries: "exclusion state \<Longrightarrow> entries state \<noteq> [] \<Longrightarrow> cleanup state = None"
  by (cases "cleanup state") (auto simp: exclusion_def cleanup_excludes_operations_def)

lemma cleanup_none_if_deletions: "exclusion state \<Longrightarrow> deletions state \<noteq> [] \<Longrightarrow> cleanup state = None"
  by (cases "cleanup state") (auto simp: exclusion_def cleanup_excludes_operations_def)

lemma exclusion_initial: "exclusion initial_sip_state"
  by (simp add: exclusion_def deletion_queue_shape_def delete_excludes_work_def no_active_shard_while_executing_def
      write_slot_exclusion_def operations_expect_safe_generation_def cleanup_excludes_operations_def
      restores_not_deleted_def initial_sip_state_def executing_deletion_def)

subsection \<open>Facts about the delete entries\<close>

lemma list_cases_three:
  obtains (empty) "xs = []" | (single) first where "xs = [first]" | (pair) first second where "xs = [first, second]"
    | (long) first second third rest where "xs = first # second # third # rest"
  by (metis list.exhaust)

lemma shape_cases:
  assumes "deletion_queue_shape deletion_list"
  obtains (empty) "deletion_list = []"
    | (single) deletion where "deletion_list = [deletion]"
    | (pair) first second where "deletion_list = [first, second]" "deletion_state first = Delete_started"
        "deletion_state second = Delete_waiting"
  using assms by (cases deletion_list rule: list_cases_three) (auto simp: deletion_queue_shape_def)

lemma shape_started_head:
  assumes "deletion_queue_shape deletion_list" and "deletion_list = before @ deleted # after"
    and "deletion_state deleted = Delete_started"
    and "\<forall>earlier \<in> set before. deletion_state earlier \<noteq> Delete_started"
  shows "before = []
         \<and> (after = [] \<or> (\<exists>second. after = [second] \<and> deletion_state second = Delete_waiting))"
  using assms(1)
proof (cases rule: shape_cases)
  case empty
  with assms(2) show ?thesis by simp
next
  case (single deletion)
  with assms(2) show ?thesis by (cases before) auto
next
  case (pair first second)
  show ?thesis
  proof (cases before)
    case Nil
    with assms(2) pair show ?thesis by auto
  next
    case (Cons earlier remaining)
    with assms(2) pair have "earlier = first" and "[second] = remaining @ deleted # after" by simp_all
    then have "deleted = second" by (cases remaining) auto
    with assms(3) pair show ?thesis by simp
  qed
qed

lemma shape_start_ready_deletions:
  assumes "deletion_queue_shape deletion_list"
  shows "deletion_queue_shape (start_ready_deletions entry_list deletion_list)"
  using assms
  by (cases rule: shape_cases) (auto simp: start_ready_deletions_def deletion_queue_shape_def)

lemma shape_rebase_deletions:
  "deletion_queue_shape (rebase_deletions old_generation new_generation deletion_list) \<longleftrightarrow>
    deletion_queue_shape deletion_list"
proof -
  have state_same: "\<And>deletion. deletion_state
      (if deletion_repository_state_id deletion = old_generation
       then deletion\<lparr>deletion_repository_state_id := new_generation\<rparr> else deletion) = deletion_state deletion"
    by simp
  show ?thesis
    by (cases deletion_list rule: list_cases_three)
      (auto simp: deletion_queue_shape_def rebase_deletions_def state_same)
qed

lemma executing_start_ready_cases:
  assumes "executing_deletion (start_ready_deletions entry_list deletion_list)"
  shows "executing_deletion deletion_list \<or> (\<forall>entry \<in> set entry_list. \<not> writing_to_repository entry)"
  using assms
  by (cases deletion_list) (auto simp: executing_deletion_def start_ready_deletions_def split: if_splits)

lemma start_ready_deletions_snapshots:
  "\<forall>deletion \<in> set (start_ready_deletions entry_list deletion_list). \<exists>original \<in> set deletion_list.
      deletion_snapshots deletion = deletion_snapshots original
      \<and> deletion_repository_state_id deletion = deletion_repository_state_id original"
  by (cases deletion_list) (auto simp: start_ready_deletions_def)

lemma rebase_deletions_fields:
  "\<forall>deletion \<in> set (rebase_deletions old_generation new_generation deletion_list). \<exists>original \<in> set deletion_list.
      deletion_snapshots deletion = deletion_snapshots original
      \<and> (deletion_repository_state_id original = old_generation \<longrightarrow> deletion_repository_state_id deletion = new_generation)
      \<and> (deletion_repository_state_id original \<noteq> old_generation \<longrightarrow>
          deletion_repository_state_id deletion = deletion_repository_state_id original)"
  by (auto simp: rebase_deletions_def)

subsection \<open>Facts about the entries\<close>

lemma rebase_entries_no_init:
  "(\<forall>entry \<in> set (rebase_entries old_generation new_generation entry_list). \<not> has_init entry) \<longleftrightarrow>
    (\<forall>entry \<in> set entry_list. \<not> has_init entry)"
proof -
  have one: "\<And>entry. has_init (if repository_state_id entry = old_generation
      then entry\<lparr>repository_state_id := new_generation\<rparr> else entry) = has_init entry"
    by (simp add: has_init_def)
  show ?thesis
    unfolding rebase_entries_def Ball_set list.pred_map o_def one by (rule refl)
qed

text \<open>An entry of the list has a re-based copy that differs only in the generation it expects.\<close>

lemma rebase_entries_member:
  assumes "entry \<in> set entry_list"
  shows "\<exists>rebased \<in> set (rebase_entries old_generation new_generation entry_list).
           snapshot rebased = snapshot entry \<and> shards rebased = shards entry"
proof (cases "repository_state_id entry = old_generation")
  case True
  with assms show ?thesis
    by (intro bexI[of _ "entry\<lparr>repository_state_id := new_generation\<rparr>"]) (auto simp: rebase_entries_def)
next
  case False
  with assms show ?thesis
    by (intro bexI[of _ entry]) (auto simp: rebase_entries_def)
qed

lemma rebase_entries_origin:
  assumes "rebased \<in> set (rebase_entries old_generation new_generation entry_list)"
  shows "\<exists>entry \<in> set entry_list. snapshot entry = snapshot rebased \<and> shards entry = shards rebased"
  using assms by (auto simp: rebase_entries_def split: if_splits)

lemma queued_not_completed: "shards entry key = Some Shard_queued \<Longrightarrow> \<not> completed entry"
proof
  assume queued: "shards entry key = Some Shard_queued" and finished: "completed entry"
  from finished[unfolded completed_def] queued have "terminal_status Shard_queued" by blast
  then show False by (simp add: terminal_status_def)
qed

lemma hand_over_keeps_completed:
  "entry \<in> set entry_list \<longrightarrow> completed entry \<longrightarrow> entry \<in> set (hand_over_shard key generation entry_list)"
proof (induction entry_list)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "shards first key = Some Shard_queued")
    case True
    then show ?thesis using queued_not_completed by auto
  next
    case False
    with Cons.IH show ?thesis by auto
  qed
qed

subsection \<open>Preservation, clause by clause\<close>

lemma shape_preserved:
  assumes "exclusion state" and "sip_step state event state'"
  shows "deletion_queue_shape (deletions state')"
proof -
  from assms(1) have shape: "deletion_queue_shape (deletions state)" by (simp add: exclusion_def)
  from assms(2) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id keys)
    then show ?thesis using shape by simp
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    then show ?thesis using shape by simp
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    with shape show ?thesis
    proof (cases rule: shape_cases)
      case empty
      with delete_snapshots_add_to_waiting show ?thesis by simp
    next
      case (single single_deletion)
      with delete_snapshots_add_to_waiting show ?thesis by (cases before) (auto simp: deletion_queue_shape_def)
    next
      case (pair first second)
      with delete_snapshots_add_to_waiting show ?thesis
        by (cases before) (auto simp: deletion_queue_shape_def Cons_eq_append_conv)
    qed
  next
    case (delete_snapshots_new_entry targets)
    from shape show ?thesis
    proof (cases rule: shape_cases)
      case empty
      with delete_snapshots_new_entry show ?thesis by (simp add: deletion_queue_shape_def)
    next
      case (single started)
      with delete_snapshots_new_entry have "deletion_state started \<noteq> Delete_waiting" by simp
      then have "deletion_state started = Delete_started" by (cases "deletion_state started") auto
      with single delete_snapshots_new_entry show ?thesis
        by (simp add: deletion_queue_shape_def executing_deletion_def)
    next
      case (pair first second)
      with delete_snapshots_new_entry show ?thesis by simp
    qed
  next
    case (delete_snapshots_covered targets)
    then show ?thesis using shape by simp
  next
    case (delete_snapshots_aborted_only targets)
    then show ?thesis using shape by simp
  next
    case (begin_delete_snapshots deletion)
    then show ?thesis using shape by simp
  next
    case (begin_finalize_snapshot before entry after)
    then show ?thesis using shape by simp
  next
    case end_repository_data_write_task
    then show ?thesis using shape by simp
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    then show ?thesis
      using shape shape_start_ready_deletions shape_rebase_deletions
      by (simp add: finalize_snapshot_state_def Let_def)
    next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    then show ?thesis
      using shape shape_start_ready_deletions shape_rebase_deletions
      by (simp add: finalize_snapshot_state_def Let_def)
  next
    case (publish_delete_snapshots generation new_shard_generations)
    then show ?thesis using shape shape_rebase_deletions by (simp add: publish_delete_state_def Let_def)
  next
    case (finish_delete_snapshots generation before deletion after)
    have eq: "deletions state = before @ deletion # after" and started: "deletion_state deletion = Delete_started"
      and earlier: "\<forall>earlier \<in> set before. deletion_state earlier \<noteq> Delete_started"
      using finish_delete_snapshots by simp_all
    from shape_started_head[OF shape eq started earlier]
    have "before = []" and "after = []
                            \<or> (\<exists>second. after = [second] \<and> deletion_state second = Delete_waiting)"
      by simp_all
    then have "deletion_queue_shape (deletions_without_snapshots (deletion_snapshots deletion) (before @ after))"
      by (auto simp: deletion_queue_shape_def deletions_without_snapshots_def)
    with finish_delete_snapshots show ?thesis
      using shape_start_ready_deletions
      by (simp add: finish_delete_state_def Let_def)
    next
    case (finish_delete_failed expected before deletion after)
    have eq: "deletions state = before @ deletion # after" and started: "deletion_state deletion = Delete_started"
      and earlier: "\<forall>earlier \<in> set before. deletion_state earlier \<noteq> Delete_started"
      using finish_delete_failed by simp_all
    from shape_started_head[OF shape eq started earlier]
    have "before = []" and "after = []
                            \<or> (\<exists>second. after = [second] \<and> deletion_state second = Delete_waiting)"
      by simp_all
    then have "deletion_queue_shape ((before @ after))"
      by (auto simp: deletion_queue_shape_def deletions_without_snapshots_def)
    with finish_delete_failed show ?thesis
      using shape_start_ready_deletions
      by (simp add: fail_delete_state_def Let_def)
  next
    case (resolve_safe_generation generation)
    then show ?thesis using shape shape_rebase_deletions by simp
  next
    case start_repository_cleanup
    then show ?thesis using shape by simp
  next
    case (finish_repository_cleanup generation expected)
    then show ?thesis using shape by simp
  next
    case (start_restore snapshot_id)
    then show ?thesis using shape by simp
  next
    case (finish_restore snapshot_id)
    then show ?thesis using shape by simp
  next
    case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
    then show ?thesis using shape by simp
    next
    case (mark_shard_missing before entry after index shard)
    then show ?thesis using shape by simp
  qed
qed

lemma executing_replaced_waiting:
  assumes "deletion_state replacement = deletion_state deletion"
  shows "executing_deletion (before @ replacement # after) \<longleftrightarrow> executing_deletion (before @ deletion # after)"
  using assms by (auto simp: executing_deletion_def)

lemma not_writing_no_init: "\<not> writing_to_repository entry \<Longrightarrow> \<not> has_init entry"
  by (simp add: writing_to_repository_def)

text \<open>
  The commit steps start a delete only when no entry is writing to the repository, so if a delete
  is executing after one of them and none was before, no entry has an active shard.
\<close>

lemma no_init_after_start_ready:
  assumes "executing_deletion (rebase_deletions
                                   old_generation
                                   new_generation
                                   (start_ready_deletions entry_list deletion_list))"
    and "\<not> executing_deletion deletion_list"
  shows "\<forall>entry \<in> set (rebase_entries old_generation new_generation entry_list). \<not> has_init entry"
proof -
  from assms(1) have "executing_deletion (start_ready_deletions entry_list deletion_list)"
    by (simp add: executing_rebase_deletions)
  from executing_start_ready_cases[OF this] assms(2)
  have "\<forall>entry \<in> set entry_list. \<not> writing_to_repository entry" by blast
  then have "\<forall>entry \<in> set entry_list. \<not> has_init entry" using not_writing_no_init by blast
  then show ?thesis by (simp add: rebase_entries_no_init)
qed

lemma delete_excludes_work_preserved:
  assumes "exclusion state" and "sip_step state event state'"
  shows "delete_excludes_work state'"
proof -
  from assms(1) have shape: "deletion_queue_shape (deletions state)"
    and no_active: "executing_deletion (deletions state) \<Longrightarrow> \<forall>entry \<in> set (entries state). \<not> has_init entry"
    and not_finalizing: "executing_deletion (deletions state) \<Longrightarrow>
      \<forall>snapshot_id generation. write_task state \<noteq> Write_finalizing snapshot_id generation"
    and finalizing: "\<And>snapshot_id generation. write_task state = Write_finalizing snapshot_id generation \<Longrightarrow>
      \<exists>entry \<in> set (entries state). snapshot entry = snapshot_id \<and> completed entry"
    by (auto simp: exclusion_def delete_excludes_work_def no_active_shard_while_executing_def write_slot_exclusion_def)
  from assms(2) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id keys)
    show ?thesis
      unfolding delete_excludes_work_def no_active_shard_while_executing_def
    proof (intro conjI impI)
      assume executing: "executing_deletion (deletions state')"
      with create_snapshot have executing_before: "executing_deletion (deletions state)" by simp
      have "\<not> has_init \<lparr>
        snapshot            = snapshot_id,
        shards              = \<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None,
        repository_state_id = safe_generation state,
        aborted             = False
      \<rparr>"
        using executing_before by (auto simp: has_init_def initial_shard_status_def)
      with create_snapshot no_active[OF executing_before]
      show "\<forall>entry \<in> set (entries state'). \<not> has_init entry"
        by simp
    next
      assume "executing_deletion (deletions state')"
      with create_snapshot not_finalizing show "\<forall>snapshot_id generation. write_task state' \<noteq> Write_finalizing snapshot_id generation"
        by simp
    qed
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    have "has_init entry" using update_shard_snapshot_status by (auto simp: has_init_def)
    with update_shard_snapshot_status no_active not_finalizing
    show ?thesis
      by (auto simp: delete_excludes_work_def no_active_shard_while_executing_def)
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    then have executing_before: "executing_deletion (deletions state') \<Longrightarrow> executing_deletion (deletions state)"
      by (auto simp: executing_deletion_def)
    show ?thesis
      unfolding delete_excludes_work_def no_active_shard_while_executing_def
    proof (intro conjI impI)
      assume "executing_deletion (deletions state')"
      from abort_entries_has_init[OF no_active[OF executing_before[OF this]]] delete_snapshots_add_to_waiting
      show "\<forall>entry \<in> set (entries state'). \<not> has_init entry" by simp
    next
      assume "executing_deletion (deletions state')"
      from not_finalizing[OF executing_before[OF this]] delete_snapshots_add_to_waiting
      show "\<forall>snapshot_id generation. write_task state' \<noteq> Write_finalizing snapshot_id generation" by simp
    qed
  next
    case (delete_snapshots_new_entry targets)
    show ?thesis
      unfolding delete_excludes_work_def no_active_shard_while_executing_def
    proof (intro conjI impI)
      assume executing: "executing_deletion (deletions state')"
      show "\<forall>entry \<in> set (entries state'). \<not> has_init entry"
      proof (cases "executing_deletion (deletions state)")
        case True
        with delete_snapshots_new_entry abort_entries_has_init[OF no_active[OF True]]
        show ?thesis by simp
      next
        case False
        with executing delete_snapshots_new_entry have
          "\<forall>entry \<in> set (abort_entries targets (entries state)). \<not> writing_to_repository entry"
          by (auto simp: executing_deletion_def split: if_splits)
        with delete_snapshots_new_entry show ?thesis using not_writing_no_init by auto
      qed
    next
      assume executing: "executing_deletion (deletions state')"
      show "\<forall>snapshot_id generation. write_task state' \<noteq> Write_finalizing snapshot_id generation"
      proof (cases "executing_deletion (deletions state)")
        case True
        with delete_snapshots_new_entry not_finalizing
        show ?thesis by simp
      next
        case False
        with executing delete_snapshots_new_entry have not_writing:
          "\<forall>entry \<in> set (abort_entries targets (entries state)). \<not> writing_to_repository entry"
          by (auto simp: executing_deletion_def split: if_splits)
        show ?thesis
        proof (intro allI notI)
          fix snapshot_id generation
          assume "write_task state' = Write_finalizing snapshot_id generation"
          with delete_snapshots_new_entry have "write_task state = Write_finalizing snapshot_id generation" by simp
          from finalizing[OF this] obtain entry where "entry \<in> set (entries state)" "completed entry" by blast
          with not_writing abort_entries_completed
          show False by (auto simp: writing_to_repository_def)
        qed
      qed
    qed
  next
    case (delete_snapshots_covered targets)
    then show ?thesis using no_active not_finalizing
      by (simp add: delete_excludes_work_def no_active_shard_while_executing_def)
  next
    case (delete_snapshots_aborted_only targets)
    then show ?thesis using no_active not_finalizing abort_entries_has_init
      by (auto simp: delete_excludes_work_def no_active_shard_while_executing_def)
  next
    case (begin_delete_snapshots deletion)
    then show ?thesis using no_active by (simp add: delete_excludes_work_def no_active_shard_while_executing_def)
  next
    case (begin_finalize_snapshot before entry after)
    then show ?thesis using no_active by (simp add: delete_excludes_work_def no_active_shard_while_executing_def)
  next
    case end_repository_data_write_task
    then show ?thesis using no_active by (simp add: delete_excludes_work_def no_active_shard_while_executing_def)
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    from finalize_snapshot_done have slot: "\<exists>expected. write_task state = Write_finalizing snapshot_id expected"
      by auto
    then have not_executing: "\<not> executing_deletion (deletions state)" using not_finalizing by auto
    show ?thesis
      unfolding delete_excludes_work_def no_active_shard_while_executing_def
    proof (intro conjI impI)
      assume executing: "executing_deletion (deletions state')"
      let ?remaining = "map (rewrite_generations entry) before @ after"
      have deletions_new: "deletions state' = rebase_deletions
                                                  (safe_generation state)
                                                  generation
                                                  (start_ready_deletions ?remaining (deletions state))"
        and entries_new: "entries state' = rebase_entries (safe_generation state) generation ?remaining"
        using finalize_snapshot_done by (simp_all add: finalize_snapshot_state_def Let_def)
      from no_init_after_start_ready[of "safe_generation state" generation ?remaining "deletions state"]
        executing deletions_new not_executing entries_new
      show "\<forall>entry \<in> set (entries state'). \<not> has_init entry" by simp
    next
      assume "executing_deletion (deletions state')"
      with finalize_snapshot_done show "\<forall>snapshot_id generation. write_task state' \<noteq> Write_finalizing snapshot_id generation"
        by (simp add: finalize_snapshot_state_def Let_def)
    qed
    next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    from finalize_snapshot_failed have slot: "\<exists>expected. write_task state = Write_finalizing snapshot_id expected"
      by auto
    then have not_executing: "\<not> executing_deletion (deletions state)" using not_finalizing by auto
    show ?thesis
      unfolding delete_excludes_work_def no_active_shard_while_executing_def
    proof (intro conjI impI)
      assume executing: "executing_deletion (deletions state')"
      let ?remaining = "map (rewrite_generations entry) before @ after"
      have deletions_new: "deletions state' = rebase_deletions
                                                  (safe_generation state)
                                                  (safe_generation state)
                                                  (start_ready_deletions ?remaining (deletions state))"
        and entries_new: "entries state' = rebase_entries (safe_generation state) (safe_generation state) ?remaining"
        using finalize_snapshot_failed by (simp_all add: finalize_snapshot_state_def Let_def)
      from no_init_after_start_ready[of "safe_generation state" "safe_generation state" ?remaining "deletions state"]
        executing deletions_new not_executing entries_new
      show "\<forall>entry \<in> set (entries state'). \<not> has_init entry" by simp
    next
      assume "executing_deletion (deletions state')"
      with finalize_snapshot_failed show "\<forall>snapshot_id generation. write_task state' \<noteq> Write_finalizing snapshot_id generation"
        by (simp add: finalize_snapshot_state_def Let_def)
    qed
  next
    case (publish_delete_snapshots generation new_shard_generations)
    show ?thesis
      unfolding delete_excludes_work_def no_active_shard_while_executing_def
    proof (intro conjI impI)
      assume "executing_deletion (deletions state')"
      from publish_delete_snapshots have "executing_deletion (deletions state)" by simp
      with no_active have "\<forall>entry \<in> set (entries state). \<not> has_init entry" by simp
      with publish_delete_snapshots show "\<forall>entry \<in> set (entries state'). \<not> has_init entry"
        by (auto simp: publish_delete_state_def Let_def rebase_entries_def has_init_def split: if_splits)
    next
      assume "executing_deletion (deletions state')"
      with publish_delete_snapshots show "\<forall>snapshot_id generation. write_task state' \<noteq> Write_finalizing snapshot_id generation"
        by (simp add: publish_delete_state_def Let_def)
    qed
  next
    case (finish_delete_snapshots generation before deletion after)
    have eq: "deletions state = before @ deletion # after" and started: "deletion_state deletion = Delete_started"
      and earlier: "\<forall>earlier \<in> set before. deletion_state earlier \<noteq> Delete_started"
      using finish_delete_snapshots by simp_all
    from shape_started_head[OF shape eq started earlier]
    have after_waiting:
      "before = []" "after = []
                     \<or> (\<exists>second. after = [second] \<and> deletion_state second = Delete_waiting)"
      by simp_all
    have not_executing_remaining: "\<not> executing_deletion (deletions_without_snapshots (deletion_snapshots deletion) (before @ after))"
      using after_waiting by (auto simp: executing_deletion_def deletions_without_snapshots_def)
    show ?thesis
      unfolding delete_excludes_work_def no_active_shard_while_executing_def
    proof (intro conjI impI)
      assume executing: "executing_deletion (deletions state')"
      let ?started = "start_queued_shards
                          (inflight_generation (repository_shard_generations state) (entries state))
                          {}
                          (entries state)"
      let ?remaining = "deletions_without_snapshots (deletion_snapshots deletion) (before @ after)"
      have deletions_new: "deletions state' = start_ready_deletions ?started ?remaining"
        and entries_new: "entries state' = ?started"
        using finish_delete_snapshots by (simp_all add: finish_delete_state_def Let_def)
      from executing deletions_new have "executing_deletion (start_ready_deletions ?started ?remaining)" by simp
      from executing_start_ready_cases[OF this] not_executing_remaining
      have "\<forall>entry \<in> set ?started. \<not> writing_to_repository entry" by blast
      then show "\<forall>entry \<in> set (entries state'). \<not> has_init entry"
        using not_writing_no_init entries_new by simp
    next
      assume "executing_deletion (deletions state')"
      with finish_delete_snapshots show "\<forall>snapshot_id generation. write_task state' \<noteq> Write_finalizing snapshot_id generation"
        by (simp add: finish_delete_state_def Let_def)
    qed
    next
    case (finish_delete_failed expected before deletion after)
    have eq: "deletions state = before @ deletion # after" and started: "deletion_state deletion = Delete_started"
      and earlier: "\<forall>earlier \<in> set before. deletion_state earlier \<noteq> Delete_started"
      using finish_delete_failed by simp_all
    from shape_started_head[OF shape eq started earlier]
    have after_waiting:
      "before = []" "after = []
                     \<or> (\<exists>second. after = [second] \<and> deletion_state second = Delete_waiting)"
      by simp_all
    have not_executing_remaining: "\<not> executing_deletion ((before @ after))"
      using after_waiting by (auto simp: executing_deletion_def deletions_without_snapshots_def)
    show ?thesis
      unfolding delete_excludes_work_def no_active_shard_while_executing_def
    proof (intro conjI impI)
      assume executing: "executing_deletion (deletions state')"
      let ?started = "start_queued_shards
                          (inflight_generation (repository_shard_generations state) (entries state))
                          {}
                          (entries state)"
      let ?remaining = "(before @ after)"
      have deletions_new: "deletions state' = start_ready_deletions ?started ?remaining"
        and entries_new: "entries state' = ?started"
        using finish_delete_failed by (simp_all add: fail_delete_state_def Let_def)
      from executing deletions_new have "executing_deletion (start_ready_deletions ?started ?remaining)" by simp
      from executing_start_ready_cases[OF this] not_executing_remaining
      have "\<forall>entry \<in> set ?started. \<not> writing_to_repository entry" by blast
      then show "\<forall>entry \<in> set (entries state'). \<not> has_init entry"
        using not_writing_no_init entries_new by simp
    next
      assume "executing_deletion (deletions state')"
      with finish_delete_failed show "\<forall>snapshot_id generation. write_task state' \<noteq> Write_finalizing snapshot_id generation"
        by (simp add: fail_delete_state_def Let_def)
    qed
  next
    case (resolve_safe_generation generation)
    show ?thesis
      unfolding delete_excludes_work_def no_active_shard_while_executing_def
    proof (intro conjI impI)
      assume "executing_deletion (deletions state')"
      with resolve_safe_generation have "executing_deletion (deletions state)"
        by (simp add: executing_rebase_deletions_same)
      with no_active have "\<forall>entry \<in> set (entries state). \<not> has_init entry" by simp
      with resolve_safe_generation show "\<forall>entry \<in> set (entries state'). \<not> has_init entry"
        by (simp add: rebase_entries_no_init)
    next
      assume "executing_deletion (deletions state')"
      with resolve_safe_generation not_finalizing
      show "\<forall>snapshot_id generation. write_task state' \<noteq> Write_finalizing snapshot_id generation"
        by (simp add: executing_rebase_deletions_same)
    qed
  next
    case start_repository_cleanup
    then show ?thesis using no_active not_finalizing by (simp add: delete_excludes_work_def no_active_shard_while_executing_def)
  next
    case (finish_repository_cleanup generation expected)
    then show ?thesis using no_active not_finalizing by (simp add: delete_excludes_work_def no_active_shard_while_executing_def)
  next
    case (start_restore snapshot_id)
    then show ?thesis using no_active not_finalizing by (simp add: delete_excludes_work_def no_active_shard_while_executing_def)
  next
    case (finish_restore snapshot_id)
    then show ?thesis using no_active not_finalizing by (simp add: delete_excludes_work_def no_active_shard_while_executing_def)
  next
    case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
    have "has_init entry" using update_shard_snapshot_failed by (auto simp: has_init_def)
    with update_shard_snapshot_failed no_active not_finalizing
    show ?thesis
      by (auto simp: delete_excludes_work_def no_active_shard_while_executing_def)
    next
    case (mark_shard_missing before entry after index shard)
    have "\<forall>entry' \<in> set (entries state'). has_init entry' \<longrightarrow> has_init entry'"
      by simp
    show ?thesis
      using mark_shard_missing no_active not_finalizing has_init_missing
      by (auto simp: delete_excludes_work_def no_active_shard_while_executing_def)
  qed
qed

end
