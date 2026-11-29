theory System_Restore_Links
  imports System_Record_Links
begin

section \<open>A running restore reads data that no running delete drops\<close>

text \<open>
  A delete drops the containers of the indices that no snapshot of its new data has. A restore that
  is running names the indices of its snapshot, and the new data of a delete still has them: the
  snapshot of a running restore is never a target of the delete (SIP-G7), and the row of the
  snapshot for the index is in the data that the delete rewrites, which is the data of the
  register. The pieces are four links.

  \<^item> @{text link_restores}: every restore in flight has a marker in the master's restores, one per
    restore.
  \<^item> @{text link_delete_targets}: a delete that has not reported holds the entry that the master
    started for its targets.
  \<^item> @{text link_old_data}: a finalize or a delete that has sent its write and awaits the answer
    holds, as its old data, the data of the register.
  \<^item> @{text link_restore_rows}: every index of a restore in flight has, in the data of the register,
    a row for the snapshot of the restore.
\<close>

subsection \<open>The steps of the master and of the restores\<close>

lemma sip_step_restores_same:
  assumes "sip_step state event state'"
    and "\<forall>marker. event \<noteq> Some (Receive_restore_marker marker)"
  shows "restores state' = restores state"
  using assms
  by (cases rule: sip_step.cases) (auto simp: finalize_snapshot_state_def publish_delete_state_def finish_delete_state_def Let_def)

lemma sip_local_event_no_marker:
  assumes "sip_local_event state event"
  shows "\<forall>marker. event \<noteq> Some (Receive_restore_marker marker)"
  using assms by (auto simp: sip_local_event_def)

lemma sip_local_event_no_delete_done:
  assumes "sip_local_event state event"
  shows "\<forall>reported. event \<noteq> Some (Receive_delete_done reported)"
  using assms by (auto simp: sip_local_event_def)

lemma sip_step_restore_marker:
  assumes "sip_step state (Some (Receive_restore_marker marker)) state'"
  shows "(\<exists>snapshot_id. marker = Restore_in_use snapshot_id
                        \<and> restores state' = snapshot_id # restores state)
         \<or> (\<exists>snapshot_id. marker = Restore_finish snapshot_id
                          \<and> snapshot_id \<in> set (restores state)
                          \<and> restores state' = remove1 snapshot_id (restores state))"
  using assms by (cases rule: sip_step.cases) auto

lemma sip_step_begin_delete:
  assumes "sip_step state (Some (Send_delete_request (Delete_start targets expected))) state'"
  shows "\<exists>deletion \<in> set (deletions state). deletion_state deletion = Delete_started
                                            \<and> deletion_snapshots deletion = targets
                                            \<and> deletions state' = deletions state"
  using assms by (cases rule: sip_step.cases) fastforce+

lemma rebase_deletions_kept:
  assumes "deletion \<in> set deletion_list"
  shows "\<exists>kept \<in> set (rebase_deletions old_generation new_generation deletion_list).
           deletion_state kept = deletion_state deletion
           \<and> deletion_snapshots kept = deletion_snapshots deletion"
proof (cases "deletion_repository_state_id deletion = old_generation")
  case True
  with assms show ?thesis
    by (auto simp: rebase_deletions_def image_iff intro!: bexI[of _ "deletion\<lparr>deletion_repository_state_id := new_generation\<rparr>"])
next
  case False
  with assms show ?thesis
    by (auto simp: rebase_deletions_def image_iff intro!: bexI[of _ deletion])
qed

lemma sip_step_started_kept:
  assumes "sip_step state event state'" and "deletion \<in> set (deletions state)"
    and "deletion_state deletion = Delete_started"
    and "\<exists>expected. write_task state = Write_deleting expected"
    and "\<forall>reported. event \<noteq> Some (Receive_delete_done reported)"
  shows "\<exists>kept \<in> set (deletions state'). deletion_state kept = Delete_started
                                         \<and> deletion_snapshots kept = deletion_snapshots deletion"
  using assms
proof (cases rule: sip_step.cases)
  case (publish_delete_snapshots generation new_shard_generations)
  from publish_delete_snapshots have dl: "deletions state' = rebase_deletions
                                                                 (safe_generation state)
                                                                 generation
                                                                 (deletions state)"
    by (simp add: publish_delete_state_def Let_def)
  from rebase_deletions_kept[OF assms(2), of "safe_generation state" generation] assms(3) dl show ?thesis by simp
qed (auto simp: finalize_snapshot_state_def Let_def intro!: bexI[of _ deletion])

lemma restore_step_inner:
  assumes "restore_step local shared None local' shared'"
  shows "(\<forall>key. (restore_runs local' key = None) = (restore_runs local key = None))
         \<and> (\<forall>key run run'. restore_runs local key = Some run \<longrightarrow> restore_runs local' key = Some run'
              \<longrightarrow> restore_run_snapshot run' = restore_run_snapshot run
                \<and> restore_run_indices run' = restore_run_indices run
                \<and> restore_run_data run' = restore_run_data run)"
  using assms
  by (cases rule: restore_step_cases)
     (auto simp: restore_read_snapshot_info_def restore_read_global_metadata_def
        restore_read_index_metadata_def restore_start_shards_def restore_read_shard_snapshot_def
        restore_read_data_blob_def split: if_splits)

lemma restore_step_start:
  assumes "restore_step
               local
               shared
               (Some (Restore_marker_sent (Restore_in_use snapshot_id)))
               local'
               shared'"
  shows "\<exists>key run repository_data.
           restore_runs local key = None
           \<and> restore_runs local' = (restore_runs local)(key \<mapsto> run)
           \<and> restore_run_snapshot run = snapshot_id
           \<and> restore_run_data run = repository_data
           \<and> (\<forall>index \<in> restore_run_indices run. snapshot_id \<in> index_snapshots repository_data index)"
  using assms
proof (cases rule: restore_step_cases)
  case (start snapshot_id' indices include_global_state expected)
  from start(1) have snap: "snapshot_id' = snapshot_id" by simp
  from start(2) obtain key repository_data where
    none: "restore_runs local key = None"
    and restorable: "restorable_data (restore_store shared) repository_data snapshot_id'"
    and metas: "\<forall>index \<in> indices. index_meta_data_generations repository_data snapshot_id' index \<noteq> None"
    and new: "local' = local\<lparr>restore_runs := (restore_runs local)
         (key \<mapsto> restore_new_run snapshot_id' repository_data include_global_state indices)\<rparr>"
    unfolding restore_start_def by blast
  from restorable have member: "snapshot_id' \<in> snapshots repository_data"
    by (simp add: restorable_data_def)
  show ?thesis
    using none new snap member metas
    by (intro exI[of _ key] exI[of _ "restore_new_run
                                          snapshot_id
                                          repository_data
                                          include_global_state
                                          indices"]
        exI[of _ repository_data])
       (auto simp: restore_new_run_def index_snapshots_def)
qed simp_all

lemma restore_step_finish:
  assumes "restore_step
               local
               shared
               (Some (Restore_marker_sent (Restore_finish snapshot_id)))
               local'
               shared'"
  shows "\<exists>key run. restore_runs local key = Some run
                   \<and> restore_run_snapshot run = snapshot_id
                   \<and> restore_runs local' = (restore_runs local)(key := None)"
  using assms
proof (cases rule: restore_step_cases)
  case (finish key run)
  from finish(1) have snap: "snapshot_id = restore_run_snapshot run" by simp
  from finish(2,3) show ?thesis
    by (intro exI[of _ key] exI[of _ run]) (auto simp: restore_finish_def snap)
qed simp_all

lemma system_step_restore_cases:
  assumes "system_step participants sys sys'"
  shows "(restores (system_sip sys') = restores (system_sip sys)
          \<and> system_restore sys' = system_restore sys)
         \<or> (restores (system_sip sys') = restores (system_sip sys)
            \<and> (\<exists>shared'. restore_step
                             (system_restore sys)
                             (restore_view (system_common sys))
                             None
                             (system_restore sys')
                             shared'))
         \<or> (\<exists>marker restore_after shared_after.
              restore_step
                  (system_restore sys)
                  (restore_view (system_common sys))
                  (Some (Restore_marker_sent marker))
                  restore_after
                  shared_after
              \<and> system_restore sys' = restore_after
              \<and> sip_step (system_sip sys) (Some (Receive_restore_marker marker)) (system_sip sys')
              \<and> restore_starts_safe sys restore_after)"
proof (cases "Restore_component \<in> participants")
  case False
  from system_step_frame_locals[OF assms] False have restore: "system_restore sys' = system_restore sys"
    by simp
  from assms False have "restores (system_sip sys') = restores (system_sip sys)"
    by (cases rule: system_step.cases)
       (auto dest: sip_step_restores_same sip_local_event_no_marker)
  with restore show ?thesis by simp
next
  case True
  from assms True show ?thesis
    by (cases rule: system_step.cases) auto
qed

subsection \<open>The data of the register\<close>

definition register_data :: "system \<Rightarrow> repository_data option"
  where "register_data sys =
    repository_data_at (system_store (system_common sys)) (generation (system_metadata (system_common sys)))"

text \<open>
  If the generation of the register is the same after a step, the data it names is the same: the
  root blob of the generation is intact, so it is present after the step, and a blob that is present
  is never overwritten.
\<close>

lemma register_data_kept:
  assumes "system_guarantee sys" and "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and "system_step participants sys sys'"
    and "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
    and "register_data sys = Some data"
  shows "register_data sys' = Some data"
proof (cases "generation (system_metadata (system_common sys)) = empty_repo_gen")
  case True
  with assms(4,5) show ?thesis by (simp add: register_data_def repository_data_at_def)
next
  case False
  let ?generation = "generation (system_metadata (system_common sys))"
  from assms(2) have intact': "intact (system_store (system_common sys')) ?generation"
    using assms(4) by (simp add: root_guarantee_def root_safe_generation_intact_def root_view_def)
  then obtain data' where d': "repository_data_at (system_store (system_common sys')) ?generation = Some data'"
    by (auto simp: intact_def)
  with False have blob': "system_store (system_common sys') (Index_generation_blob ?generation)
                            = Some (Repository_data_blob data')"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  from assms(5) False have blob: "system_store (system_common sys) (Index_generation_blob ?generation)
                                    = Some (Repository_data_blob data)"
    by (auto simp: register_data_def repository_data_at_def split: option.splits blob_content.splits)
  from system_step_store(1)[OF assms(1,3)] blob blob'
  have "data' = data" by auto
  with d' assms(4) show ?thesis by (simp add: register_data_def)
qed

lemma keeps_snapshots_index_snapshots:
  assumes "keeps_snapshots old new"
  shows "index_snapshots old index \<subseteq> index_snapshots new index"
proof
  fix snapshot_id
  assume member: "snapshot_id \<in> index_snapshots old index"
  from member have in_old: "snapshot_id \<in> snapshots old"
    and rows: "(\<exists>shard. (index, shard) \<in> snapshot_shards old snapshot_id)
               \<or> index_meta_data_generations old snapshot_id index \<noteq> None"
    by (simp_all add: index_snapshots_def)
  from assms in_old have in_new: "snapshot_id \<in> snapshots new"
    and shards: "snapshot_shards new snapshot_id = snapshot_shards old snapshot_id"
    and refs: "snapshot_references new snapshot_id = snapshot_references old snapshot_id"
    by (auto simp: keeps_snapshots_def)
  show "snapshot_id \<in> index_snapshots new index"
  proof (cases "index_meta_data_generations old snapshot_id index")
    case None
    with rows shards in_new show ?thesis by (auto simp: index_snapshots_def)
  next
    case (Some uuid)
    then have "Index_metadata_blob index uuid \<in> snapshot_references old snapshot_id"
      by (auto simp: snapshot_references_def)
    with refs have "Index_metadata_blob index uuid \<in> snapshot_references new snapshot_id" by simp
    then have "index_meta_data_generations new snapshot_id index \<noteq> None"
      by (auto simp: snapshot_references_def)
    with in_new show ?thesis by (auto simp: index_snapshots_def)
  qed
qed

subsection \<open>The restores and the master\<close>

definition restore_keys :: "restore_local \<Rightarrow> nat set"
  where "restore_keys local = {key. restore_runs local key \<noteq> None}"

definition restore_snapshot_keys :: "restore_local \<Rightarrow> snapshot_id \<Rightarrow> nat set"
  where "restore_snapshot_keys local snapshot_id =
    {key. \<exists>run. restore_runs local key = Some run \<and> restore_run_snapshot run = snapshot_id}"

lemma restore_snapshot_keys_subset: "restore_snapshot_keys local snapshot_id \<subseteq> restore_keys local"
  by (auto simp: restore_snapshot_keys_def restore_keys_def)

definition link_restores :: "system \<Rightarrow> bool"
  where "link_restores sys =
    (finite (restore_keys (system_restore sys))
     \<and> (\<forall>snapshot_id. card (restore_snapshot_keys (system_restore sys) snapshot_id)
                        \<le> count_list (restores (system_sip sys)) snapshot_id))"

lemma link_restores_initial:
  assumes "system_initial sys"
  shows "link_restores sys"
  using assms
  by (simp add: link_restores_def restore_keys_def restore_snapshot_keys_def system_initial_def
      restore_initial_def sip_initial_def initial_sip_state_def)

lemma count_list_not_member: "x \<notin> set xs \<Longrightarrow> count_list xs x = 0"
  by (induct xs) auto

lemma link_restores_marker:
  assumes "link_restores sys" and "restore_runs (system_restore sys) key = Some run"
  shows "restore_run_snapshot run \<in> set (restores (system_sip sys))"
proof -
  from assms(1) have finite: "finite (restore_snapshot_keys (system_restore sys) (restore_run_snapshot run))"
    using finite_subset[OF restore_snapshot_keys_subset] by (auto simp: link_restores_def)
  from assms(2) have "key \<in> restore_snapshot_keys (system_restore sys) (restore_run_snapshot run)"
    by (auto simp: restore_snapshot_keys_def)
  with finite have "0 < card (restore_snapshot_keys (system_restore sys) (restore_run_snapshot run))"
    by (simp add: card_gt_0_iff) blast
  moreover from assms(1) have "card (restore_snapshot_keys (system_restore sys) (restore_run_snapshot run))
        \<le> count_list (restores (system_sip sys)) (restore_run_snapshot run)"
    by (simp add: link_restores_def)
  ultimately have "0 < count_list (restores (system_sip sys)) (restore_run_snapshot run)" by simp
  note positive = this
  show ?thesis
  proof (rule ccontr)
    assume "restore_run_snapshot run \<notin> set (restores (system_sip sys))"
    then have "count_list (restores (system_sip sys)) (restore_run_snapshot run) = 0"
      by (rule count_list_not_member)
    with positive show False by simp
  qed
qed

lemma count_list_remove1_same: "count_list (remove1 x xs) x = count_list xs x - 1"
  by (induct xs) auto

lemma count_list_remove1_other: "y \<noteq> x \<Longrightarrow> count_list (remove1 x xs) y = count_list xs y"
  by (induct xs) auto

lemma link_restores_step:
  assumes "link_restores sys" and "system_step participants sys sys'"
  shows "link_restores sys'"
  using system_step_restore_cases[OF assms(2)]
proof (elim disjE exE conjE)
  assume "restores (system_sip sys') = restores (system_sip sys)" and "system_restore sys' = system_restore sys"
  with assms(1) show ?thesis by (simp add: link_restores_def)
next
  fix shared'
  assume same: "restores (system_sip sys') = restores (system_sip sys)"
    and step: "restore_step
                   (system_restore sys)
                   (restore_view (system_common sys))
                   None
                   (system_restore sys')
                   shared'"
  note inner = restore_step_inner[OF step]
  have keys: "restore_keys (system_restore sys') = restore_keys (system_restore sys)"
    using inner by (auto simp: restore_keys_def)
  have snapshot_keys: "\<And>snapshot_id. restore_snapshot_keys (system_restore sys') snapshot_id
      = restore_snapshot_keys (system_restore sys) snapshot_id"
  proof -
    fix snapshot_id
    show "restore_snapshot_keys (system_restore sys') snapshot_id
        = restore_snapshot_keys (system_restore sys) snapshot_id"
    proof (intro set_eqI iffI)
      fix key
      assume "key \<in> restore_snapshot_keys (system_restore sys') snapshot_id"
      then obtain run' where run': "restore_runs (system_restore sys') key = Some run'"
        and snap: "restore_run_snapshot run' = snapshot_id" by (auto simp: restore_snapshot_keys_def)
      from run' inner[THEN conjunct1, rule_format, of key]
      obtain run where run: "restore_runs (system_restore sys) key = Some run"
        by auto
      from inner[THEN conjunct2, rule_format, OF run run'] snap
      show "key \<in> restore_snapshot_keys (system_restore sys) snapshot_id"
        using run by (auto simp: restore_snapshot_keys_def)
    next
      fix key
      assume "key \<in> restore_snapshot_keys (system_restore sys) snapshot_id"
      then obtain run where run: "restore_runs (system_restore sys) key = Some run"
        and snap: "restore_run_snapshot run = snapshot_id" by (auto simp: restore_snapshot_keys_def)
      from run inner[THEN conjunct1, rule_format, of key]
      obtain run' where run': "restore_runs (system_restore sys') key = Some run'"
        by auto
      from inner[THEN conjunct2, rule_format, OF run run'] snap
      show "key \<in> restore_snapshot_keys (system_restore sys') snapshot_id"
        using run' by (auto simp: restore_snapshot_keys_def)
    qed
  qed
  from assms(1) same keys snapshot_keys show ?thesis by (simp add: link_restores_def)
next
  fix marker restore_after shared_after
  assume step: "restore_step
                    (system_restore sys)
                    (restore_view (system_common sys))
                    (Some (Restore_marker_sent marker))
                    restore_after
                    shared_after"
    and after: "system_restore sys' = restore_after"
    and sip: "sip_step (system_sip sys) (Some (Receive_restore_marker marker)) (system_sip sys')"
  from assms(1) have finite: "finite (restore_keys (system_restore sys))"
    and counts: "\<And>snapshot_id. card (restore_snapshot_keys (system_restore sys) snapshot_id)
                                 \<le> count_list (restores (system_sip sys)) snapshot_id"
    by (simp_all add: link_restores_def)
  from sip_step_restore_marker[OF sip] show ?thesis
  proof (elim disjE exE conjE)
    fix snapshot_id
    assume marker: "marker = Restore_in_use snapshot_id"
      and restores: "restores (system_sip sys') = snapshot_id # restores (system_sip sys)"
    from restore_step_start[OF step[unfolded marker]]
    obtain key run repository_data where none: "restore_runs (system_restore sys) key = None"
      and runs: "restore_runs restore_after = (restore_runs (system_restore sys))(key \<mapsto> run)"
      and snap: "restore_run_snapshot run = snapshot_id" by blast
    have keys: "restore_keys restore_after = insert key (restore_keys (system_restore sys))"
      using runs by (auto simp: restore_keys_def)
    have snapshot_keys: "\<And>other. restore_snapshot_keys restore_after other
        = (if other = snapshot_id then insert key else (\<lambda>keys. keys)) (restore_snapshot_keys (system_restore sys) other)"
      using runs snap none by (auto simp: restore_snapshot_keys_def split: if_splits)
    have not_member: "key \<notin> restore_snapshot_keys (system_restore sys) snapshot_id"
      using none by (auto simp: restore_snapshot_keys_def)
    show ?thesis unfolding link_restores_def
    proof (intro conjI allI)
      show "finite (restore_keys (system_restore sys'))" using finite keys after by simp
    next
      fix other
      have fin: "finite (restore_snapshot_keys (system_restore sys) other)"
        using finite finite_subset[OF restore_snapshot_keys_subset] by blast
      from counts[of other] show "card (restore_snapshot_keys (system_restore sys') other)
                                   \<le> count_list (restores (system_sip sys')) other"
        using snapshot_keys[of other] after restores not_member fin by (auto split: if_splits)
    qed
  next
    fix snapshot_id
    assume marker: "marker = Restore_finish snapshot_id"
      and member: "snapshot_id \<in> set (restores (system_sip sys))"
      and restores: "restores (system_sip sys') = remove1 snapshot_id (restores (system_sip sys))"
    from restore_step_finish[OF step[unfolded marker]]
    obtain key run where run: "restore_runs (system_restore sys) key = Some run"
      and snap: "restore_run_snapshot run = snapshot_id"
      and runs: "restore_runs restore_after = (restore_runs (system_restore sys))(key := None)" by blast
    have keys: "restore_keys restore_after \<subseteq> restore_keys (system_restore sys)"
      using runs by (auto simp: restore_keys_def split: if_splits)
    have snapshot_keys: "\<And>other. restore_snapshot_keys restore_after other
        = (if other = snapshot_id then restore_snapshot_keys (system_restore sys) other - {key}
           else restore_snapshot_keys (system_restore sys) other)"
      using runs run snap by (auto simp: restore_snapshot_keys_def split: if_splits)
    have key_member: "key \<in> restore_snapshot_keys (system_restore sys) snapshot_id"
      using run snap by (auto simp: restore_snapshot_keys_def)
    show ?thesis unfolding link_restores_def
    proof (intro conjI allI)
      show "finite (restore_keys (system_restore sys'))" using finite keys after finite_subset by auto
    next
      fix other
      have fin: "finite (restore_snapshot_keys (system_restore sys) other)"
        using finite finite_subset[OF restore_snapshot_keys_subset] by blast
      show "card (restore_snapshot_keys (system_restore sys') other)
              \<le> count_list (restores (system_sip sys')) other"
      proof (cases "other = snapshot_id")
        case True
        have "card (restore_snapshot_keys restore_after snapshot_id)
                = card (restore_snapshot_keys (system_restore sys) snapshot_id) - 1"
          using snapshot_keys[of snapshot_id] key_member fin True by (simp add: card_Diff_singleton)
        with counts[of snapshot_id] True show ?thesis
          using after restores by (simp add: count_list_remove1_same)
      next
        case False
        with counts[of other] snapshot_keys[of other]
        show ?thesis
          using after restores by (simp add: count_list_remove1_other)
      qed
    qed
  qed
qed

subsection \<open>A delete in flight holds the entry of its targets\<close>

primrec delete_position_targets :: "delete_position \<Rightarrow> snapshot_id set"
  where "delete_position_targets (List_root_blobs targets expected) = targets"
  | "delete_position_targets (Read_old_data targets expected root_blobs) = targets"
  | "delete_position_targets (List_index_containers targets expected root_blobs old) = targets"
  | "delete_position_targets (Rewrite_shards run rewrite_map) = run_targets run"
  | "delete_position_targets (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) =
      run_targets run"
  | "delete_position_targets (Report_deleted run rewrite_map new_data published removals) = run_targets run"
  | "delete_position_targets (Emit_removal_list run rewrite_map new_data published removals) = run_targets run"

lemma delete_step_targets:
  assumes "delete_step local shared event local' shared'" and "local' = Some position'"
    and "\<forall>request. event \<noteq> Some (Delete_requested request)"
  shows "\<exists>position. local = Some position
                    \<and> delete_position_targets position' = delete_position_targets position
                    \<and> \<not> delete_position_emitting position"
  using assms
  unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE) auto

lemma delete_step_to_await:
  assumes "delete_step local shared event local' shared'"
    and "local' = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)"
  shows "\<exists>rewrite_map'. local = Some (Rewrite_shards run rewrite_map')"
  using assms
  unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE) auto

lemma system_step_delete_move:
  assumes "system_step participants sys sys'" and "system_delete sys' \<noteq> system_delete sys"
  shows "\<exists>event shared'. delete_step
                             (system_delete sys)
                             (delete_view (system_common sys))
                             event
                             (system_delete sys')
                             shared'"
  using assms by (cases rule: system_step.cases) auto

lemma system_step_finalize_move:
  assumes "system_step participants sys sys'" and "system_finalize sys' \<noteq> system_finalize sys"
  shows "\<exists>event shared'. finalizer_step
                             (system_finalize sys)
                             (finalize_view (system_common sys))
                             event
                             (system_finalize sys')
                             shared'"
  using assms by (cases rule: system_step.cases) auto

definition link_delete_targets :: "system \<Rightarrow> bool"
  where "link_delete_targets sys =
    (\<forall>position. system_delete sys = Some position \<longrightarrow> \<not> delete_position_emitting position
       \<longrightarrow> (\<exists>deletion \<in> set (deletions (system_sip sys)).
              deletion_state deletion = Delete_started
              \<and> delete_position_targets position \<subseteq> deletion_snapshots deletion))"

lemma link_delete_targets_initial:
  assumes "system_initial sys"
  shows "link_delete_targets sys"
  using assms by (simp add: link_delete_targets_def system_initial_def delete_initial_def)

text \<open>A step of the master that is not the end of the delete keeps the entry of the delete.\<close>

lemma link_delete_targets_sip_only:
  assumes "link_delete_slot sys" and "link_delete_targets sys"
    and "system_delete sys' = system_delete sys"
    and "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                 \<and> (\<forall>reported. event \<noteq> Some (Receive_delete_done reported))"
  shows "link_delete_targets sys'"
  unfolding link_delete_targets_def
proof (intro allI impI)
  fix position
  assume pos: "system_delete sys' = Some position" and quiet: "\<not> delete_position_emitting position"
  from assms(3) pos have pos0: "system_delete sys = Some position" by simp
  from assms(2)[unfolded link_delete_targets_def, rule_format, OF pos0 quiet]
  obtain deletion where member: "deletion \<in> set (deletions (system_sip sys))"
    and started: "deletion_state deletion = Delete_started"
    and targets: "delete_position_targets position \<subseteq> deletion_snapshots deletion" by blast
  from assms(1)[unfolded link_delete_slot_def, rule_format, OF pos0 quiet]
  have slot: "\<exists>expected. write_task (system_sip sys) = Write_deleting expected" .
  from assms(4) obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
    and not_done: "\<forall>reported. event \<noteq> Some (Receive_delete_done reported)"
    by blast
  from sip_step_started_kept[OF step member started slot not_done]
  obtain kept where
    "kept \<in> set (deletions (system_sip sys'))" "deletion_state kept = Delete_started"
    "deletion_snapshots kept = deletion_snapshots deletion" by blast
  with targets show "\<exists>deletion \<in> set (deletions (system_sip sys')). deletion_state deletion = Delete_started
                                                                    \<and> delete_position_targets position \<subseteq> deletion_snapshots deletion"
    by (intro bexI[of _ kept]) auto
qed

lemma link_delete_targets_joint:
  assumes "link_delete_slot sys" and "link_delete_targets sys"
    and "sip_step (system_sip sys) event (system_sip sys')"
    and "\<forall>reported. event \<noteq> Some (Receive_delete_done reported)"
    and "delete_step
             (system_delete sys)
             (delete_view (system_common sys))
             delete_event
             (system_delete sys')
             shared'"
    and "\<forall>request. delete_event \<noteq> Some (Delete_requested request)"
  shows "link_delete_targets sys'"
  unfolding link_delete_targets_def
proof (intro allI impI)
  fix position'
  assume pos': "system_delete sys' = Some position'" and quiet: "\<not> delete_position_emitting position'"
  from delete_step_targets[OF assms(5) pos' assms(6)]
  obtain position
    where pos: "system_delete sys = Some position"
      and targets: "delete_position_targets position' = delete_position_targets position"
      and quiet0: "\<not> delete_position_emitting position" by blast
  from assms(2)[unfolded link_delete_targets_def, rule_format, OF pos quiet0]
  obtain deletion where member: "deletion \<in> set (deletions (system_sip sys))"
    and started: "deletion_state deletion = Delete_started"
    and covered: "delete_position_targets position \<subseteq> deletion_snapshots deletion" by blast
  from assms(1)[unfolded link_delete_slot_def, rule_format, OF pos quiet0]
  have slot: "\<exists>expected. write_task (system_sip sys) = Write_deleting expected" .
  from sip_step_started_kept[OF assms(3) member started slot assms(4)]
  obtain kept where
    "kept \<in> set (deletions (system_sip sys'))" "deletion_state kept = Delete_started"
    "deletion_snapshots kept = deletion_snapshots deletion" by blast
  with targets covered show "\<exists>deletion \<in> set (deletions (system_sip sys')). deletion_state deletion = Delete_started
                                                                            \<and> delete_position_targets position' \<subseteq> deletion_snapshots deletion"
    by (intro bexI[of _ kept]) auto
qed

lemma link_delete_targets_delete_only:
  assumes "link_delete_targets sys" and "system_sip sys' = system_sip sys"
    and "delete_step
             (system_delete sys)
             (delete_view (system_common sys))
             event
             (system_delete sys')
             shared'"
    and "\<forall>request. event \<noteq> Some (Delete_requested request)"
  shows "link_delete_targets sys'"
  unfolding link_delete_targets_def
proof (intro allI impI)
  fix position'
  assume pos': "system_delete sys' = Some position'" and quiet: "\<not> delete_position_emitting position'"
  from delete_step_targets[OF assms(3) pos' assms(4)]
  obtain position
    where pos: "system_delete sys = Some position"
      and targets: "delete_position_targets position' = delete_position_targets position"
      and quiet0: "\<not> delete_position_emitting position" by blast
  from assms(1)[unfolded link_delete_targets_def, rule_format, OF pos quiet0] assms(2) targets
  show "\<exists>deletion \<in> set (deletions (system_sip sys')). deletion_state deletion = Delete_started
                                                       \<and> delete_position_targets position' \<subseteq> deletion_snapshots deletion" by simp
qed

lemma delete_step_reported_emitting:
  assumes "delete_step local shared (Some (Delete_reported response)) local' shared'"
    and "local' = Some position'"
  shows "delete_position_emitting position'"
  using delete_step_shape[OF assms(1)] assms(2) by auto

lemma delete_step_listed_none:
  assumes "delete_step local shared (Some (Removal_emitted request)) local' shared'"
  shows "local' = None"
  using delete_step_shape[OF assms(1)] by auto

lemma link_delete_targets_step:
  assumes "link_delete_slot sys" and "link_delete_targets sys" and "system_step
                                                                        participants
                                                                        sys
                                                                        sys'"
  shows "link_delete_targets sys'"
proof -
  have sip_only: "\<And>event sip_after. sip_step (system_sip sys) event sip_after \<Longrightarrow> system_sip sys' = sip_after
      \<Longrightarrow> system_delete sys' = system_delete sys
      \<Longrightarrow> (\<forall>reported. event \<noteq> Some (Receive_delete_done reported))
      \<Longrightarrow> link_delete_targets sys'"
    by (rule link_delete_targets_sip_only[OF assms(1,2)]) auto
  from assms(3) show ?thesis
  proof (cases rule: system_step.cases)
    case (sip_alone event sip_after)
    then show ?thesis
      by (intro sip_only[of event sip_after]) (auto dest: sip_local_event_no_delete_done)
  next
    case (shard_result result shard_after shared_after sip_after)
    then show ?thesis by (intro sip_only[of "Some (Receive_shard_result result)" sip_after]) auto
  next
    case (finalize_request request sip_after finalize_after)
    then show ?thesis by (intro sip_only[of "Some (Send_finalize_request request)" sip_after]) auto
  next
    case (restore_marker marker restore_after sip_after)
    then show ?thesis by (intro sip_only[of "Some (Receive_restore_marker marker)" sip_after]) auto
  next
    case (delete_alone delete_after shared_after)
    then show ?thesis
      by (intro link_delete_targets_delete_only[OF assms(2), of _ None shared_after]) auto
  next
    case (root_request_delete request delete_after root_after)
    then show ?thesis
      by (intro link_delete_targets_delete_only[OF assms(2), of _ "Some (Delete_write_sent request)"]) auto
  next
    case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
    then show ?thesis
      by (intro link_delete_targets_joint[OF assms(1,2), where
            event = "Some (Receive_delete_published publish_generation (delete_done_shard_generations publish_data))"
            and delete_event = "Some (Delete_published (Published publish_generation) (entry_indices (system_sip sys)))"
            and shared' = "delete_view (system_common sys)"]) auto
  next
    case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
        finalize_after sip_after)
    then show ?thesis
      by (intro sip_only[of "Some (Receive_finalize_response (Finalize_done snapshot_id new_generation))" sip_after])
         auto
  next
    case (delete_request request sip_after delete_after)
    from delete_request have sip_step: "sip_step
                                            (system_sip sys)
                                            (Some (Send_delete_request request))
                                            sip_after"
      and dstep: "delete_step
                      (system_delete sys)
                      (delete_view (system_common sys))
                      (Some (Delete_requested request))
                      delete_after
                      (delete_view (system_common sys))"
      and eq: "sys' = sys\<lparr>system_sip := sip_after, system_delete := delete_after\<rparr>"
      by blast+
    obtain targets expected where request: "request = Delete_start targets expected"
      by (cases request) auto
    from sip_step[unfolded request] obtain deletion where member: "deletion \<in> set (deletions (system_sip sys))"
      and started: "deletion_state deletion = Delete_started"
      and targets: "deletion_snapshots deletion = targets"
      and deletions: "deletions sip_after = deletions (system_sip sys)"
      using sip_step_begin_delete by blast
    from delete_step_shape[OF dstep] request have "delete_after = Some (List_root_blobs targets expected)"
      by auto
    then show ?thesis
      using eq member started targets deletions
      by (auto simp: link_delete_targets_def)
  next
    case (delete_report reported_generation reported_shards delete_after sip_after)
    then show ?thesis
      unfolding link_delete_targets_def
      using delete_step_reported_emitting by auto
  next
    case (delete_list request delete_after removal_after)
    from delete_list have dstep: "delete_step
                                      (system_delete sys)
                                      (delete_view (system_common sys))
                                      (Some (Removal_emitted request))
                                      delete_after
                                      (delete_view (system_common sys))"
      and eq: "sys' = sys\<lparr>system_delete := delete_after, system_removal := removal_after\<rparr>"
      by blast+
    from delete_step_listed_none[OF dstep] eq show ?thesis by (simp add: link_delete_targets_def)
  qed (use assms(2) in \<open>auto simp: link_delete_targets_def\<close>)
qed

subsection \<open>The step that changes the generation of the register\<close>

lemma system_step_register_cases:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
  shows "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))
         \<or> (generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))
            \<and> (\<exists>new_generation root_after shared_after finalize_after sip_after.
                 root_protocol_step
                     (system_root sys)
                     (root_view (system_common sys))
                     (Some (Root_answered (Published new_generation)))
                     root_after
                     shared_after
                 \<and> finalizer_step
                       (system_finalize sys)
                       (finalize_view (system_common sys))
                       (Some (Root_published (Published new_generation)))
                       finalize_after
                       (finalize_view (system_common sys))
                 \<and> sys' = sys\<lparr>
                   system_root     := root_after,
                   system_finalize := finalize_after,
                   system_sip      := sip_after,
                   system_common   := root_inject shared_after (system_common sys)
                 \<rparr>))
         \<or> (generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))
            \<and> (\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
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
                 \<rparr>))"
proof (cases "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))")
  case True
  then show ?thesis by simp
next
  case changed: False
  have root_moves: "Root_component \<in> participants"
  proof (rule ccontr)
    assume "Root_component \<notin> participants"
    from system_step_frame_metadata[OF assms(2) this] changed
    show False by simp
  qed
  from assms(1) have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from assms(2) show ?thesis
  proof (cases rule: system_step.cases)
    case (root_alone root_after shared_after)
    from root_alone have rstep: "root_protocol_step
                                     (system_root sys)
                                     (root_view (system_common sys))
                                     None
                                     root_after
                                     shared_after"
      and eq: "sys' = sys\<lparr>
        system_root   := root_after,
        system_common := root_inject shared_after (system_common sys)
      \<rparr>"
      by blast+
    from changed eq have "generation (root_metadata shared_after)
                            \<noteq> generation (root_metadata (root_view (system_common sys)))"
      by (simp add: root_inject_def root_view_def)
    from root_step_generation_change[OF root_g rstep this]
    show ?thesis by simp
  next
    case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
    from root_publish_finalize have rstep: "root_protocol_step
                                                (system_root sys)
                                                (root_view (system_common sys))
                                                (Some (Root_answered (Published new_generation)))
                                                root_after
                                                shared_after"
      and fstep: "finalizer_step
                      (system_finalize sys)
                      (finalize_view (system_common sys))
                      (Some (Root_published (Published new_generation)))
                      finalize_after
                      (finalize_view (system_common sys))"
      and eq: "sys' = sys\<lparr>
        system_root     := root_after,
        system_finalize := finalize_after,
        system_sip      := sip_after,
        system_common   := root_inject shared_after (system_common sys)
      \<rparr>"
      by blast+
    show ?thesis using changed rstep fstep eq by blast
  next
    case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
    show ?thesis using changed root_publish_delete by blast
  qed (use changed root_moves in auto)
qed

lemma commit_register_data:
  assumes "system_guarantee sys"
    and "root_protocol_step
             (system_root sys)
             (root_view (system_common sys))
             (Some (Root_answered result))
             root_after
             shared_after"
    and "generation (system_metadata (root_inject shared_after (system_common sys)))
           \<noteq> generation (system_metadata (system_common sys))"
  shows "\<exists>new. result = Published new
               \<and> new \<noteq> empty_repo_gen
               \<and> generation (system_metadata (root_inject shared_after (system_common sys))) = new
               \<and> system_store (root_inject shared_after (system_common sys)) = system_store (system_common sys)"
proof -
  from assms(1) have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from assms(3) have "generation (root_metadata shared_after)
                        \<noteq> generation (root_metadata (root_view (system_common sys)))"
    by (simp add: root_inject_def root_view_def)
  from root_step_generation_change[OF root_g assms(2) this]
  show ?thesis by (auto simp: root_inject_def root_view_def)
qed

subsection \<open>The old data of the operation that awaits its publication\<close>

lemma finalize_register_data:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_register_safe sys" and "link_expected_safe sys"
    and "system_finalize sys = Some (Write_snapshot_metadata
                                         snapshot_id
                                         results
                                         expected
                                         existing
                                         metas
                                         outstanding)"
  shows "register_data sys = Some existing"
proof -
  have "finalize_position_expected (Write_snapshot_metadata
                                        snapshot_id
                                        results
                                        expected
                                        existing
                                        metas
                                        outstanding)
        =
         Some expected" by simp
  from expected_is_register_generation(1)[OF assms(4,5) assms(6) this]
  have gen: "expected = generation (system_metadata (system_common sys))" .
  from assms(1,6) have "finalize_position_ok (finalize_view (system_common sys))
      (Write_snapshot_metadata snapshot_id results expected existing metas outstanding)"
    by (simp add: system_guarantee_def finalizer_guarantee_def)
  then have "repository_data_at (system_store (system_common sys)) expected = Some existing"
    by (auto simp: finalize_view_def)
  with gen show ?thesis by (simp add: register_data_def)
qed

lemma delete_register_data:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_register_safe sys" and "link_expected_safe sys"
    and "system_delete sys = Some (Rewrite_shards run rewrite_map)"
  shows "register_data sys = Some (run_old run)"
proof -
  have "delete_position_expected (Rewrite_shards run rewrite_map) = Some (run_expected run)" by simp
  from expected_is_register_generation(2)[OF assms(4,5) assms(6) this]
  have gen: "run_expected run = generation (system_metadata (system_common sys))" .
  from assms(1,6) have "delete_position_ok (delete_view (system_common sys)) (Rewrite_shards run rewrite_map)"
    by (simp add: system_guarantee_def delete_guarantee_def)
  then have "repository_data_at (system_store (system_common sys)) (run_expected run) = Some (run_old run)"
    by (auto simp: delete_view_def)
  with gen show ?thesis by (simp add: register_data_def)
qed

definition link_old_data :: "system \<Rightarrow> bool"
  where "link_old_data sys =
    ((\<forall>snapshot_id expected existing new_data.
        system_finalize sys = Some (Finalizer_Contract.Await_publication
                                        snapshot_id
                                        expected
                                        existing
                                        new_data)
        \<longrightarrow> register_data sys = Some existing)
     \<and> (\<forall>run rewrite_map new_data.
        system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                      run
                                      rewrite_map
                                      new_data)
        \<longrightarrow> register_data sys = Some (run_old run)))"

lemma link_old_data_initial:
  assumes "system_initial sys"
  shows "link_old_data sys"
  using assms by (simp add: link_old_data_def system_initial_def finalizer_initial_def delete_initial_def)

lemma link_old_data_step:
  assumes "system_guarantee sys" and "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and "link_finalize_slot sys"
    and "link_delete_slot sys" and "link_register_safe sys" and "link_expected_safe sys"
    and "link_old_data sys" and step: "system_step participants sys sys'"
  shows "link_old_data sys'"
proof -
  note cases3 = system_step_register_cases[OF assms(1) step]
  show ?thesis unfolding link_old_data_def
  proof (intro conjI allI impI)
    fix snapshot_id expected existing new_data
    assume pos': "system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                                   snapshot_id
                                                   expected
                                                   existing
                                                   new_data)"
    from cases3 show "register_data sys' = Some existing"
    proof (elim disjE conjE)
      assume same: "generation (system_metadata (system_common sys'))
                      = generation (system_metadata (system_common sys))"
      have prev: "register_data sys = Some existing"
      proof (cases "system_finalize sys' = system_finalize sys")
        case True
        with pos' assms(7) show ?thesis by (simp add: link_old_data_def)
      next
        case False
        from system_step_finalize_move[OF step False]
        obtain event shared' where
          fstep: "finalizer_step
                      (system_finalize sys)
                      (finalize_view (system_common sys))
                      event
                      (system_finalize sys')
                      shared'" by blast
        from finalizer_step_shape[OF fstep] pos'
        obtain results metas where pos: "system_finalize sys = Some (Write_snapshot_metadata
                                                                         snapshot_id
                                                                         results
                                                                         expected
                                                                         existing
                                                                         metas
                                                                         {})"
          by (elim disjE exE conjE) auto
        from finalize_register_data[OF assms(1,3,4,5,6) pos]
        show ?thesis .
      qed
      from register_data_kept[OF assms(1,2) step same prev]
      show ?thesis .
    next
      assume "generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))"
        and "\<exists>new_generation root_after shared_after finalize_after sip_after.
               root_protocol_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_answered (Published new_generation)))
                   root_after
                   shared_after
               \<and> finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Root_published (Published new_generation)))
                     finalize_after
                     (finalize_view (system_common sys))
               \<and> sys' = sys\<lparr>
                 system_root     := root_after,
                 system_finalize := finalize_after,
                 system_sip      := sip_after,
                 system_common   := root_inject shared_after (system_common sys)
               \<rparr>"
      then obtain new_generation root_after shared_after finalize_after sip_after where
        fstep: "finalizer_step
                    (system_finalize sys)
                    (finalize_view (system_common sys))
                    (Some (Root_published (Published new_generation)))
                    finalize_after
                    (finalize_view (system_common sys))"
        and eq: "sys' = sys\<lparr>
          system_root     := root_after,
          system_finalize := finalize_after,
          system_sip      := sip_after,
          system_common   := root_inject shared_after (system_common sys)
        \<rparr>" by blast
      from eq pos' have "finalize_after = Some (Finalizer_Contract.Await_publication
                                                    snapshot_id
                                                    expected
                                                    existing
                                                    new_data)" by simp
      from finalizer_step_shape[OF fstep] this show ?thesis by auto
    next
      assume "generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))"
        and "\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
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
        dstep: "delete_step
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
      from eq pos' have fin: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                              snapshot_id
                                                              expected
                                                              existing
                                                              new_data)" by simp
      from delete_step_shape[OF dstep] obtain run rewrite_map new_data' where
        dpos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                             run
                                             rewrite_map
                                             new_data')"
        by auto
      have False by (rule slots_exclusive[OF assms(3,4) fin _ dpos]) simp_all
      then show ?thesis ..
    qed
  next
    fix run rewrite_map new_data
    assume pos': "system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                 run
                                                 rewrite_map
                                                 new_data)"
    from cases3 show "register_data sys' = Some (run_old run)"
    proof (elim disjE conjE)
      assume same: "generation (system_metadata (system_common sys'))
                      = generation (system_metadata (system_common sys))"
      have prev: "register_data sys = Some (run_old run)"
      proof (cases "system_delete sys' = system_delete sys")
        case True
        with pos' assms(7) show ?thesis by (simp add: link_old_data_def)
      next
        case False
        from system_step_delete_move[OF step False]
        obtain event shared' where
          dstep: "delete_step
                      (system_delete sys)
                      (delete_view (system_common sys))
                      event
                      (system_delete sys')
                      shared'" by blast
        from delete_step_to_await[OF dstep pos'] obtain rewrite_map' where
          pos: "system_delete sys = Some (Rewrite_shards run rewrite_map')" by blast
        from delete_register_data[OF assms(1,3,4,5,6) pos]
        show ?thesis .
      qed
      from register_data_kept[OF assms(1,2) step same prev]
      show ?thesis .
    next
      assume "generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))"
        and "\<exists>new_generation root_after shared_after finalize_after sip_after.
               root_protocol_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_answered (Published new_generation)))
                   root_after
                   shared_after
               \<and> finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Root_published (Published new_generation)))
                     finalize_after
                     (finalize_view (system_common sys))
               \<and> sys' = sys\<lparr>
                 system_root     := root_after,
                 system_finalize := finalize_after,
                 system_sip      := sip_after,
                 system_common   := root_inject shared_after (system_common sys)
               \<rparr>"
      then obtain new_generation root_after shared_after finalize_after sip_after where
        fstep: "finalizer_step
                    (system_finalize sys)
                    (finalize_view (system_common sys))
                    (Some (Root_published (Published new_generation)))
                    finalize_after
                    (finalize_view (system_common sys))"
        and eq: "sys' = sys\<lparr>
          system_root     := root_after,
          system_finalize := finalize_after,
          system_sip      := sip_after,
          system_common   := root_inject shared_after (system_common sys)
        \<rparr>" by blast
      from eq pos' have dpos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                             run
                                                             rewrite_map
                                                             new_data)" by simp
      from finalizer_step_shape[OF fstep] obtain snapshot_id expected existing new_data' where
        fin: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              new_data')"
        by auto
      have False by (rule slots_exclusive[OF assms(3,4) fin _ dpos]) simp_all
      then show ?thesis ..
    next
      assume "generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))"
        and "\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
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
        dstep: "delete_step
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
      from eq pos' have "delete_after = Some (Delete_Snapshots_Contract.Await_publication
                                                  run
                                                  rewrite_map
                                                  new_data)" by simp
      from delete_step_shape[OF dstep] this show ?thesis by auto
    qed
  qed
qed

subsection \<open>The rows of the running restores are in the data of the register\<close>

lemma restore_row_source:
  assumes "system_step participants sys sys'"
    and "restore_runs (system_restore sys') key = Some run" and "index \<in> restore_run_indices run"
    and "generation (system_metadata (system_common sys)) = safe_generation (system_sip sys)"
  shows "(\<exists>run0. restore_runs (system_restore sys) key = Some run0
                 \<and> restore_run_snapshot run0 = restore_run_snapshot run
                 \<and> index \<in> restore_run_indices run0)
         \<or> (\<exists>data. register_data sys = Some data
                   \<and> restore_run_snapshot run \<in> index_snapshots data index)"
  using system_step_restore_cases[OF assms(1)]
proof (elim disjE exE conjE)
  assume "restores (system_sip sys') = restores (system_sip sys)" and "system_restore sys' = system_restore sys"
  with assms(2,3) show ?thesis by auto
next
  fix shared'
  assume "restores (system_sip sys') = restores (system_sip sys)"
    and step: "restore_step
                   (system_restore sys)
                   (restore_view (system_common sys))
                   None
                   (system_restore sys')
                   shared'"
  note inner = restore_step_inner[OF step]
  have "restore_runs (system_restore sys) key \<noteq> None"
    using assms(2) inner[THEN conjunct1, rule_format, of key] by auto
  then obtain run0 where run0: "restore_runs (system_restore sys) key = Some run0"
    by (cases "restore_runs (system_restore sys) key") auto
  from inner[THEN conjunct2, rule_format, OF run0 assms(2)] run0 assms(3)
  show ?thesis by auto
next
  fix marker restore_after shared_after
  assume step: "restore_step
                    (system_restore sys)
                    (restore_view (system_common sys))
                    (Some (Restore_marker_sent marker))
                    restore_after
                    shared_after"
    and after: "system_restore sys' = restore_after"
    and safe: "restore_starts_safe sys restore_after"
  from assms(2) after have run_after: "restore_runs restore_after key = Some run" by simp
  show ?thesis
  proof (cases marker)
    case (Restore_in_use snapshot_id)
    from restore_step_start[OF step[unfolded Restore_in_use]]
    obtain key0 run0 data0 where none0: "restore_runs (system_restore sys) key0 = None"
      and runs0: "restore_runs restore_after = (restore_runs (system_restore sys))(key0 \<mapsto> run0)"
      and data0: "restore_run_data run0 = data0"
      and rows0: "\<forall>index \<in> restore_run_indices run0. restore_run_snapshot run0 \<in> index_snapshots data0 index"
      using restore_step_start by blast
    show ?thesis
    proof (cases "key = key0")
      case True
      with run_after runs0 have run: "run = run0" by simp
      from safe[unfolded restore_starts_safe_def, rule_format, OF run_after] none0 True
      have "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
              = Some (restore_run_data run)"
        by simp
      with run data0 rows0 assms(3,4) show ?thesis by (auto simp: register_data_def)
    next
      case False
      with run_after runs0 have "restore_runs (system_restore sys) key = Some run" by simp
      with assms(3) show ?thesis by blast
    qed
  next
    case (Restore_finish snapshot_id)
    from restore_step_finish[OF step[unfolded Restore_finish]]
    obtain key0 run0 where runs0: "restore_runs restore_after = (restore_runs (system_restore sys))(key0 := None)"
      by blast
    with run_after have "restore_runs (system_restore sys) key = Some run" by (auto split: if_splits)
    with assms(3) show ?thesis by blast
  qed
qed

definition link_restore_rows :: "system \<Rightarrow> bool"
  where "link_restore_rows sys =
    (\<forall>key run index. restore_runs (system_restore sys) key = Some run
       \<longrightarrow> index \<in> restore_run_indices run
       \<longrightarrow> (\<exists>data. register_data sys = Some data
                 \<and> restore_run_snapshot run \<in> index_snapshots data index))"

lemma link_restore_rows_initial:
  assumes "system_initial sys"
  shows "link_restore_rows sys"
  using assms by (simp add: link_restore_rows_def system_initial_def restore_initial_def)

lemma link_restore_rows_step:
  assumes "system_guarantee sys" and "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and "link_restores sys"
    and "link_delete_targets sys" and "link_old_data sys" and "link_restore_rows sys"
    and register: "link_register_safe sys"
    and step: "system_step participants sys sys'"
  shows "link_restore_rows sys'"
  unfolding link_restore_rows_def
proof (intro allI impI)
  fix key run index
  assume run': "restore_runs (system_restore sys') key = Some run"
    and member: "index \<in> restore_run_indices run"
  note row_old = assms(6)[unfolded link_restore_rows_def, rule_format]
  from system_step_register_cases[OF assms(1) step]
  show "\<exists>data. register_data sys' = Some data
               \<and> restore_run_snapshot run \<in> index_snapshots data index"
  proof (elim disjE conjE)
    assume same: "generation (system_metadata (system_common sys'))
                    = generation (system_metadata (system_common sys))"
    from restore_row_source[OF step run' member register[unfolded link_register_safe_def]]
    show ?thesis
    proof
      assume "\<exists>run0. restore_runs (system_restore sys) key = Some run0
                     \<and> restore_run_snapshot run0 = restore_run_snapshot run
                     \<and> index \<in> restore_run_indices run0"
      then obtain run0 where run0: "restore_runs (system_restore sys) key = Some run0"
        and snap: "restore_run_snapshot run0 = restore_run_snapshot run"
        and member0: "index \<in> restore_run_indices run0" by blast
      from row_old[OF run0 member0] obtain data where "register_data sys = Some data"
        and "restore_run_snapshot run0 \<in> index_snapshots data index" by blast
      with register_data_kept[OF assms(1,2) step same] snap
      show ?thesis by auto
    next
      assume "\<exists>data. register_data sys = Some data
                     \<and> restore_run_snapshot run \<in> index_snapshots data index"
      then obtain data where "register_data sys = Some data"
        and "restore_run_snapshot run \<in> index_snapshots data index" by blast
      with register_data_kept[OF assms(1,2) step same]
      show ?thesis by blast
    qed
  next
    assume changed: "generation (system_metadata (system_common sys'))
                       \<noteq> generation (system_metadata (system_common sys))"
      and "\<exists>new_generation root_after shared_after finalize_after sip_after.
               root_protocol_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_answered (Published new_generation)))
                   root_after
                   shared_after
               \<and> finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Root_published (Published new_generation)))
                     finalize_after
                     (finalize_view (system_common sys))
               \<and> sys' = sys\<lparr>
                 system_root     := root_after,
                 system_finalize := finalize_after,
                 system_sip      := sip_after,
                 system_common   := root_inject shared_after (system_common sys)
               \<rparr>"
    then obtain new_generation root_after shared_after finalize_after sip_after where
      rstep: "root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_answered (Published new_generation)))
                  root_after
                  shared_after"
      and fstep: "finalizer_step
                      (system_finalize sys)
                      (finalize_view (system_common sys))
                      (Some (Root_published (Published new_generation)))
                      finalize_after
                      (finalize_view (system_common sys))"
      and eq: "sys' = sys\<lparr>
        system_root     := root_after,
        system_finalize := finalize_after,
        system_sip      := sip_after,
        system_common   := root_inject shared_after (system_common sys)
      \<rparr>" by blast
    from run' eq have run0: "restore_runs (system_restore sys) key = Some run" by simp
    from row_old[OF run0 member] obtain data where reg: "register_data sys = Some data"
      and row: "restore_run_snapshot run \<in> index_snapshots data index" by blast
    from finalizer_step_shape[OF fstep]
    obtain snapshot_id expected existing new_data published cleanup_list where
      fpos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                             snapshot_id
                                             expected
                                             existing
                                             new_data)"
      and pub0: "published = new_generation"
      and stored: "finalize_store (finalize_view (system_common sys)) (Index_generation_blob published)
                     = Some (Repository_data_blob new_data)"
      by (elim disjE exE conjE) auto
    from assms(1) fpos have fin_ok: "finalize_position_ok (finalize_view (system_common sys))
        (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)"
      by (simp add: system_guarantee_def finalizer_guarantee_def)
    then have keeps: "keeps_snapshots existing new_data" by simp
    from assms(5)[unfolded link_old_data_def] fpos reg
    have data: "data = existing" by auto
    from row data keeps_snapshots_index_snapshots[OF keeps]
    have row': "restore_run_snapshot run \<in> index_snapshots new_data index" by auto
    from changed eq have changed': "generation (system_metadata (root_inject shared_after (system_common sys)))
                                      \<noteq> generation (system_metadata (system_common sys))" by simp
    from commit_register_data[OF assms(1) rstep changed']
    obtain new where pub: "Published published = Published new" and nonempty: "new \<noteq> empty_repo_gen"
      and gen: "generation (system_metadata (root_inject shared_after (system_common sys))) = new"
      and store: "system_store (root_inject shared_after (system_common sys)) = system_store (system_common sys)"
      using pub0 by auto
    from pub have "published = new" by simp
    with stored nonempty gen store eq have "register_data sys' = Some new_data"
      by (simp add: register_data_def repository_data_at_def finalize_view_def)
    with row' show ?thesis by blast
  next
    assume changed: "generation (system_metadata (system_common sys'))
                       \<noteq> generation (system_metadata (system_common sys))"
      and "\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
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
    from run' eq have run0: "restore_runs (system_restore sys) key = Some run" by simp
    from row_old[OF run0 member] obtain data where reg: "register_data sys = Some data"
      and row: "restore_run_snapshot run \<in> index_snapshots data index" by blast
    from dstep have recv: "delete_receive_published
                               new_generation
                               (entry_indices (system_sip sys))
                               (system_delete sys)
                               (delete_view (system_common sys))
                               delete_after
                               (delete_view (system_common sys))"
      unfolding delete_step_def by auto
    then obtain delete_run rewrite_map new_data where
      dpos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                           delete_run
                                           rewrite_map
                                           new_data)"
      and stored: "delete_store (delete_view (system_common sys)) (Index_generation_blob new_generation)
                     = Some (Repository_data_blob new_data)"
      unfolding delete_receive_published_def by blast
    from assms(5)[unfolded link_old_data_def] dpos reg
    have data: "data = run_old delete_run" by auto
    from link_restores_marker[OF assms(3) run0] have marked: "restore_run_snapshot run \<in> set (restores (system_sip sys))" .
    from assms(4)[unfolded link_delete_targets_def, rule_format, OF dpos]
    obtain deletion where
      "deletion \<in> set (deletions (system_sip sys))"
      and targets: "delete_position_targets (Delete_Snapshots_Contract.Await_publication
                                                 delete_run
                                                 rewrite_map
                                                 new_data)
                      \<subseteq> deletion_snapshots deletion" by auto
    moreover from assms(1) have "restores_not_deleted (system_sip sys)"
      by (simp add: system_guarantee_def sip_guarantee_def exclusion_def)
    ultimately have not_target: "restore_run_snapshot run \<notin> run_targets delete_run"
      using marked targets by (auto simp: restores_not_deleted_def)
    from assms(1) have del_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from del_g dpos have ok: "delete_position_ok (delete_view (system_common sys))
        (Delete_Snapshots_Contract.Await_publication delete_run rewrite_map new_data)"
      unfolding delete_guarantee_def by blast

    then have nd: "new_data = remove_snapshots
                                  (run_targets delete_run)
                                  (rewrite_updates rewrite_map)
                                  (run_old delete_run)" by simp
    from row data not_target have row': "restore_run_snapshot run \<in> index_snapshots new_data index"
      by (simp add: nd remove_snapshots_index_snapshots)
    from changed eq have changed': "generation (system_metadata (root_inject shared_after (system_common sys)))
                                      \<noteq> generation (system_metadata (system_common sys))" by simp
    from commit_register_data[OF assms(1) rstep changed']
    obtain new where pub: "Published new_generation = Published new" and nonempty: "new \<noteq> empty_repo_gen"
      and gen_eq: "generation (system_metadata (root_inject shared_after (system_common sys))) = new"
      and store: "system_store (root_inject shared_after (system_common sys)) = system_store (system_common sys)"
      by auto
    from pub have "new_generation = new" by simp
    with stored nonempty gen_eq store eq have "register_data sys' = Some new_data"
      by (simp add: register_data_def repository_data_at_def delete_view_def)
    with row' show ?thesis by blast
  qed
qed

subsection \<open>The rows of the running restores survive in the new data of a delete\<close>

text \<open>
  A delete that has sent its write has new data with every index of every running restore: the
  restore's snapshot is not one of the targets, and its row is in the data that the delete rewrote,
  which is the data of the register.
\<close>

definition link_restore_data :: "system \<Rightarrow> bool"
  where "link_restore_data sys =
    (\<forall>run rewrite_map new_data.
       system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                     run
                                     rewrite_map
                                     new_data)
       \<longrightarrow> restore_indices (system_restore sys) \<subseteq> data_indices new_data)"

lemma link_restore_data_holds:
  assumes "system_guarantee sys" and "link_restores sys" and "link_delete_targets sys"
    and "link_old_data sys" and "link_restore_rows sys"
  shows "link_restore_data sys"
  unfolding link_restore_data_def
proof (intro allI impI subsetI)
  fix run rewrite_map new_data index
  assume dpos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              new_data)"
    and member: "index \<in> restore_indices (system_restore sys)"
  from member obtain key restore_run where run0: "restore_runs (system_restore sys) key = Some restore_run"
    and indexed: "index \<in> restore_run_indices restore_run" by (auto simp: restore_indices_def)
  from assms(5)[unfolded link_restore_rows_def, rule_format, OF run0 indexed]
  obtain data where
    reg: "register_data sys = Some data"
    and row: "restore_run_snapshot restore_run \<in> index_snapshots data index" by blast
  from assms(4)[unfolded link_old_data_def] dpos reg
  have data: "data = run_old run" by auto
  from link_restores_marker[OF assms(2) run0] have marked: "restore_run_snapshot restore_run \<in> set (restores (system_sip sys))" .
  from assms(3)[unfolded link_delete_targets_def, rule_format, OF dpos]
  obtain deletion where
    "deletion \<in> set (deletions (system_sip sys))"
    and targets: "delete_position_targets (Delete_Snapshots_Contract.Await_publication
                                               run
                                               rewrite_map
                                               new_data)
                    \<subseteq> deletion_snapshots deletion" by auto
  moreover from assms(1) have "restores_not_deleted (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def exclusion_def)
  ultimately have not_target: "restore_run_snapshot restore_run \<notin> run_targets run"
    using marked targets by (auto simp: restores_not_deleted_def)
  from assms(1) have del_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from del_g dpos have ok: "delete_position_ok (delete_view (system_common sys))
      (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)"
    unfolding delete_guarantee_def by blast

  then have nd: "new_data
                 = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    by simp
  from row data not_target show "index \<in> data_indices new_data"
    by (auto simp: nd remove_snapshots_data_indices)
qed

end
