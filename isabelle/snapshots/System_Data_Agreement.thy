theory System_Data_Agreement
  imports "Elasticsearch_Snapshots.System_Generation_Safety"
begin

section \<open>The finalize of a snapshot already in the data reads data that lists its shard generations\<close>

text \<open>
  After a change of master the old master's finalize of a snapshot may have published the data for the snapshot
  while the entry stays (the old master was lost before the cluster-state update that removes it). The new
  master finalizes the entry again, reads that data and, finding the snapshot present, publishes it
  unchanged (@{const finalize_add_snapshot}). The model follows that run when the data lists the shard
  generations that the entry names (@{const results_listed}, a guard of @{const finalize_read_existing_data}). This
  theory shows that the guard always holds, so that it excludes no execution
  (@{text finalize_guard_implied}).

  The proof is an invariant of the reachable states about the data in play (@{text data_play}: every index blob,
  the writes in flight, and the data the finalize and the delete hold) and the entries
  (@{text data_agreement}):

  \<^item> @{text agree_created}: the data lists only snapshots that were created;
  \<^item> @{text agree_completed}: an entry whose snapshot some data in play lists is completed (data lists a
    snapshot only after its finalization, which needs a completed entry, and a snapshot name is created once);
  \<^item> @{text agree_listed}: the data lists for the shards of such an entry the generations the entry names. A
    finalize builds the data from the entry's own generations, and a finalize of an earlier entry leaves the
    shards of a later one alone (the next item); a delete starts only when no entry is writing to the repository
    (@{const executing_queued}), so a delete's data has no such entry with a generation;
  \<^item> @{text agree_ordered}: for an entry that data in play lists, no entry before it has finished a shard it has
    finished (@{text entries_ordered}). The two entries can share a finished shard while the later one is being
    finalized for the first time (the earlier one gets the later one's generation when the finalize commits).
    It is the assumption @{const takeover_allowed} that carries this across a change of master.
\<close>


section \<open>The order of the entries and the shards they have finished\<close>

text \<open>
  The shards of an entry that have a success, and the entry's snapshot: what the order of the entries
  depends on. The @{text signature_order} of two entries, an earlier and a later one, says (for the later
  entry's snapshot protected) that they have no success at a shard in common and (for the later entry's
  snapshot being finalized) that the earlier one's snapshot is not listed by any data in play.
\<close>

definition success_keys :: "snapshot_entry \<Rightarrow> shard_key set"
  where "success_keys entry =
    {key. \<exists>reported. shards entry key = Some (Shard_Snapshot_Status.Shard_success reported)}"

definition entry_signature :: "snapshot_entry \<Rightarrow> snapshot_id \<times> shard_key set"
  where "entry_signature entry = (snapshot entry, success_keys entry)"

definition signature_order ::
  "snapshot_id set \<Rightarrow> snapshot_id set \<Rightarrow> snapshot_id set \<Rightarrow>
    snapshot_id \<times> shard_key set \<Rightarrow> snapshot_id \<times> shard_key set \<Rightarrow> bool"
  where "signature_order protected finalizing listed earlier later =
    ((fst later \<in> protected \<longrightarrow> snd earlier \<inter> snd later = {})
     \<and> (fst later \<in> finalizing \<longrightarrow> fst earlier \<notin> listed))"

definition entries_ordered ::
  "snapshot_id set \<Rightarrow> snapshot_id set \<Rightarrow> snapshot_id set \<Rightarrow> sip_state \<Rightarrow> bool"
  where "entries_ordered protected finalizing listed state =
    sorted_wrt (signature_order protected finalizing listed) (map entry_signature (entries state))"

lemma success_keys_update [simp]:
  "success_keys (entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_Snapshot_Status.Shard_success reported)\<rparr>)
   = insert key (success_keys entry)"
  by (auto simp: success_keys_def)

lemma hand_over_signature:
  "map entry_signature (hand_over_shard key shard_gen entries_list) = map entry_signature entries_list"
  by (induction entries_list) (auto simp: entry_signature_def success_keys_def)

lemma rebase_signature:
  "map entry_signature (rebase_entries old new entries_list) = map entry_signature entries_list"
  by (induction entries_list) (auto simp: rebase_entries_def entry_signature_def success_keys_def)

lemma rewrite_success_keys: "success_keys (rewrite_generations finished entry) = success_keys entry"
proof (rule set_eqI)
  fix key
  show "key \<in> success_keys (rewrite_generations finished entry) \<longleftrightarrow> key \<in> success_keys entry"
  proof (cases "shards finished key")
    case None
    then show ?thesis by (simp add: success_keys_def rewrite_generations_def)
  next
    case (Some finished_status)
    note finished = this
    show ?thesis
    proof (cases "shards entry key")
      case None
      with finished show ?thesis
        by (cases finished_status) (simp_all add: success_keys_def rewrite_generations_def)
    next
      case (Some entry_status)
      note entry = this
      from finished entry show ?thesis
        by (cases finished_status; cases entry_status)
           (simp_all add: success_keys_def rewrite_generations_def)
    qed
  qed
qed

lemma rewrite_snapshot [simp]: "snapshot (rewrite_generations finished entry) = snapshot entry"
  by (simp add: rewrite_generations_def)

lemma rewrite_signature:
  "map entry_signature (map (rewrite_generations finished) entries_list) = map entry_signature entries_list"
  by (induction entries_list) (simp_all add: entry_signature_def rewrite_success_keys)

lemma rewrite_signature_comp [simp]:
  "map (entry_signature \<circ> rewrite_generations finished) entries_list = map entry_signature entries_list"
  by (induction entries_list) (simp_all add: entry_signature_def rewrite_success_keys)

lemma start_queued_signature:
  "map entry_signature (start_queued_shards start_gen started entries_list) = map entry_signature entries_list"
proof (induction entries_list arbitrary: started)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  have "success_keys (head\<lparr>shards := \<lambda>key. if key \<in> {key. shards head key = Some Shard_Snapshot_Status.Shard_queued
                                                     \<and> key \<notin> started}
                                          then Some (Shard_Snapshot_Status.Shard_init (start_gen key))
                                          else shards head key\<rparr>) = success_keys head"
    by (auto simp: success_keys_def split: if_splits)
  with Cons show ?case by (simp add: Let_def entry_signature_def)
qed

lemma abort_success_keys: "success_keys (abort_entry entry) = success_keys entry"
  by (auto simp: success_keys_def abort_entry_def abort_status_def split: if_splits)

lemma abort_signature_member:
  assumes "entry \<in> set (abort_entries targets entries_list)"
  shows "\<exists>original \<in> set entries_list. entry_signature entry = entry_signature original"
  using abort_entries_member[OF assms] by (auto simp: entry_signature_def abort_success_keys)

lemma abort_sorted:
  assumes "sorted_wrt order (map entry_signature entries_list)"
  shows "sorted_wrt order (map entry_signature (abort_entries targets entries_list))"
  using assms
proof (induction entries_list)
  case Nil
  then show ?case by (simp add: abort_entries_def)
next
  case (Cons head rest)
  have unfold: "abort_entries targets (head # rest) =
        (if snapshot head \<in> targets then (if abort_removes head then [] else [abort_entry head]) else [head])
        @ abort_entries targets rest"
    by (simp add: abort_entries_def)
  from Cons.prems have head_rest: "\<forall>original \<in> set rest. order (entry_signature head) (entry_signature original)"
    and rest_sorted: "sorted_wrt order (map entry_signature rest)" by simp_all
  from Cons.IH[OF rest_sorted] have IH: "sorted_wrt order (map entry_signature (abort_entries targets rest))" .
  have cross: "\<forall>later \<in> set (abort_entries targets rest).
                 order (entry_signature head) (entry_signature later)"
  proof
    fix later
    assume "later \<in> set (abort_entries targets rest)"
    from abort_signature_member[OF this] obtain original where
      "original \<in> set rest" "entry_signature later = entry_signature original" by blast
    with head_rest show "order (entry_signature head) (entry_signature later)" by simp
  qed
  show ?case
  proof (cases "snapshot head \<in> targets \<and> abort_removes head")
    case True
    then show ?thesis using unfold IH by simp
  next
    case False
    have sig: "entry_signature (abort_entry head) = entry_signature head"
      by (simp add: entry_signature_def abort_success_keys)
    from False IH cross sig show ?thesis
      using unfold by (auto simp: sorted_wrt_append)
  qed
qed

lemma queueing_later_not_success:
  assumes "queueing state"
    and "entries state = before @ entry # after"
    and "shards entry key = Some (Shard_Snapshot_Status.Shard_init previous)"
    and "later \<in> set after"
  shows "key \<notin> success_keys later"
proof
  assume "key \<in> success_keys later"
  then obtain reported where later_status:
    "shards later key = Some (Shard_Snapshot_Status.Shard_success reported)"
    by (auto simp: success_keys_def)
  from queueing_sorted[OF assms(1), of key] assms(2,3)
  have "sorted_wrt chain_before (chain key before @ Shard_Snapshot_Status.Shard_init previous # chain key after)"
    by (simp add: chain_append)
  then have all_queued: "\<forall>status \<in> set (chain key after).
               chain_before (Shard_Snapshot_Status.Shard_init previous) status"
    by (simp add: sorted_wrt_append)
  have member: "Shard_Snapshot_Status.Shard_success reported \<in> set (chain key after)"
    using assms(4) later_status by (auto simp: chain_members)
  from all_queued member have "chain_before (Shard_Snapshot_Status.Shard_init previous)
                                 (Shard_Snapshot_Status.Shard_success reported)" by blast
  then show False by (simp add: chain_before_def)
qed

lemma success_keys_other_status:
  assumes "shards entry key = Some old" and "\<forall>reported. old \<noteq> Shard_Snapshot_Status.Shard_success reported"
    and "\<forall>reported. new \<noteq> Shard_Snapshot_Status.Shard_success reported"
  shows "success_keys (entry\<lparr>shards := (shards entry)(key \<mapsto> new)\<rparr>) = success_keys entry"
  using assms by (auto simp: success_keys_def)

lemma initial_status_not_success:
  "initial_shard_status state key \<noteq> Shard_Snapshot_Status.Shard_success reported"
  by (simp add: initial_shard_status_def)

lemma entries_ordered_step:
  assumes step: "sip_step state event state'"
    and queueing: "queueing state"
    and ordered: "entries_ordered protected finalizing listed state"
    and completed: "\<forall>entry \<in> set (entries state). snapshot entry \<in> protected \<union> finalizing \<longrightarrow> completed entry"
    and present: "finalizing \<subseteq> snapshot ` set (entries state)"
  shows "entries_ordered protected finalizing listed state'"
proof -
  have keep: "entries state' = entries state \<Longrightarrow> ?thesis"
    using ordered by (simp add: entries_ordered_def)
  from ordered have sorted: "sorted_wrt (signature_order protected finalizing listed)
                                  (map entry_signature (entries state))"
    by (simp add: entries_ordered_def)
  from step show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id source keys)
    let ?new = "\<lparr>
      snapshot            = snapshot_id,
      shards              = \<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None,
      repository_state_id = safe_generation state,
      aborted             = False,
      clone_source        = source
    \<rparr>"
    have new_keys: "success_keys ?new = {}"
      by (auto simp: success_keys_def initial_status_not_success split: if_splits)
    have fresh: "snapshot_id \<notin> snapshot ` set (entries state)"
      using create_snapshot by auto
    have "\<forall>earlier \<in> set (map entry_signature (entries state)).
            signature_order protected finalizing listed earlier (entry_signature ?new)"
      using new_keys fresh present
      by (auto simp: signature_order_def entry_signature_def subset_iff)
    with sorted create_snapshot show ?thesis
      by (auto simp: entries_ordered_def sorted_wrt_append)
  next
    case (update_shard_snapshot_status snapshot_id index shard reported before entry after previous)
    let ?updated = "entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success reported)\<rparr>"
    from update_shard_snapshot_status have init: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)"
      by simp
    have not_completed: "\<not> completed entry"
      using init completed_not_init by blast
    with completed update_shard_snapshot_status have entry_unprotected:
      "snapshot entry \<notin> protected \<union> finalizing" by auto
    from sorted update_shard_snapshot_status
    have parts: "sorted_wrt (signature_order protected finalizing listed) (map entry_signature before)"
      "sorted_wrt (signature_order protected finalizing listed) (map entry_signature after)"
      "\<forall>earlier \<in> set before. \<forall>later \<in> set after.
         signature_order
             protected
             finalizing
             listed
             (entry_signature earlier)
             (entry_signature later)"
      "\<forall>later \<in> set after.
         signature_order protected finalizing listed (entry_signature entry) (entry_signature later)"
      "\<forall>earlier \<in> set before.
         signature_order
             protected
             finalizing
             listed
             (entry_signature earlier)
             (entry_signature entry)"
      by (auto simp: sorted_wrt_append)
    from update_shard_snapshot_status have ent: "entries state = before @ entry # after" by simp
    have later_keys: "\<forall>later \<in> set after. (index, shard) \<notin> success_keys later"
      using queueing_later_not_success[OF queueing ent init] by blast
    have updated_before: "\<forall>earlier \<in> set before.
            signature_order
                protected
                finalizing
                listed
                (entry_signature earlier)
                (entry_signature ?updated)"
      using parts(5) entry_unprotected by (auto simp: signature_order_def entry_signature_def)
    have updated_after: "\<forall>later \<in> set after.
            signature_order
                protected
                finalizing
                listed
                (entry_signature ?updated)
                (entry_signature later)"
    proof
      fix later
      assume "later \<in> set after"
      with parts(4) later_keys show "signature_order
                                         protected
                                         finalizing
                                         listed
                                         (entry_signature ?updated)
                                         (entry_signature later)"
        by (auto simp: signature_order_def entry_signature_def)
    qed
    from update_shard_snapshot_status show ?thesis
      using parts(1,2,3) updated_before updated_after
      by (auto simp: entries_ordered_def sorted_wrt_append hand_over_signature)
  next
    case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
    from update_shard_snapshot_failed have init: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)"
      by simp
    from success_keys_other_status[OF init] have same: "success_keys (entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_failed)\<rparr>) = success_keys entry"
      by simp
    from update_shard_snapshot_failed sorted same show ?thesis
      by (simp add: entries_ordered_def entry_signature_def hand_over_signature)
  next
    case (mark_shard_missing before entry after index shard)
    from success_keys_other_status[of entry "(index, shard)" Shard_Snapshot_Status.Shard_queued Shard_Snapshot_Status.Shard_missing] mark_shard_missing
    have same: "success_keys (entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_missing)\<rparr>) = success_keys entry"
      by simp
    from mark_shard_missing sorted same show ?thesis
      by (simp add: entries_ordered_def entry_signature_def)
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    from abort_sorted[OF sorted] delete_snapshots_add_to_waiting
    show ?thesis
      by (simp add: entries_ordered_def)
  next
    case (delete_snapshots_new_entry targets)
    from abort_sorted[OF sorted] delete_snapshots_new_entry
    show ?thesis
      by (simp add: entries_ordered_def)
  next
    case (delete_snapshots_aborted_only targets)
    from abort_sorted[OF sorted] delete_snapshots_aborted_only
    show ?thesis
      by (simp add: entries_ordered_def)
  next
    case (finalize_snapshot_done snapshot_id new_generation before entry after)
    from sorted finalize_snapshot_done have "sorted_wrt (signature_order protected finalizing listed)
          (map entry_signature before @ map entry_signature after)"
      by (auto simp: sorted_wrt_append)
    with finalize_snapshot_done show ?thesis
      by (simp add: entries_ordered_def finalize_snapshot_state_def Let_def rebase_signature rewrite_signature)
  next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    from sorted finalize_snapshot_failed have "sorted_wrt (signature_order
                                                               protected
                                                               finalizing
                                                               listed)
          (map entry_signature before @ map entry_signature after)"
      by (auto simp: sorted_wrt_append)
    with finalize_snapshot_failed show ?thesis
      by (simp add: entries_ordered_def finalize_snapshot_state_def Let_def rebase_signature rewrite_signature)
  next
    case (publish_delete_snapshots new_generation new_shard_generations)
    with sorted show ?thesis
      by (simp add: entries_ordered_def publish_delete_state_def Let_def rebase_signature)
  next
    case (finish_delete_snapshots new_generation before deletion after)
    with sorted show ?thesis
      by (simp add: entries_ordered_def finish_delete_state_def Let_def start_queued_signature)
  next
    case (finish_delete_failed expected before deletion after)
    with sorted show ?thesis
      by (simp add: entries_ordered_def fail_delete_state_def Let_def start_queued_signature)
  next
    case (resolve_safe_generation new_generation)
    with sorted show ?thesis by (simp add: entries_ordered_def rebase_signature)
  qed (use keep in auto)
qed


section \<open>The data in play\<close>

definition finalize_position_data :: "finalize_position \<Rightarrow> repository_data set"
  where "finalize_position_data position =
    (case position of
       Read_existing_data snapshot_id results expected \<Rightarrow> {}
     | Write_snapshot_metadata snapshot_id results expected existing metas outstanding \<Rightarrow> {existing}
     | Finalizer_Contract.Await_publication snapshot_id expected existing new_data \<Rightarrow> {existing, new_data}
     | Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list \<Rightarrow> {})"

definition delete_position_data :: "delete_position \<Rightarrow> repository_data set"
  where "delete_position_data position =
    (case position of
       List_root_blobs targets expected \<Rightarrow> {}
     | Read_old_data targets expected root_blobs \<Rightarrow> {}
     | List_index_containers targets expected root_blobs old \<Rightarrow> {old}
     | Rewrite_shards run rewrite_map \<Rightarrow> {run_old run}
     | Delete_Snapshots_Contract.Await_publication run rewrite_map new_data \<Rightarrow> {run_old run, new_data}
     | Report_deleted run rewrite_map new_data published removals \<Rightarrow> {}
     | Emit_removal_list run rewrite_map new_data published removals \<Rightarrow> {})"

definition data_play :: "system \<Rightarrow> repository_data set"
  where "data_play sys =
    {data. \<exists>root_generation. repository_data_at (system_store (system_common sys)) root_generation = Some data}
    \<union> {data. \<exists>root_generation. (root_generation, data) \<in> root_inflight (system_root sys)}
    \<union> (case system_finalize sys of None \<Rightarrow> {} | Some position \<Rightarrow> finalize_position_data position)
    \<union> (case system_delete sys of None \<Rightarrow> {} | Some position \<Rightarrow> delete_position_data position)"

definition listed_snapshots :: "system \<Rightarrow> snapshot_id set"
  where "listed_snapshots sys = (\<Union>data \<in> data_play sys. snapshots data)"

lemma landed_data_old:
  assumes "system_guarantee sys" and "link_root_data sys" and "system_step participants sys sys'"
    and "data \<in> data_play sys'"
    and "data \<notin> (case system_finalize sys' of None \<Rightarrow> {} | Some position \<Rightarrow> finalize_position_data position)
                \<union> (case system_delete sys' of None \<Rightarrow> {} | Some position \<Rightarrow> delete_position_data position)"
  shows "data \<in> data_play sys"
proof -
  from assms(4,5) have "(\<exists>root_generation. repository_data_at (system_store (system_common sys')) root_generation = Some data)
                        \<or> (\<exists>root_generation. (root_generation, data) \<in> root_inflight (system_root sys'))"
    by (auto simp: data_play_def)
  then show ?thesis
  proof
    assume "\<exists>root_generation. repository_data_at (system_store (system_common sys')) root_generation = Some data"
    then obtain root_generation where at: "repository_data_at (system_store (system_common sys')) root_generation = Some data" by blast
    show ?thesis
    proof (cases "root_generation = empty_repo_gen")
      case True
      with at have "repository_data_at (system_store (system_common sys)) root_generation = Some data"
        by (simp add: repository_data_at_def)
      then show ?thesis by (auto simp: data_play_def)
    next
      case False
      with at obtain blob_data where blob': "system_store (system_common sys') (Index_generation_blob root_generation)
                                               = Some (Repository_data_blob blob_data)" and same: "data = blob_data"
        by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
      show ?thesis
      proof (cases "system_store (system_common sys) (Index_generation_blob root_generation)")
        case (Some content)
        from system_step_store(1)[OF assms(1,3)] Some blob'
        have "system_store (system_common sys) (Index_generation_blob root_generation)
              = Some (Repository_data_blob blob_data)" by auto
        with False same show ?thesis
          by (auto simp: data_play_def repository_data_at_def)
      next
        case None
        from system_step_root_blob_written[OF assms(1,3) None blob']
        show ?thesis
        proof (elim disjE)
          assume "\<exists>operation data'. root_operation (system_root sys) = Some operation
                                    \<and> root_write_data operation = Some data'
                                    \<and> Repository_data_blob blob_data = Repository_data_blob data'"
          then obtain operation data' where operation: "root_operation (system_root sys) = Some operation"
            and written: "root_write_data operation = Some data'" and "blob_data = data'" by auto
          from assms(2)[unfolded link_root_data_def, rule_format, OF operation written] same \<open>blob_data = data'\<close>
          show ?thesis by (auto simp: data_play_def finalize_position_data_def delete_position_data_def)
        next
          assume "\<exists>data'. Repository_data_blob blob_data = Repository_data_blob data'
                          \<and> repository_data_at (system_store (system_common sys))
                               (generation (system_metadata (system_common sys))) = Some data'"
          with same show ?thesis by (auto simp: data_play_def)
        next
          assume "\<exists>data'. Repository_data_blob blob_data = Repository_data_blob data'
                          \<and> (root_generation, data') \<in> root_inflight (system_root sys)"
          with same show ?thesis by (auto simp: data_play_def)
        qed
      qed
    qed
  next
    assume "\<exists>root_generation. (root_generation, data) \<in> root_inflight (system_root sys')"
    then obtain root_generation where flight': "(root_generation, data) \<in> root_inflight (system_root sys')" by blast
    from system_step_inflight[OF assms(1,3) flight']
    show ?thesis
    proof (elim disjE)
      assume "(root_generation, data) \<in> root_inflight (system_root sys)"
      then show ?thesis by (auto simp: data_play_def)
    next
      assume "\<exists>operation. root_operation (system_root sys) = Some operation
                          \<and> root_write_data operation = Some data"
      then obtain operation where operation: "root_operation (system_root sys) = Some operation"
        and written: "root_write_data operation = Some data" by blast
      from assms(2)[unfolded link_root_data_def, rule_format, OF operation written]
      show ?thesis by (auto simp: data_play_def finalize_position_data_def delete_position_data_def)
    next
      assume "repository_data_at (system_store (system_common sys))
                 (generation (system_metadata (system_common sys))) = Some data"
      then show ?thesis by (auto simp: data_play_def)
    qed
  qed
qed


definition finalize_local_data :: "finalize_local \<Rightarrow> repository_data set"
  where "finalize_local_data local = (case local of None \<Rightarrow> {} | Some position \<Rightarrow> finalize_position_data position)"

definition delete_local_data :: "delete_local \<Rightarrow> repository_data set"
  where "delete_local_data local = (case local of None \<Rightarrow> {} | Some position \<Rightarrow> delete_position_data position)"

lemma finalizer_step_data:
  assumes "finalizer_step local shared event local' shared'" and "data \<in> finalize_local_data local'"
  shows "data \<in> finalize_local_data local
         \<or> (\<exists>expected. repository_data_at (finalize_store shared) expected = Some data)
         \<or> (\<exists>snapshot_id results expected existing metas.
               local = Some (Write_snapshot_metadata snapshot_id results expected existing metas {})
               \<and> local' = Some (Finalizer_Contract.Await_publication
                                    snapshot_id
                                    expected
                                    existing
                                    data)
               \<and> data = finalize_add_snapshot snapshot_id results metas existing)"
proof (cases "finalize_read_existing_data local shared local' shared'")
  case True
  from finalize_read_existing_data_at[OF True] assms(2)
  show ?thesis
    by (auto simp: finalize_local_data_def finalize_position_data_def)
next
  case False
  from finalizer_step_shape[OF assms(1)] show ?thesis
  proof (elim disjE)
    assume "local = None
            \<and> (\<exists>snapshot expected results.
 event = Some (Finalize_requested (Finalize_start snapshot expected results))
 \<and> local' = Some (Read_existing_data snapshot results expected))"
    with assms(2) show ?thesis by (auto simp: finalize_local_data_def finalize_position_data_def)
  next
    assume "event = None
            \<and> (\<exists>snapshot results expected existing metas outstanding.
 local = Some (Read_existing_data snapshot results expected)
 \<and> local' = Some (Write_snapshot_metadata snapshot results expected existing metas outstanding))"
    with assms(1) False show ?thesis
      unfolding finalizer_step_def finalize_write_metadata_blob_def finalize_start_def
        finalize_send_write_index_gen_def finalize_receive_published_def finalize_emit_cleanup_list_def
      by auto
  next
    assume "event = None
            \<and> (\<exists>snapshot results expected existing metas outstanding outstanding'.
 local = Some (Write_snapshot_metadata snapshot results expected existing metas outstanding)
 \<and> local' = Some (Write_snapshot_metadata snapshot results expected existing metas outstanding'))"
    with assms(2) show ?thesis by (auto simp: finalize_local_data_def finalize_position_data_def)
  next
    assume "\<exists>snapshot results expected existing metas new_data.
              local = Some (Write_snapshot_metadata snapshot results expected existing metas {})
              \<and> event = Some (Root_write_sent (Write_index_gen new_data expected))
              \<and> new_data = finalize_add_snapshot snapshot results metas existing
              \<and> local' = Some (Finalizer_Contract.Await_publication
                                   snapshot
                                   expected
                                   existing
                                   new_data)"
    with assms(2) show ?thesis by (auto simp: finalize_local_data_def finalize_position_data_def)
  next
    assume "\<exists>snapshot expected existing new_data published.
              local = Some (Finalizer_Contract.Await_publication snapshot expected existing new_data)
              \<and> event = Some (Root_published (Published published))
              \<and> expected < published
              \<and> empty_repo_gen < published
              \<and> finalize_store shared (Index_generation_blob published) = Some (Repository_data_blob new_data)
              \<and> local' = Some (Emit_cleanup_list
                                   snapshot
                                   expected
                                   existing
                                   new_data
                                   published
                                   (cleanup_old_metadata_blobs expected published existing new_data))"
    with assms(2) show ?thesis by (auto simp: finalize_local_data_def finalize_position_data_def)
  next
    assume "\<exists>snapshot expected existing new_data published cleanup_list.
              local = Some (Emit_cleanup_list
                                snapshot
                                expected
                                existing
                                new_data
                                published
                                cleanup_list)
              \<and> event = Some (Cleanup_emitted (Cleanup_list cleanup_list))
              \<and> local' = None"
    with assms(2) show ?thesis by (auto simp: finalize_local_data_def finalize_position_data_def)
  qed
qed


lemma delete_step_data:
  assumes "delete_step local shared event local' shared'" and "data \<in> delete_local_data local'"
  shows "data \<in> delete_local_data local
         \<or> (\<exists>expected. repository_data_at (delete_store shared) expected = Some data)
         \<or> (\<exists>run rewrite_map.
               local = Some (Rewrite_shards run rewrite_map)
               \<and> local' = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map data)
               \<and> data
                 = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run))"
  using assms(1) unfolding delete_step_def
proof (elim disjE)
  assume "event = None
          \<and> (delete_list_root_blobs local shared local' shared'
             \<or> delete_read_old_data local shared local' shared'
             \<or> delete_list_index_containers local shared local' shared'
             \<or> (\<exists>key. delete_list_shard key local shared local' shared'
                      \<or> delete_read_shard_generation key local shared local' shared'
                      \<or> delete_write_shard_generation key local shared local' shared'))"
  then have h: "delete_list_root_blobs local shared local' shared'
                \<or> delete_read_old_data local shared local' shared'
                \<or> delete_list_index_containers local shared local' shared'
                \<or> (\<exists>key. delete_list_shard key local shared local' shared'
                         \<or> delete_read_shard_generation key local shared local' shared'
                         \<or> delete_write_shard_generation key local shared local' shared')" by blast
  show ?thesis using h
  proof (elim disjE)
    assume "delete_list_root_blobs local shared local' shared'"
    with assms(2) show ?thesis
      by (auto simp: delete_list_root_blobs_def delete_local_data_def delete_position_data_def)
  next
    assume "delete_read_old_data local shared local' shared'"
    from delete_read_old_data_at[OF this] assms(2)
    show ?thesis
      by (auto simp: delete_local_data_def delete_position_data_def)
  next
    assume "delete_list_index_containers local shared local' shared'"
    with assms(2) show ?thesis
      by (auto simp: delete_list_index_containers_def delete_local_data_def delete_position_data_def)
  next
    assume "\<exists>key. delete_list_shard key local shared local' shared'
                  \<or> delete_read_shard_generation key local shared local' shared'
                  \<or> delete_write_shard_generation key local shared local' shared'"
    then obtain key where "delete_list_shard key local shared local' shared'
                           \<or> delete_read_shard_generation key local shared local' shared'
                           \<or> delete_write_shard_generation key local shared local' shared'" by blast
    with assms(2) show ?thesis
      by (auto simp: delete_list_shard_def delete_read_shard_generation_def delete_write_shard_generation_def
          delete_local_data_def delete_position_data_def Let_def split: if_splits option.splits
          shard_generation.splits)
  qed
next
  assume "\<exists>targets expected. event = Some (Delete_requested (Delete_start targets expected))
                             \<and> delete_start targets expected local shared local' shared'"
  with assms(2) show ?thesis by (auto simp: delete_start_def delete_local_data_def delete_position_data_def)
next
  assume "\<exists>new_data expected. event = Some (Delete_write_sent (Write_index_gen new_data expected))
                              \<and> delete_send_write_index_gen
                                    new_data
                                    expected
                                    local
                                    shared
                                    local'
                                    shared'"
  with assms(2) show ?thesis
    by (auto simp: delete_send_write_index_gen_def delete_local_data_def delete_position_data_def)
next
  assume "\<exists>new_generation preserved. event = Some (Delete_published (Published new_generation) preserved)
                                     \<and> delete_receive_published
                                           new_generation
                                           preserved
                                           local
                                           shared
                                           local'
                                           shared'"
  with assms(2) show ?thesis
    by (auto simp: delete_receive_published_def delete_local_data_def delete_position_data_def)
next
  assume "\<exists>new_generation shard_gens. event = Some (Delete_reported (Delete_done new_generation shard_gens))
                                      \<and> delete_report_done
                                            new_generation
                                            shard_gens
                                            local
                                            shared
                                            local'
                                            shared'"
  with assms(2) show ?thesis
    by (auto simp: delete_report_done_def delete_local_data_def delete_position_data_def)
next
  assume "\<exists>blobs containers. event = Some (Removal_emitted (Delete_cleanup_list blobs containers))
                             \<and> delete_emit_removal_list blobs containers local shared local' shared'"
  with assms(2) show ?thesis
    by (auto simp: delete_emit_removal_list_def delete_local_data_def delete_position_data_def)
qed


lemma data_play_cases:
  assumes "system_guarantee sys" and "link_root_data sys" and "system_step participants sys sys'"
    and "data \<in> data_play sys'"
  shows "data \<in> data_play sys
         \<or> (\<exists>snapshot_id results expected existing metas.
               system_finalize sys = Some (Write_snapshot_metadata
                                               snapshot_id
                                               results
                                               expected
                                               existing
                                               metas
                                               {})
               \<and> system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                                  snapshot_id
                                                  expected
                                                  existing
                                                  data)
               \<and> data = finalize_add_snapshot snapshot_id results metas existing)
         \<or> (\<exists>run rewrite_map.
               system_delete sys = Some (Rewrite_shards run rewrite_map)
               \<and> system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                run
                                                rewrite_map
                                                data)
               \<and> data
                 = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run))"
proof (cases "data \<in> finalize_local_data (system_finalize sys')
              \<or> data \<in> delete_local_data (system_delete sys')")
  case False
  from landed_data_old[OF assms(1,2,3,4)] False show ?thesis
    by (auto simp: finalize_local_data_def delete_local_data_def)
next
  case True
  then show ?thesis
  proof
    assume fin': "data \<in> finalize_local_data (system_finalize sys')"
    from system_step_finalizer[OF assms(3)] show ?thesis
    proof (elim disjE)
      assume "system_finalize sys' = system_finalize sys"
      with fin' show ?thesis by (auto simp: data_play_def finalize_local_data_def)
    next
      assume "\<exists>event shared'.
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
                                                                 \<and> request_results = entry_shard_results entry))"
      then obtain event shared' where step: "finalizer_step
                                                 (system_finalize sys)
                                                 (finalize_view (system_common sys))
                                                 event
                                                 (system_finalize sys')
                                                 shared'" by blast
      from finalizer_step_data[OF step fin'] show ?thesis
        by (auto simp: data_play_def finalize_local_data_def finalize_view_def)
    next
      assume "system_finalize sys' = None"
      with fin' show ?thesis by (simp add: finalize_local_data_def)
    qed
  next
    assume del': "data \<in> delete_local_data (system_delete sys')"
    from system_step_deleter[OF assms(3)] show ?thesis
    proof (elim disjE)
      assume "system_delete sys' = system_delete sys"
      with del' show ?thesis by (auto simp: data_play_def delete_local_data_def)
    next
      assume "\<exists>event shared'. delete_step
                                  (system_delete sys)
                                  (delete_view (system_common sys))
                                  event
                                  (system_delete sys')
                                  shared'"
      then obtain event shared' where step: "delete_step
                                                 (system_delete sys)
                                                 (delete_view (system_common sys))
                                                 event
                                                 (system_delete sys')
                                                 shared'" by blast
      from delete_step_data[OF step del'] show ?thesis
        by (auto simp: data_play_def delete_local_data_def delete_view_def)
    next
      assume "system_delete sys' = None"
      with del' show ?thesis by (simp add: delete_local_data_def)
    qed
  qed
qed


section \<open>What a step leaves of an entry\<close>

text \<open>
  An entry after a step is an entry before it that has the same snapshot and, when it was completed, the same
  shards (a completed entry has nothing queued or started, so no rule changes it, except that the commit
  of a finalization rewrites the generations of the entries before the finalized one).
\<close>

definition entry_follows :: "snapshot_entry \<Rightarrow> snapshot_entry \<Rightarrow> bool"
  where "entry_follows entry entry' =
    (snapshot entry' = snapshot entry \<and> (completed entry \<longrightarrow> shards entry' = shards entry))"

lemma entry_follows_refl [simp]: "entry_follows entry entry"
  by (simp add: entry_follows_def)

lemma hand_over_follows:
  assumes "entry' \<in> set (hand_over_shard key shard_gen entries_list)"
  shows "\<exists>entry \<in> set entries_list. entry_follows entry entry'"
  using assms
proof (induction entries_list)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  show ?case
  proof (cases "shards head key = Some Shard_Snapshot_Status.Shard_queued")
    case True
    with Cons.prems have "entry' = head\<lparr>shards := (shards head)(key \<mapsto> Shard_Snapshot_Status.Shard_init shard_gen)\<rparr>
                          \<or> entry' \<in> set rest" by auto
    then show ?thesis
    proof
      assume "entry' = head\<lparr>shards := (shards head)(key \<mapsto> Shard_Snapshot_Status.Shard_init shard_gen)\<rparr>"
      with True show ?thesis
        by (auto simp: entry_follows_def intro!: bexI[of _ head] dest: completed_not_queued)
    next
      assume "entry' \<in> set rest"
      then show ?thesis using Cons.prems True by (auto simp: entry_follows_def dest: Cons.IH)
    qed
  next
    case False
    with Cons.prems have "entry' = head \<or> entry' \<in> set (hand_over_shard key shard_gen rest)" by auto
    then show ?thesis using Cons.IH by auto
  qed
qed

lemma start_queued_follows:
  assumes "entry' \<in> set (start_queued_shards start_gen started entries_list)"
  shows "\<exists>entry \<in> set entries_list. entry_follows entry entry'"
  using assms
proof (induction entries_list arbitrary: started)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  let ?newly = "{key. shards head key = Some Shard_Snapshot_Status.Shard_queued \<and> key \<notin> started}"
  from Cons.prems have "entry' = head\<lparr>shards := \<lambda>key. if key \<in> ?newly
                                                          then Some (Shard_Snapshot_Status.Shard_init (start_gen key))
                                                          else shards head key\<rparr>
                        \<or> entry' \<in> set (start_queued_shards start_gen (started \<union> ?newly) rest)"
    by (auto simp: Let_def)
  then show ?case
  proof
    assume entry': "entry' = head\<lparr>shards := \<lambda>key. if key \<in> ?newly
                                                    then Some (Shard_Snapshot_Status.Shard_init (start_gen key))
                                                    else shards head key\<rparr>"
    have "completed head \<Longrightarrow> ?newly = {}" by (auto dest: completed_not_queued)
    with entry' show ?thesis
      by (auto simp: entry_follows_def intro!: bexI[of _ head])
  next
    assume "entry' \<in> set (start_queued_shards start_gen (started \<union> ?newly) rest)"
    from Cons.IH[OF this] show ?thesis by auto
  qed
qed

lemma rebase_follows:
  assumes "entry' \<in> set (rebase_entries old new entries_list)"
  shows "\<exists>entry \<in> set entries_list. entry_follows entry entry'"
  using assms by (auto simp: rebase_entries_def entry_follows_def split: if_splits)

lemma abort_follows:
  assumes "entry' \<in> set (abort_entries targets entries_list)"
  shows "\<exists>entry \<in> set entries_list. entry_follows entry entry'"
proof -
  from abort_entries_member[OF assms] obtain original where "original \<in> set entries_list"
    and "entry' = original \<or> entry' = abort_entry original" by blast
  then show ?thesis
    by (auto simp: entry_follows_def abort_entry_def intro!: bexI[of _ original])
qed

lemma sip_step_follows:
  assumes "sip_step state event state'" and "entry' \<in> set (entries state')"
  shows "(\<exists>entry \<in> set (entries state). entry_follows entry entry')
         \<or> (\<exists>before finished after expected entry.
               entries state = before @ finished # after
               \<and> write_task state = Write_finalizing (snapshot finished) expected
               \<and> entry \<in> set before
               \<and> snapshot entry' = snapshot entry)
         \<or> (\<exists>snapshot_id source keys. event = Some (Create_snapshot snapshot_id source keys)
                                      \<and> snapshot entry' = snapshot_id)"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id source keys)
  with assms(2) show ?thesis by (auto split: if_splits intro: bexI[of _ entry'])
next
  case (update_shard_snapshot_status snapshot_id index shard reported before entry after previous)
  with assms(2) have "entry' \<in> set before
                      \<or> entry' \<in> set (hand_over_shard (index, shard) reported after)
                      \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success reported)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with update_shard_snapshot_status show ?thesis by (auto intro: bexI[of _ entry'])
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) reported after)"
    from hand_over_follows[OF this] update_shard_snapshot_status
    show ?thesis by (auto intro: bexI[of _ entry'])
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success reported)\<rparr>"
    with update_shard_snapshot_status show ?thesis
      by (auto simp: entry_follows_def dest: completed_not_init intro!: bexI[of _ entry])
  qed
next
  case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
  with assms(2) have "entry' \<in> set before
                      \<or> entry' \<in> set (hand_over_shard (index, shard) previous after)
                      \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_failed)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with update_shard_snapshot_failed show ?thesis by (auto intro: bexI[of _ entry'])
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) previous after)"
    from hand_over_follows[OF this] update_shard_snapshot_failed
    show ?thesis by (auto intro: bexI[of _ entry'])
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_failed)\<rparr>"
    with update_shard_snapshot_failed show ?thesis
      by (auto simp: entry_follows_def dest: completed_not_init intro!: bexI[of _ entry])
  qed
next
  case (mark_shard_missing before entry after index shard)
  with assms(2) have "entry' \<in> set before
                      \<or> entry' \<in> set after
                      \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_missing)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with mark_shard_missing show ?thesis by (auto intro: bexI[of _ entry'])
  next
    assume "entry' \<in> set after"
    with mark_shard_missing show ?thesis by (auto intro: bexI[of _ entry'])
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_missing)\<rparr>"
    with mark_shard_missing show ?thesis
      by (auto simp: entry_follows_def dest: completed_not_queued intro!: bexI[of _ entry])
  qed
next
  case (delete_snapshots_add_to_waiting targets before deletion after)
  with assms(2) show ?thesis using abort_follows by auto
next
  case (delete_snapshots_new_entry targets)
  with assms(2) show ?thesis using abort_follows by auto
next
  case (delete_snapshots_aborted_only targets)
  with assms(2) show ?thesis using abort_follows by auto
next
  case (finalize_snapshot_done snapshot_id new_generation before finished after)
  with assms(2) have "entry' \<in> set (rebase_entries
                                        (safe_generation state)
                                        new_generation
                                        (map (rewrite_generations finished) before @ after))"
    by (simp add: finalize_snapshot_state_def Let_def)
  from rebase_follows[OF this] obtain mid where
    mid: "mid \<in> set (map (rewrite_generations finished) before @ after)" "entry_follows mid entry'" by blast
  from mid(1) have "(\<exists>old \<in> set before. mid = rewrite_generations finished old) \<or> mid \<in> set after" by auto
  then show ?thesis
  proof
    assume "\<exists>old \<in> set before. mid = rewrite_generations finished old"
    then obtain old where "old \<in> set before" "mid = rewrite_generations finished old" by blast
    with mid(2) finalize_snapshot_done obtain expected where
      wt: "write_task state = Write_finalizing (snapshot finished) expected" "entries state = before @ finished # after"
      "snapshot entry' = snapshot old"
      by (auto simp: entry_follows_def)
    from \<open>old \<in> set before\<close> wt show ?thesis
      by (intro disjI2 disjI1 exI[of _ before] exI[of _ finished] exI[of _ after] exI[of _ expected] exI[of _ old]) auto
  next
    assume "mid \<in> set after"
    with mid(2) finalize_snapshot_done show ?thesis by (auto intro: bexI[of _ entry'])
  qed
next
  case (finalize_snapshot_failed snapshot_id expected before finished after)
  with assms(2) have "entry' \<in> set (rebase_entries
                                        (safe_generation state)
                                        (safe_generation state)
                                        (map (rewrite_generations finished) before @ after))"
    by (simp add: finalize_snapshot_state_def Let_def)
  from rebase_follows[OF this] obtain mid where
    mid: "mid \<in> set (map (rewrite_generations finished) before @ after)" "entry_follows mid entry'" by blast
  from mid(1) have "(\<exists>old \<in> set before. mid = rewrite_generations finished old) \<or> mid \<in> set after" by auto
  then show ?thesis
  proof
    assume "\<exists>old \<in> set before. mid = rewrite_generations finished old"
    then obtain old where "old \<in> set before" "mid = rewrite_generations finished old" by blast
    with mid(2) finalize_snapshot_failed obtain expected where
      wt: "write_task state = Write_finalizing (snapshot finished) expected" "entries state = before @ finished # after"
      "snapshot entry' = snapshot old"
      by (auto simp: entry_follows_def)
    from \<open>old \<in> set before\<close> wt show ?thesis
      by (intro disjI2 disjI1 exI[of _ before] exI[of _ finished] exI[of _ after] exI[of _ expected] exI[of _ old]) auto
  next
    assume "mid \<in> set after"
    with mid(2) finalize_snapshot_failed show ?thesis by (auto intro: bexI[of _ entry'])
  qed
next
  case (publish_delete_snapshots new_generation new_shard_generations)
  with assms(2) have "entry' \<in> set (rebase_entries
                                        (safe_generation state)
                                        new_generation
                                        (entries state))"
    by (simp add: publish_delete_state_def Let_def)
  from rebase_follows[OF this] show ?thesis by blast
next
  case (finish_delete_snapshots new_generation before deletion after)
  with assms(2) have "entry' \<in> set (start_queued_shards
                                        (inflight_generation (repository_shard_generations state) (entries state))
                                        {}
                                        (entries state))"
    by (simp add: finish_delete_state_def Let_def)
  from start_queued_follows[OF this] show ?thesis by blast
next
  case (finish_delete_failed expected before deletion after)
  with assms(2) have "entry' \<in> set (start_queued_shards
                                        (inflight_generation (repository_shard_generations state) (entries state))
                                        {}
                                        (entries state))"
    by (simp add: fail_delete_state_def Let_def)
  from start_queued_follows[OF this] show ?thesis by blast
next
  case (resolve_safe_generation new_generation)
  with assms(2) have "entry' \<in> set (rebase_entries
                                        (safe_generation state)
                                        new_generation
                                        (entries state))" by simp
  from rebase_follows[OF this] show ?thesis by blast
qed (use assms(2) in \<open>auto intro: bexI[of _ entry']\<close>)


section \<open>The invariants\<close>

definition finalizing_snapshots :: "system \<Rightarrow> snapshot_id set"
  where "finalizing_snapshots sys = {snapshot_id. \<exists>expected. write_task (system_sip sys) = Write_finalizing snapshot_id expected}"

definition awaiting_snapshots :: "system \<Rightarrow> snapshot_id set"
  where "awaiting_snapshots sys =
    {snapshot_id. \<exists>expected existing new_data.
       system_finalize sys = Some (Finalizer_Contract.Await_publication
                                       snapshot_id
                                       expected
                                       existing
                                       new_data)
       \<and> snapshot_id \<notin> snapshots existing}"

definition protected_snapshots :: "system \<Rightarrow> snapshot_id set"
  where "protected_snapshots sys = listed_snapshots sys - awaiting_snapshots sys"

definition agree_created :: "system \<Rightarrow> bool"
  where "agree_created sys = (\<forall>data \<in> data_play sys. snapshots data \<subseteq> system_created sys)"

definition agree_completed :: "system \<Rightarrow> bool"
  where "agree_completed sys =
    (\<forall>data \<in> data_play sys. \<forall>entry \<in> set (entries (system_sip sys)).
       snapshot entry \<in> snapshots data \<longrightarrow> completed entry)"

definition agree_listed :: "system \<Rightarrow> bool"
  where "agree_listed sys =
    (\<forall>data \<in> data_play sys. \<forall>entry \<in> set (entries (system_sip sys)).
       snapshot entry \<in> snapshots data \<longrightarrow> results_listed data (entry_shard_results entry))"

definition agree_ordered :: "system \<Rightarrow> bool"
  where "agree_ordered sys =
    entries_ordered
        (protected_snapshots sys)
        (finalizing_snapshots sys)
        (listed_snapshots sys)
        (system_sip sys)"

definition data_agreement :: "system \<Rightarrow> bool"
  where "data_agreement sys = (agree_created sys
                               \<and> agree_completed sys
                               \<and> agree_listed sys
                               \<and> agree_ordered sys)"

lemma data_agreement_initial:
  assumes "system_initial sys"
  shows "data_agreement sys"
proof -
  from assms have store: "system_store (system_common sys) = Map.empty"
    and finalize: "system_finalize sys = None" and delete: "system_delete sys = None"
    and root: "root_inflight (system_root sys) = {}"
    and sip: "system_sip sys = initial_sip_state"
    by (auto simp: system_initial_def sip_initial_def finalizer_initial_def delete_initial_def root_initial_def
        root_view_def)
  have sub: "data_play sys \<subseteq> {empty_repository_data}"
    using store finalize delete root by (auto simp: data_play_def repository_data_at_def split: if_splits)
  then have "listed_snapshots sys = {}"
    by (auto simp: listed_snapshots_def empty_repository_data_def)
  from sub have "\<forall>data \<in> data_play sys. snapshots data = {}"
    by (auto simp: empty_repository_data_def)
  with sip show ?thesis
    by (auto simp: data_agreement_def agree_created_def agree_completed_def agree_listed_def agree_ordered_def
        entries_ordered_def initial_sip_state_def empty_repository_data_def)
qed


section \<open>Facts of the reachable states\<close>

lemma agree_facts:
  assumes "system_reachable sys"
  shows "system_guarantee sys" and "link_root_data sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_finalize_data sys" and "link_finalize_results sys" and "live_entries_created sys"
    and "link_finalize_created sys"
    and "queueing (system_sip sys)" and "exclusion (system_sip sys)" and "executing_queued (system_sip sys)"
    and "distinct_snapshots (system_sip sys)"
proof -
  from system_guarantee_and_live_set[OF assms] have live: "live_set sys" by blast
  from system_guarantee_holds_unconditional[OF assms]
  show "system_guarantee sys" .
  from system_guarantee_holds_unconditional[OF assms]
  show "queueing (system_sip sys)" and "exclusion (system_sip sys)" and "executing_queued (system_sip sys)"
    and "distinct_snapshots (system_sip sys)"
    by (simp_all add: system_guarantee_def sip_guarantee_def)
  from live show "link_root_data sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_finalize_data sys" and "link_finalize_results sys" and "live_entries_created sys"
    and "link_finalize_created sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def snapshot_links_def container_links_def)
qed

lemma ordered_pairs:
  assumes "distinct xs" and "sorted_wrt order xs" and "first \<in> set xs" and "second \<in> set xs"
    and "first \<noteq> second"
  shows "order first second \<or> order second first"
  using assms
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  from Cons.prems have rest_sorted: "sorted_wrt order rest" and head_order: "\<forall>later \<in> set rest. order head later"
    and "head \<notin> set rest" and "distinct rest" by simp_all
  from Cons.prems(3,4) have members: "(first = head \<or> first \<in> set rest)
                                      \<and> (second = head \<or> second \<in> set rest)" by auto
  show ?case
  proof (cases "first = head")
    case True
    with members Cons.prems(5) head_order show ?thesis by auto
  next
    case False
    show ?thesis
    proof (cases "second = head")
      case True
      with members False head_order show ?thesis by auto
    next
      case False': False
      with members False Cons.IH[OF \<open>distinct rest\<close> rest_sorted _ _ Cons.prems(5)]
      show ?thesis by auto
    qed
  qed
qed

lemma entries_ordered_pairs:
  assumes "entries_ordered protected finalizing listed state" and "distinct_snapshots state"
    and "first \<in> set (entries state)" and "second \<in> set (entries state)" and "first \<noteq> second"
  shows "signature_order
             protected
             finalizing
             listed
             (entry_signature first)
             (entry_signature second)
         \<or> signature_order
               protected
               finalizing
               listed
               (entry_signature second)
               (entry_signature first)"
proof -
  from assms(2) have "distinct (map snapshot (entries state))" by (simp add: distinct_snapshots_def)
  then have distinct: "distinct (entries state)" by (simp add: distinct_map)
  from assms(1) have "sorted_wrt (\<lambda>earlier later. signature_order
                                                      protected
                                                      finalizing
                                                      listed
                                                      (entry_signature earlier)
                                                      (entry_signature later)) (entries state)"
    by (simp add: entries_ordered_def sorted_wrt_map)
  from ordered_pairs[OF distinct this assms(3,4,5)]
  show ?thesis .
qed


lemma snapshots_finalize_add_snapshot:
  "snapshots (finalize_add_snapshot snapshot_id results metas existing) \<subseteq> insert snapshot_id (snapshots existing)"
  by (auto simp: finalize_add_snapshot_def add_snapshot_def)

lemma finalize_formation_ok:
  assumes reachable: "system_reachable sys" "system_reachable sys'"
    and agreement: "data_agreement sys"
    and position: "system_finalize sys = Some (Write_snapshot_metadata
                                                   snapshot_id
                                                   results
                                                   expected
                                                   existing
                                                   metas
                                                   {})"
    and position': "system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                                     snapshot_id
                                                     expected
                                                     existing
                                                     new_data)"
    and same: "system_sip sys' = system_sip sys" "system_created sys' = system_created sys"
  shows "snapshots new_data \<subseteq> system_created sys'"
    and "\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry \<in> snapshots new_data
            \<longrightarrow> completed entry \<and> results_listed new_data (entry_shard_results entry)"
proof -
  note facts = agree_facts[OF reachable(1)] and facts' = agree_facts[OF reachable(2)]
  from agreement have created: "agree_created sys" and completed: "agree_completed sys"
    and listed: "agree_listed sys" and ordered: "agree_ordered sys" by (simp_all add: data_agreement_def)
  have existing_play: "existing \<in> data_play sys"
    using position by (auto simp: data_play_def finalize_position_data_def)
  from facts'(5)[unfolded link_finalize_data_def, THEN conjunct2, rule_format, OF position']
  have from_entry: "finalize_data_from_entry (system_sip sys') snapshot_id existing new_data" by blast
  from from_entry[unfolded finalize_data_from_entry_def]
  obtain finalized where
    finalized: "finalized \<in> set (entries (system_sip sys'))" "snapshot finalized = snapshot_id" "completed finalized"
    and gens: "\<forall>key. delete_done_shard_generations new_data key =
                 (case shards finalized key of
                    Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                  | _ \<Rightarrow> delete_done_shard_generations existing key)"
    and new_eq: "\<exists>new_metas. new_data = finalize_add_snapshot
                                            snapshot_id
                                            (entry_shard_results finalized)
                                            new_metas
                                            existing"
    by blast
  from new_eq obtain new_metas where new_eq: "new_data = finalize_add_snapshot
                                                             snapshot_id
                                                             (entry_shard_results finalized)
                                                             new_metas
                                                             existing" by blast
  have subset: "snapshots new_data \<subseteq> insert snapshot_id (snapshots existing)"
    using snapshots_finalize_add_snapshot new_eq by blast
  have snapshot_created: "snapshot_id \<in> system_created sys"
    using facts(8)[unfolded link_finalize_created_def, rule_format, OF position] by simp
  from created existing_play have "snapshots existing \<subseteq> system_created sys" by (simp add: agree_created_def)
  with subset snapshot_created same show "snapshots new_data \<subseteq> system_created sys'" by auto
  show "\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry \<in> snapshots new_data
            \<longrightarrow> completed entry \<and> results_listed new_data (entry_shard_results entry)"
  proof (intro ballI impI)
    fix entry
    assume entry: "entry \<in> set (entries (system_sip sys'))" and member: "snapshot entry \<in> snapshots new_data"
    from subset member have "snapshot entry = snapshot_id \<or> snapshot entry \<in> snapshots existing" by auto
    then show "completed entry \<and> results_listed new_data (entry_shard_results entry)"
    proof
      assume "snapshot entry = snapshot_id"
      with entry finalized have entry_is: "entry = finalized"
        using facts'(12) by (auto simp: distinct_snapshots_def dest: distinct_map[THEN iffD1, THEN conjunct2, THEN inj_onD])
      have "results_listed new_data (entry_shard_results finalized)"
        unfolding results_listed_delete_done
      proof (intro allI impI)
        fix key shard_gen
        assume "entry_shard_results finalized key = Some shard_gen"
        then have "shards finalized key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
          by (auto simp: entry_shard_results_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        with gens[rule_format, of key] show "delete_done_shard_generations new_data key = shard_gen" by simp
      qed
      with entry_is finalized(3) show ?thesis by simp
    next
      assume in_existing: "snapshot entry \<in> snapshots existing"
      with completed existing_play entry same(1) have entry_completed: "completed entry"
        by (auto simp: agree_completed_def)
      from listed existing_play entry same(1) in_existing
      have entry_listed: "results_listed existing (entry_shard_results entry)" by (auto simp: agree_listed_def)
      show ?thesis
      proof (cases "entry = finalized")
        case True
        with in_existing finalized(2) new_eq have "new_data = existing"
          by (simp add: finalize_add_snapshot_def)
        with entry_listed entry_completed show ?thesis by simp
      next
        case False
        have slot: "snapshot_id \<in> finalizing_snapshots sys"
          using facts(3)[unfolded link_finalize_slot_def, rule_format, OF position]
          by (auto simp: finalizing_snapshots_def finalize_position_emitting_def finalize_position_snapshot_def)
        have no_await: "awaiting_snapshots sys = {}" using position by (auto simp: awaiting_snapshots_def)
        have in_listed: "snapshot entry \<in> listed_snapshots sys"
          using in_existing existing_play by (auto simp: listed_snapshots_def)
        from entry same(1) have entry_old: "entry \<in> set (entries (system_sip sys))" by simp
        from finalized(1) same(1) have finalized_old: "finalized \<in> set (entries (system_sip sys))" by simp
        from entries_ordered_pairs[OF ordered[unfolded agree_ordered_def] facts(12) entry_old finalized_old False]
        have "signature_order
                  (protected_snapshots sys)
                  (finalizing_snapshots sys)
                  (listed_snapshots sys)
                  (entry_signature entry)
                  (entry_signature finalized)
              \<or> signature_order
                    (protected_snapshots sys)
                    (finalizing_snapshots sys)
                    (listed_snapshots sys)
                    (entry_signature finalized)
                    (entry_signature entry)" .
        then show ?thesis
        proof
          assume "signature_order
                      (protected_snapshots sys)
                      (finalizing_snapshots sys)
                      (listed_snapshots sys)
                      (entry_signature entry)
                      (entry_signature finalized)"
          with slot finalized(2) in_listed have False by (auto simp: signature_order_def entry_signature_def)
          then show ?thesis by simp
        next
          assume order: "signature_order
                             (protected_snapshots sys)
                             (finalizing_snapshots sys)
                             (listed_snapshots sys)
                             (entry_signature finalized)
                             (entry_signature entry)"
          from in_listed no_await have "snapshot entry \<in> protected_snapshots sys"
            by (simp add: protected_snapshots_def)
          with order have disjoint: "success_keys finalized \<inter> success_keys entry = {}"
            by (simp add: signature_order_def entry_signature_def)
          have "results_listed new_data (entry_shard_results entry)"
            unfolding results_listed_delete_done
          proof (intro allI impI)
            fix key shard_gen
            assume results: "entry_shard_results entry key = Some shard_gen"
            then have "key \<in> success_keys entry"
              by (auto simp: entry_shard_results_def success_keys_def split: option.splits
                  Shard_Snapshot_Status.shard_snapshot_status.splits)
            with disjoint have "key \<notin> success_keys finalized" by blast
            then have "\<forall>reported. shards finalized key \<noteq> Some (Shard_Snapshot_Status.Shard_success reported)"
              by (auto simp: success_keys_def)
            then have "delete_done_shard_generations new_data key = delete_done_shard_generations existing key"
              using gens[rule_format, of key] by (cases "shards finalized key")
                (auto split: Shard_Snapshot_Status.shard_snapshot_status.splits)
            moreover from entry_listed[unfolded results_listed_delete_done] results
            have "delete_done_shard_generations existing key = shard_gen" by blast
            ultimately show "delete_done_shard_generations new_data key = shard_gen" by simp
          qed
          with entry_completed show ?thesis by simp
        qed
      qed
    qed
  qed
qed


lemma completed_while_executing:
  assumes "executing_queued state" and "executing_deletion (deletions state)"
    and "entry \<in> set (entries state)" and "completed entry"
  shows "entry_shard_results entry = Map.empty"
proof (rule ext)
  fix key
  show "entry_shard_results entry key = None"
  proof (cases "shards entry key")
    case None
    then show ?thesis by (simp add: entry_shard_results_def)
  next
    case (Some status)
    from assms(1)[unfolded executing_queued_def, rule_format, OF assms(2)] assms(3) Some
    have "status = Shard_Snapshot_Status.Shard_queued" by blast
    with Some assms(4) show ?thesis by (auto dest: completed_not_queued)
  qed
qed

lemma delete_formation_ok:
  assumes reachable: "system_reachable sys"
    and agreement: "data_agreement sys"
    and position: "system_delete sys = Some (Rewrite_shards run rewrite_map)"
    and same: "system_sip sys' = system_sip sys" "system_created sys' = system_created sys"
  shows "snapshots (remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run))
           \<subseteq> system_created sys'"
    and "\<forall>entry \<in> set (entries (system_sip sys')).
           snapshot entry \<in> snapshots (remove_snapshots
                                           (run_targets run)
                                           (rewrite_updates rewrite_map)
                                           (run_old run))
           \<longrightarrow> completed entry
             \<and> results_listed (remove_snapshots
                                   (run_targets run)
                                   (rewrite_updates rewrite_map)
                                   (run_old run))
                              (entry_shard_results entry)"
proof -
  note facts = agree_facts[OF reachable]
  from agreement have created: "agree_created sys" and completed: "agree_completed sys"
    by (simp_all add: data_agreement_def)
  have old_play: "run_old run \<in> data_play sys"
    using position by (auto simp: data_play_def delete_position_data_def)
  from created old_play have "snapshots (run_old run) \<subseteq> system_created sys" by (simp add: agree_created_def)
  then show "snapshots (remove_snapshots
                            (run_targets run)
                            (rewrite_updates rewrite_map)
                            (run_old run))
               \<subseteq> system_created sys'"
    using same by auto
  from facts(4)[unfolded link_delete_slot_def, rule_format, OF position]
  have "\<exists>expected. write_task (system_sip sys) = Write_deleting expected"
    by (simp add: delete_position_emitting_def)
  then obtain expected where "write_task (system_sip sys) = Write_deleting expected" by blast
  with facts(10) have executing: "executing_deletion (deletions (system_sip sys))"
    by (auto simp: exclusion_def write_slot_exclusion_def)
  show "\<forall>entry \<in> set (entries (system_sip sys')).
           snapshot entry \<in> snapshots (remove_snapshots
                                           (run_targets run)
                                           (rewrite_updates rewrite_map)
                                           (run_old run))
           \<longrightarrow> completed entry
             \<and> results_listed (remove_snapshots
                                   (run_targets run)
                                   (rewrite_updates rewrite_map)
                                   (run_old run))
                              (entry_shard_results entry)"
  proof (intro ballI impI)
    fix entry
    assume entry: "entry \<in> set (entries (system_sip sys'))"
      and member: "snapshot entry \<in> snapshots (remove_snapshots
                                                   (run_targets run)
                                                   (rewrite_updates rewrite_map)
                                                   (run_old run))"
    from member have "snapshot entry \<in> snapshots (run_old run)" by auto
    with completed old_play entry same(1) have entry_completed: "completed entry"
      by (auto simp: agree_completed_def)
    from completed_while_executing[OF facts(11) executing _ entry_completed] entry same(1)
    have "entry_shard_results entry = Map.empty" by simp
    with entry_completed show "completed entry
                               \<and> results_listed (remove_snapshots
                                                     (run_targets run)
                                                     (rewrite_updates rewrite_map)
                                                     (run_old run))
                                                (entry_shard_results entry)"
      by (simp add: results_listed_def)
  qed
qed


lemma formation_finalize_sip:
  assumes "system_step participants sys sys'"
    and "system_finalize sys = Some (Write_snapshot_metadata
                                         snapshot_id
                                         results
                                         expected
                                         existing
                                         metas
                                         {})"
    and "system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                          snapshot_id'
                                          expected'
                                          existing'
                                          new_data)"
  shows "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
  using assms
  by (cases rule: system_step.cases)
     (auto dest: finalizer_step_shape finalizer_fault_step_failure_ends finalizer_fault_step_publish_failed)

lemma formation_delete_sip:
  assumes "system_step participants sys sys'"
    and "system_delete sys = Some (Rewrite_shards run rewrite_map)"
    and "system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                        run'
                                        rewrite_map'
                                        new_data)"
  shows "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
  using assms
  by (cases rule: system_step.cases)
     (auto dest: delete_step_shape delete_fault_step_publish_failed dc_g3_failed_delete_ends)

lemma entries_ordered_before:
  assumes "entries_ordered protected finalizing listed state"
    and "entries state = before @ finished # after" and "entry \<in> set before"
  shows "signature_order
             protected
             finalizing
             listed
             (entry_signature entry)
             (entry_signature finished)"
  using assms by (auto simp: entries_ordered_def sorted_wrt_append)

lemma entry_follows_completed:
  assumes "entry_follows entry entry'" and "completed entry"
  shows "completed entry'" and "entry_shard_results entry' = entry_shard_results entry"
  using assms by (auto simp: entry_follows_def completed_def entry_shard_results_def)


lemma created_grows:
  assumes "system_step participants sys sys'"
  shows "system_created sys \<subseteq> system_created sys'"
  using system_step_sip_events[OF assms] by auto

lemma agree_listing_step:
  assumes reachable: "system_reachable sys" "system_reachable sys'"
    and agreement: "data_agreement sys"
    and step: "system_step participants sys sys'"
  shows "agree_created sys'" and "agree_completed sys'" and "agree_listed sys'"
proof -
  note facts = agree_facts[OF reachable(1)]
  from agreement have created: "agree_created sys" and completed: "agree_completed sys"
    and listed: "agree_listed sys" and ordered: "agree_ordered sys" by (simp_all add: data_agreement_def)
  note grows = created_grows[OF step]
  have all: "\<forall>data \<in> data_play sys'. snapshots data \<subseteq> system_created sys'
                                     \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry \<in> snapshots data
                                          \<longrightarrow> completed entry
                                            \<and> results_listed data (entry_shard_results entry))"
  proof
    fix data
    assume play': "data \<in> data_play sys'"
    from data_play_cases[OF facts(1,2) step play']
    show
      "snapshots data \<subseteq> system_created sys'
       \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry \<in> snapshots data
            \<longrightarrow> completed entry \<and> results_listed data (entry_shard_results entry))"
    proof (elim disjE)
      assume play: "data \<in> data_play sys"
      from created play grows have snaps: "snapshots data \<subseteq> system_created sys'" by (auto simp: agree_created_def)
      have entries: "\<forall>entry' \<in> set (entries (system_sip sys')). snapshot entry' \<in> snapshots data
                      \<longrightarrow> completed entry' \<and> results_listed data (entry_shard_results entry')"
      proof (intro ballI impI)
        fix entry'
        assume entry': "entry' \<in> set (entries (system_sip sys'))" and member: "snapshot entry' \<in> snapshots data"
        have old: "\<And>entry. entry \<in> set (entries (system_sip sys)) \<Longrightarrow> entry_follows entry entry'
                    \<Longrightarrow> completed entry' \<and> results_listed data (entry_shard_results entry')"
        proof -
          fix entry
          assume entry: "entry \<in> set (entries (system_sip sys))" and follows: "entry_follows entry entry'"
          from follows have "snapshot entry' = snapshot entry" by (simp add: entry_follows_def)
          with member have "snapshot entry \<in> snapshots data" by simp
          with completed listed play entry have "completed entry" "results_listed data (entry_shard_results entry)"
            by (auto simp: agree_completed_def agree_listed_def)
          with follows show "completed entry' \<and> results_listed data (entry_shard_results entry')"
            using entry_follows_completed by auto
        qed
        from system_step_sip_events[OF step] show "completed entry'
                                                   \<and> results_listed data (entry_shard_results entry')"
        proof (elim disjE)
          assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
          with entry' old show ?thesis by (auto intro: entry_follows_refl)
        next
          assume "(system_takeover sys sys' \<or> system_restart sys sys')
                  \<and> system_created sys' = system_created sys
                  \<and> Finalize_component \<in> participants
                  \<and> Delete_component \<in> participants"
          with entry' old show ?thesis by (auto intro: entry_follows_refl)
        next
          assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                          \<and> system_created sys' = system_created sys \<union> event_snapshots event
                          \<and> event_snapshots event \<inter> system_created sys = {}
                          \<and> (\<forall>snapshot_id expected request_results. event = Some (Send_finalize_request (Finalize_start
                                                                                                             snapshot_id
                                                                                                             expected
                                                                                                             request_results))
                                \<longrightarrow> Finalize_component \<in> participants)
                          \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response (Finalize_done snapshot_id published))
                                \<longrightarrow> Finalize_component \<in> participants)
                          \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                                \<longrightarrow> Delete_component \<in> participants)
                          \<and> (\<forall>published reported_shards. event = Some (Receive_delete_published published reported_shards)
                                \<longrightarrow> Delete_component \<in> participants)
                          \<and> (\<forall>published. event = Some (Receive_delete_done published) \<longrightarrow> Delete_component \<in> participants)
                          \<and> (\<forall>snapshot_id. event = Some (Receive_finalize_response (Finalize_failed snapshot_id))
                                \<longrightarrow> Finalize_component \<in> participants)
                          \<and> (event = Some Receive_delete_failed \<longrightarrow> Delete_component \<in> participants)"
          then obtain event where sip_step: "sip_step (system_sip sys) event (system_sip sys')"
            and fresh: "event_snapshots event \<inter> system_created sys = {}" by blast
          from sip_step_follows[OF sip_step entry']
          show ?thesis
          proof (elim disjE)
            assume "\<exists>entry \<in> set (entries (system_sip sys)). entry_follows entry entry'"
            with old show ?thesis by blast
          next
            assume "\<exists>before finished after expected entry.
                      entries (system_sip sys) = before @ finished # after
                      \<and> write_task (system_sip sys) = Write_finalizing (snapshot finished) expected
                      \<and> entry \<in> set before
                      \<and> snapshot entry' = snapshot entry"
            then obtain before finished after expected entry where
              decomp: "entries (system_sip sys) = before @ finished # after"
              and wt: "write_task (system_sip sys) = Write_finalizing (snapshot finished) expected"
              and before: "entry \<in> set before" and snap: "snapshot entry' = snapshot entry" by blast
            from entries_ordered_before[OF ordered[unfolded agree_ordered_def] decomp before]
            have "snapshot finished \<in> finalizing_snapshots sys \<longrightarrow> snapshot entry \<notin> listed_snapshots sys"
              by (simp add: signature_order_def entry_signature_def)
            moreover have "snapshot finished \<in> finalizing_snapshots sys" using wt by (auto simp: finalizing_snapshots_def)
            moreover have "snapshot entry \<in> listed_snapshots sys" using member snap play
              by (auto simp: listed_snapshots_def)
            ultimately show ?thesis by blast
          next
            assume "\<exists>snapshot_id source keys. event = Some (Create_snapshot snapshot_id source keys)
                                              \<and> snapshot entry' = snapshot_id"
            then obtain snapshot_id source keys where "event = Some (Create_snapshot
                                                                         snapshot_id
                                                                         source
                                                                         keys)"
              "snapshot entry' = snapshot_id" by blast
            with fresh have "snapshot entry' \<notin> system_created sys" by (auto simp: event_snapshots_def)
            moreover from created play member have "snapshot entry' \<in> system_created sys"
              by (auto simp: agree_created_def)
            ultimately show ?thesis by blast
          qed
        qed
      qed
      from snaps entries show ?thesis by blast
    next
      assume "\<exists>snapshot_id results expected existing metas.
                system_finalize sys = Some (Write_snapshot_metadata
                                                snapshot_id
                                                results
                                                expected
                                                existing
                                                metas
                                                {})
                \<and> system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                                   snapshot_id
                                                   expected
                                                   existing
                                                   data)
                \<and> data = finalize_add_snapshot snapshot_id results metas existing"
      then obtain snapshot_id results expected existing metas where
        position: "system_finalize sys = Some (Write_snapshot_metadata
                                                   snapshot_id
                                                   results
                                                   expected
                                                   existing
                                                   metas
                                                   {})"
        and position': "system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                                         snapshot_id
                                                         expected
                                                         existing
                                                         data)" by blast
      from formation_finalize_sip[OF step position position']
      have same: "system_sip sys' = system_sip sys"
        "system_created sys' = system_created sys" by blast+
      from finalize_formation_ok[OF reachable agreement position position' same]
      show ?thesis by blast
    next
      assume "\<exists>run rewrite_map. system_delete sys = Some (Rewrite_shards run rewrite_map)
                                \<and> system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                                 run
                                                                 rewrite_map
                                                                 data)
                                \<and> data = remove_snapshots
                                             (run_targets run)
                                             (rewrite_updates rewrite_map)
                                             (run_old run)"
      then obtain run rewrite_map where position: "system_delete sys = Some (Rewrite_shards run rewrite_map)"
        and position': "system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                       run
                                                       rewrite_map
                                                       data)"
        and data: "data
                   = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)" by blast
      from formation_delete_sip[OF step position position']
      have same: "system_sip sys' = system_sip sys"
        "system_created sys' = system_created sys" by blast+
      from delete_formation_ok[OF reachable(1) agreement position same] data
      show ?thesis by blast
    qed
  qed
  from all show "agree_created sys'" and "agree_completed sys'" and "agree_listed sys'"
    by (auto simp: agree_created_def agree_completed_def agree_listed_def)
qed


section \<open>Changing what is protected, finalizing and listed\<close>

lemma sorted_signature_params:
  assumes "sorted_wrt (signature_order protected finalizing listed) (map entry_signature entries_list)"
    and "\<And>before entry after. entries_list = before @ entry # after
           \<Longrightarrow> (snapshot entry \<in> protected'
                 \<longrightarrow> snapshot entry \<in> protected
                   \<or> (\<forall>earlier \<in> set before. success_keys earlier \<inter> success_keys entry = {}))
             \<and> (snapshot entry \<in> finalizing' \<longrightarrow> (\<forall>earlier \<in> set before. snapshot earlier \<notin> listed'))"
  shows "sorted_wrt (signature_order protected' finalizing' listed') (map entry_signature entries_list)"
  using assms
proof (induction entries_list)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  from Cons.prems(1) have head_order: "\<forall>later \<in> set rest.
        signature_order protected finalizing listed (entry_signature head) (entry_signature later)"
    and rest_sorted: "sorted_wrt (signature_order protected finalizing listed) (map entry_signature rest)" by simp_all
  have rest_prems: "\<And>before entry after. rest = before @ entry # after
           \<Longrightarrow> (snapshot entry \<in> protected'
                 \<longrightarrow> snapshot entry \<in> protected
                   \<or> (\<forall>earlier \<in> set before. success_keys earlier \<inter> success_keys entry = {}))
             \<and> (snapshot entry \<in> finalizing' \<longrightarrow> (\<forall>earlier \<in> set before. snapshot earlier \<notin> listed'))"
  proof -
    fix before entry after
    assume "rest = before @ entry # after"
    then have "head # rest = (head # before) @ entry # after" by simp
    from Cons.prems(2)[OF this] show "(snapshot entry \<in> protected'
                 \<longrightarrow> snapshot entry \<in> protected
                   \<or> (\<forall>earlier \<in> set before. success_keys earlier \<inter> success_keys entry = {}))
                                      \<and> (snapshot entry \<in> finalizing' \<longrightarrow> (\<forall>earlier \<in> set before. snapshot earlier \<notin> listed'))"
      by auto
  qed
  from Cons.IH[OF rest_sorted rest_prems] have IH: "sorted_wrt (signature_order
                                                                    protected'
                                                                    finalizing'
                                                                    listed')
                                                        (map entry_signature rest)" .
  have head_pairs: "\<forall>later \<in> set rest.
        signature_order
            protected'
            finalizing'
            listed'
            (entry_signature head)
            (entry_signature later)"
  proof
    fix later
    assume "later \<in> set rest"
    then obtain before after where decomp: "rest = before @ later # after" by (auto simp: in_set_conv_decomp)
    then have "head # rest = (head # before) @ later # after" by simp
    from Cons.prems(2)[OF this] have prems: "(snapshot later \<in> protected'
            \<longrightarrow> snapshot later \<in> protected
              \<or> (\<forall>earlier \<in> set (head # before). success_keys earlier \<inter> success_keys later = {}))"
      "(snapshot later \<in> finalizing' \<longrightarrow> (\<forall>earlier \<in> set (head # before). snapshot earlier \<notin> listed'))" by auto
    from head_order \<open>later \<in> set rest\<close> have old: "signature_order
                                                      protected
                                                      finalizing
                                                      listed
                                                      (entry_signature head)
                                                      (entry_signature later)" by blast
    show "signature_order
              protected'
              finalizing'
              listed'
              (entry_signature head)
              (entry_signature later)"
      using prems old by (auto simp: signature_order_def entry_signature_def)
  qed
  from IH head_pairs show ?case by simp
qed

lemma entries_ordered_params:
  assumes "entries_ordered protected finalizing listed state"
    and "\<And>before entry after. entries state = before @ entry # after
           \<Longrightarrow> (snapshot entry \<in> protected'
                 \<longrightarrow> snapshot entry \<in> protected
                   \<or> (\<forall>earlier \<in> set before. success_keys earlier \<inter> success_keys entry = {}))
             \<and> (snapshot entry \<in> finalizing' \<longrightarrow> (\<forall>earlier \<in> set before. snapshot earlier \<notin> listed'))"
  shows "entries_ordered protected' finalizing' listed' state"
  using sorted_signature_params[OF assms(1)[unfolded entries_ordered_def] assms(2)]
  by (simp add: entries_ordered_def)


lemma sip_step_failed_snapshot_gone:
  assumes "sip_step state (Some (Receive_finalize_response (Finalize_failed snapshot_id))) state'"
    and "distinct (map snapshot (entries state))"
  shows "snapshot_id \<notin> snapshot ` set (entries state')"
  using assms
  by (cases rule: sip_step.cases)
     (auto simp: finalize_snapshot_state_def Let_def rebase_entries_def rewrite_generations_def)

lemma failure_reported_not_await:
  assumes "finalizer_fault_step
               local
               shared
               (Some (Finalize_failure_reported failed_id))
               local'
               shared'"
  shows "\<forall>snapshot_id expected existing new_data.
           local \<noteq> Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)"
  using assms
  unfolding finalizer_fault_step_def finalizer_step_def finalize_receive_publish_failed_def
  by auto

lemma await_none_takeover:
  assumes "system_step participants sys sys'"
    and "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                         snapshot_id
                                         expected
                                         existing
                                         new_data)"
    and "system_finalize sys' = None"
    and "distinct (map snapshot (entries (system_sip sys)))"
    and "snapshot_id \<in> snapshot ` set (entries (system_sip sys'))"
  shows "system_takeover sys sys' \<and> takeover_allowed sys"
  using assms
  by (cases rule: system_step.cases)
     (auto dest: finalizer_step_shape failure_reported_not_await sip_step_failed_snapshot_gone)

lemma listed_step:
  assumes "system_reachable sys" and "system_step participants sys sys'"
    and "snapshot_id \<in> listed_snapshots sys'"
  shows "snapshot_id \<in> listed_snapshots sys
         \<or> (\<exists>results expected existing metas new_data.
               system_finalize sys = Some (Write_snapshot_metadata
                                               snapshot_id
                                               results
                                               expected
                                               existing
                                               metas
                                               {})
               \<and> system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                                  snapshot_id
                                                  expected
                                                  existing
                                                  new_data)
               \<and> snapshot_id \<notin> snapshots existing)"
proof -
  note facts = agree_facts[OF assms(1)]
  from assms(3) obtain data where play': "data \<in> data_play sys'" and member: "snapshot_id \<in> snapshots data"
    by (auto simp: listed_snapshots_def)
  from data_play_cases[OF facts(1,2) assms(2) play']
  show ?thesis
  proof (elim disjE)
    assume "data \<in> data_play sys"
    with member show ?thesis by (auto simp: listed_snapshots_def)
  next
    assume "\<exists>snapshot_id' results expected existing metas.
              system_finalize sys = Some (Write_snapshot_metadata
                                              snapshot_id'
                                              results
                                              expected
                                              existing
                                              metas
                                              {})
              \<and> system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                                 snapshot_id'
                                                 expected
                                                 existing
                                                 data)
              \<and> data = finalize_add_snapshot snapshot_id' results metas existing"
    then obtain snapshot_id' results expected existing metas where
      position: "system_finalize sys = Some (Write_snapshot_metadata
                                                 snapshot_id'
                                                 results
                                                 expected
                                                 existing
                                                 metas
                                                 {})"
      and position': "system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                                       snapshot_id'
                                                       expected
                                                       existing
                                                       data)"
      and data: "data = finalize_add_snapshot snapshot_id' results metas existing" by blast
    from snapshots_finalize_add_snapshot[of snapshot_id' results metas existing] member data
    have "snapshot_id = snapshot_id' \<or> snapshot_id \<in> snapshots existing" by auto
    then show ?thesis
    proof
      assume "snapshot_id = snapshot_id'"
      with position position' show ?thesis
        by (cases "snapshot_id \<in> snapshots existing")
           (auto simp: listed_snapshots_def data_play_def finalize_position_data_def)
    next
      assume "snapshot_id \<in> snapshots existing"
      then show ?thesis using position by (auto simp: listed_snapshots_def data_play_def finalize_position_data_def)
    qed
  next
    assume "\<exists>run rewrite_map. system_delete sys = Some (Rewrite_shards run rewrite_map)
                              \<and> system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                               run
                                                               rewrite_map
                                                               data)
                              \<and> data = remove_snapshots
                                           (run_targets run)
                                           (rewrite_updates rewrite_map)
                                           (run_old run)"
    then obtain run rewrite_map where position: "system_delete sys = Some (Rewrite_shards run rewrite_map)"
      and data: "data
                 = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)" by blast
    with member show ?thesis
      by (auto simp: listed_snapshots_def data_play_def delete_position_data_def)
  qed
qed

lemma protected_step:
  assumes reachable: "system_reachable sys" "system_reachable sys'"
    and step: "system_step participants sys sys'"
    and entry: "entry \<in> set (entries (system_sip sys'))"
    and member: "snapshot entry \<in> protected_snapshots sys'"
  shows "snapshot entry \<in> protected_snapshots sys
         \<or> (system_takeover sys sys'
            \<and> takeover_allowed sys
            \<and> snapshot entry \<in> awaiting_snapshots sys)"
proof -
  note facts = agree_facts[OF reachable(1)] and facts' = agree_facts[OF reachable(2)]
  from member have listed': "snapshot entry \<in> listed_snapshots sys'" and not_awaiting': "snapshot entry \<notin> awaiting_snapshots sys'"
    by (simp_all add: protected_snapshots_def)
  have in_listed: "snapshot entry \<in> listed_snapshots sys"
  proof (rule ccontr)
    assume "snapshot entry \<notin> listed_snapshots sys"
    from listed_step[OF reachable(1) step listed'] this
    obtain results expected existing metas new_data where
      "system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                        (snapshot entry)
                                        expected
                                        existing
                                        new_data)"
      "snapshot entry \<notin> snapshots existing" by blast
    with not_awaiting' show False by (auto simp: awaiting_snapshots_def)
  qed
  show ?thesis
  proof (cases "snapshot entry \<in> awaiting_snapshots sys")
    case False
    with in_listed show ?thesis by (simp add: protected_snapshots_def)
  next
    case True
    then obtain expected existing new_data where
      position: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                 (snapshot entry)
                                                 expected
                                                 existing
                                                 new_data)"
      by (auto simp: awaiting_snapshots_def)
    from system_step_finalizer[OF step] show ?thesis
    proof (elim disjE)
      assume "system_finalize sys' = system_finalize sys"
      with position True not_awaiting' show ?thesis by (auto simp: awaiting_snapshots_def)
    next
      assume "\<exists>event shared'.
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
                                                                 \<and> request_results = entry_shard_results entry))"
      then obtain event shared' where fstep: "finalizer_step
                                                  (system_finalize sys)
                                                  (finalize_view (system_common sys))
                                                  event
                                                  (system_finalize sys')
                                                  shared'" by blast
      from finalizer_step_shape[OF fstep] position
      obtain published where
        "system_finalize sys' = Some (Emit_cleanup_list
                                          (snapshot entry)
                                          expected
                                          existing
                                          new_data
                                          published
                                          (cleanup_old_metadata_blobs
                                               expected
                                               published
                                               existing
                                               new_data))"
        by auto
      with facts'(3)[unfolded link_finalize_slot_def, rule_format, of "Emit_cleanup_list
                                                                           (snapshot entry)
                                                                           expected
                                                                           existing
                                                                           new_data
                                                                           published
                                                                           (cleanup_old_metadata_blobs
                                                                                expected
                                                                                published
                                                                                existing
                                                                                new_data)"] entry
      show ?thesis
        by (auto simp: finalize_position_emitting_def finalize_position_snapshot_def entry_snapshots_def)
    next
      assume none: "system_finalize sys' = None"
      from facts(12) have "distinct (map snapshot (entries (system_sip sys)))" by (simp add: distinct_snapshots_def)
      from await_none_takeover[OF step position none this] entry
      show ?thesis using True by auto
    qed
  qed
qed


lemma finalizing_completed:
  assumes "exclusion state" and "distinct_snapshots state"
    and "write_task state = Write_finalizing snapshot_id expected"
  shows "snapshot_id \<in> snapshot ` set (entries state)"
    and "\<forall>entry \<in> set (entries state). snapshot entry = snapshot_id \<longrightarrow> completed entry"
proof -
  from assms(1,3) obtain finalized where finalized: "finalized \<in> set (entries state)"
    "snapshot finalized = snapshot_id" "completed finalized"
    by (auto simp: exclusion_def write_slot_exclusion_def)
  from finalized show "snapshot_id \<in> snapshot ` set (entries state)" by blast
  from assms(2) have inj: "inj_on snapshot (set (entries state))"
    by (simp add: distinct_snapshots_def distinct_map)
  show "\<forall>entry \<in> set (entries state). snapshot entry = snapshot_id \<longrightarrow> completed entry"
  proof (intro ballI impI)
    fix entry
    assume "entry \<in> set (entries state)" and "snapshot entry = snapshot_id"
    with finalized inj have "entry = finalized" by (auto dest: inj_onD)
    with finalized show "completed entry" by simp
  qed
qed

lemma finalizing_new:
  assumes "sip_step state event state'" and "write_task state' = Write_finalizing snapshot_id expected'"
  shows "(\<exists>expected. write_task state = Write_finalizing snapshot_id expected)
         \<or> (entries state' = entries state
            \<and> write_task state \<in> {Write_idle, Write_choosing}
            \<and> (\<exists>before finished after. entries state = before @ finished # after
                                       \<and> snapshot finished = snapshot_id
                                       \<and> (\<forall>earlier \<in> set before. \<not> completed earlier)))"
  using assms
proof (cases rule: sip_step.cases)
  case (begin_finalize_snapshot before entry after)
  with assms(2) have sid: "snapshot_id = snapshot entry" by simp
  show ?thesis
  proof (rule disjI2)
    show "entries state' = entries state
          \<and> write_task state \<in> {Write_idle, Write_choosing}
          \<and> (\<exists>before' finished after'. entries state = before' @ finished # after'
                                       \<and> snapshot finished = snapshot_id
                                       \<and> (\<forall>earlier \<in> set before'. \<not> completed earlier))"
      using begin_finalize_snapshot sid
      by (intro conjI exI[of _ before] exI[of _ entry] exI[of _ after]) auto
  qed
qed (auto simp: finalize_snapshot_state_def publish_delete_state_def finish_delete_state_def fail_delete_state_def Let_def)


lemma system_step_sip_cases:
  assumes "system_step participants sys sys'"
  shows "system_sip sys' = system_sip sys
         \<or> (system_takeover sys sys')
         \<or> restarted sys sys'
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys'))"
  using system_step_sip_events[OF assms] by (auto simp: restarted_def)

lemma distinct_entries_snapshot:
  assumes "distinct_snapshots state" and "before @ entry # after = entries state" and "earlier \<in> set before"
  shows "snapshot earlier \<noteq> snapshot entry"
proof
  assume "snapshot earlier = snapshot entry"
  with assms have "distinct (map snapshot (before @ entry # after))" by (simp add: distinct_snapshots_def)
  with \<open>snapshot earlier = snapshot entry\<close> assms(3)
  show False by (auto simp: distinct_map) (metis imageI)
qed

lemma decomposition_unique:
  assumes "distinct (map snapshot entry_list)"
    and "entry_list = before @ entry # after" and "entry_list = before' @ entry' # after'"
    and "snapshot entry = snapshot entry'"
  shows "before = before'"
proof -
  from assms(2,3) have eq: "before @ entry # after = before' @ entry' # after'" by simp
  from assms(1,2) have distinct: "distinct (map snapshot (before @ entry # after))" by simp
  from assms(1,3) have distinct': "distinct (map snapshot (before' @ entry' # after'))" by simp
  from eq[unfolded append_eq_append_conv2] obtain us where
    "(before = before' @ us \<and> us @ entry # after = entry' # after')
     \<or> (before @ us = before' \<and> entry # after = us @ entry' # after')" by blast
  then show ?thesis
  proof
    assume case_a: "before = before' @ us \<and> us @ entry # after = entry' # after'"
    show ?thesis
    proof (cases us)
      case Nil
      with case_a show ?thesis by simp
    next
      case (Cons first rest)
      with case_a have "after' = rest @ entry # after" by simp
      with distinct' assms(4) show ?thesis by (auto simp: distinct_map)
    qed
  next
    assume case_b: "before @ us = before' \<and> entry # after = us @ entry' # after'"
    show ?thesis
    proof (cases us)
      case Nil
      with case_b show ?thesis by simp
    next
      case (Cons first rest)
      with case_b have "after = rest @ entry' # after'" by simp
      with distinct assms(4) show ?thesis by (auto simp: distinct_map)
    qed
  qed
qed

lemma agree_ordered_step:
  assumes reachable: "system_reachable sys" "system_reachable sys'"
    and agreement: "data_agreement sys"
    and step: "system_step participants sys sys'"
  shows "agree_ordered sys'"
proof -
  note facts = agree_facts[OF reachable(1)] and facts' = agree_facts[OF reachable(2)]
  from agreement have completed: "agree_completed sys" and ordered: "agree_ordered sys"
    by (simp_all add: data_agreement_def)
  let ?P = "protected_snapshots sys" and ?FS = "finalizing_snapshots sys" and ?U = "listed_snapshots sys"
  have P_completed: "\<forall>e \<in> set (entries (system_sip sys)). snapshot e \<in> ?P \<union> ?FS \<longrightarrow> completed e"
  proof (intro ballI impI)
    fix e
    assume e: "e \<in> set (entries (system_sip sys))" and "snapshot e \<in> ?P \<union> ?FS"
    then show "completed e"
    proof (elim UnE)
      assume "snapshot e \<in> ?P"
      then obtain data where "data \<in> data_play sys" "snapshot e \<in> snapshots data"
        by (auto simp: protected_snapshots_def listed_snapshots_def)
      with completed e show ?thesis by (auto simp: agree_completed_def)
    next
      assume "snapshot e \<in> ?FS"
      then obtain expected where "write_task (system_sip sys) = Write_finalizing (snapshot e) expected"
        by (auto simp: finalizing_snapshots_def)
      from finalizing_completed(2)[OF facts(10) facts(12) this] e
      show ?thesis by blast
    qed
  qed
  have present: "?FS \<subseteq> snapshot ` set (entries (system_sip sys))"
  proof
    fix snapshot_id
    assume "snapshot_id \<in> ?FS"
    then obtain expected where "write_task (system_sip sys) = Write_finalizing snapshot_id expected"
      by (auto simp: finalizing_snapshots_def)
    from finalizing_completed(1)[OF facts(10) facts(12) this]
    show "snapshot_id \<in> snapshot ` set (entries (system_sip sys))" .
  qed
  from ordered have ordered_old: "entries_ordered ?P ?FS ?U (system_sip sys)" by (simp add: agree_ordered_def)
  have ordered1: "entries_ordered ?P ?FS ?U (system_sip sys')"
    using system_step_sip_cases[OF step]
  proof (elim disjE)
    assume "system_sip sys' = system_sip sys"
    with ordered_old show ?thesis by simp
  next
    assume "system_takeover sys sys'"
    then have "entries (system_sip sys') = entries (system_sip sys)" by simp
    with ordered_old show ?thesis by (simp add: entries_ordered_def)
  next
    assume "restarted sys sys'"
    then have "entries (system_sip sys') = []" by (simp add: restarted_def)
    then show ?thesis by (simp add: entries_ordered_def)
  next
    assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')"
    then obtain event where sip: "sip_step (system_sip sys) event (system_sip sys')" by blast
    from entries_ordered_step[OF sip facts(9) ordered_old P_completed present]
    show ?thesis .
  qed
  have finalizing_cases: "\<forall>snapshot_id. snapshot_id \<in> finalizing_snapshots sys'
      \<longrightarrow> snapshot_id \<in> ?FS
        \<or> (entries (system_sip sys') = entries (system_sip sys)
           \<and> write_task (system_sip sys) \<in> {Write_idle, Write_choosing}
           \<and> (\<exists>before finished after. entries (system_sip sys) = before @ finished # after
                                      \<and> snapshot finished = snapshot_id
                                      \<and> (\<forall>earlier \<in> set before. \<not> completed earlier)))"
  proof (intro allI impI)
    fix snapshot_id
    assume "snapshot_id \<in> finalizing_snapshots sys'"
    then obtain expected' where wt': "write_task (system_sip sys') = Write_finalizing snapshot_id expected'"
      by (auto simp: finalizing_snapshots_def)
    from system_step_sip_cases[OF step] show "snapshot_id \<in> ?FS
                                              \<or> (entries (system_sip sys') = entries (system_sip sys)
                                                 \<and> write_task (system_sip sys) \<in> {Write_idle, Write_choosing}
                                                 \<and> (\<exists>before finished after. entries (system_sip sys) = before @ finished # after
                                                                            \<and> snapshot finished = snapshot_id
                                                                            \<and> (\<forall>earlier \<in> set before. \<not> completed earlier)))"
    proof (elim disjE)
      assume "system_sip sys' = system_sip sys"
      with wt' show ?thesis by (auto simp: finalizing_snapshots_def)
    next
      assume "system_takeover sys sys'"
      with wt' show ?thesis by simp
    next
      assume "restarted sys sys'"
      with wt' show ?thesis by (simp add: restarted_def)
    next
      assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')"
      then obtain event where sip: "sip_step (system_sip sys) event (system_sip sys')" by blast
      from finalizing_new[OF sip wt'] show ?thesis by (auto simp: finalizing_snapshots_def)
    qed
  qed
  have fs_hyp: "\<And>before entry after. entries (system_sip sys') = before @ entry # after
      \<Longrightarrow> snapshot entry \<in> finalizing_snapshots sys'
      \<Longrightarrow> \<forall>earlier \<in> set before. snapshot earlier \<notin> listed_snapshots sys'"
  proof (intro ballI)
    fix before entry after earlier
    assume decomp: "entries (system_sip sys') = before @ entry # after"
      and fin': "snapshot entry \<in> finalizing_snapshots sys'" and earlier: "earlier \<in> set before"
    have different: "snapshot earlier \<noteq> snapshot entry"
      by (rule distinct_entries_snapshot[OF facts'(12) decomp[symmetric] earlier])
    from finalizing_cases[rule_format, OF fin'] show "snapshot earlier \<notin> listed_snapshots sys'"
    proof
      assume old: "snapshot entry \<in> ?FS"
      from entries_ordered_before[OF ordered1 decomp earlier] old
      have not_listed: "snapshot earlier \<notin> ?U" by (simp add: signature_order_def entry_signature_def)
      show ?thesis
      proof
        assume "snapshot earlier \<in> listed_snapshots sys'"
        from listed_step[OF reachable(1) step this] not_listed
        obtain results expected existing metas new_data where
          position: "system_finalize sys = Some (Write_snapshot_metadata
                                                     (snapshot earlier)
                                                     results
                                                     expected
                                                     existing
                                                     metas
                                                     {})"
          by blast
        from facts(3)[unfolded link_finalize_slot_def, rule_format, OF position]
        have "\<exists>expected. write_task (system_sip sys) = Write_finalizing (snapshot earlier) expected"
          by (simp add: finalize_position_emitting_def finalize_position_snapshot_def)
        moreover from old obtain expected where "write_task (system_sip sys) = Write_finalizing (snapshot entry) expected"
          by (auto simp: finalizing_snapshots_def)
        ultimately have "snapshot earlier = snapshot entry" by auto
        with different show False by simp
      qed
    next
      assume new: "entries (system_sip sys') = entries (system_sip sys)
                   \<and> write_task (system_sip sys) \<in> {Write_idle, Write_choosing}
                   \<and> (\<exists>before finished after. entries (system_sip sys) = before @ finished # after
                                              \<and> snapshot finished = snapshot entry
                                              \<and> (\<forall>earlier \<in> set before. \<not> completed earlier))"
      then obtain before0 finished0 after0 where same: "entries (system_sip sys') = entries (system_sip sys)"
        and idle: "write_task (system_sip sys) \<in> {Write_idle, Write_choosing}"
        and decomp0: "entries (system_sip sys) = before0 @ finished0 # after0"
        and snap0: "snapshot finished0 = snapshot entry" and not_completed0: "\<forall>earlier \<in> set before0. \<not> completed earlier"
        by blast
      from decomp same decomp0 have "before @ entry # after = before0 @ finished0 # after0" by simp
      from facts'(12) have "distinct (map snapshot (entries (system_sip sys')))" by (simp add: distinct_snapshots_def)
      from decomposition_unique[OF this decomp _ _] decomp0 same snap0
      have before_eq: "before = before0" by simp
      show ?thesis
      proof
        assume listed': "snapshot earlier \<in> listed_snapshots sys'"
        from earlier before_eq not_completed0 have not_completed: "\<not> completed earlier" by simp
        from earlier decomp same have earlier_old: "earlier \<in> set (entries (system_sip sys))" by auto
        from listed_step[OF reachable(1) step listed']
        show False
        proof
          assume "snapshot earlier \<in> listed_snapshots sys"
          then obtain data where "data \<in> data_play sys" "snapshot earlier \<in> snapshots data"
            by (auto simp: listed_snapshots_def)
          with completed earlier_old not_completed
          show False by (auto simp: agree_completed_def)
        next
          assume "\<exists>results expected existing metas new_data.
                    system_finalize sys = Some (Write_snapshot_metadata
                                                    (snapshot earlier)
                                                    results
                                                    expected
                                                    existing
                                                    metas
                                                    {})
                    \<and> system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                                       (snapshot earlier)
                                                       expected
                                                       existing
                                                       new_data)
                    \<and> snapshot earlier \<notin> snapshots existing"
          then obtain results expected existing metas where
            position: "system_finalize sys = Some (Write_snapshot_metadata
                                                       (snapshot earlier)
                                                       results
                                                       expected
                                                       existing
                                                       metas
                                                       {})"
            by blast
          from facts(3)[unfolded link_finalize_slot_def, rule_format, OF position] idle
          show False by (auto simp: finalize_position_emitting_def finalize_position_snapshot_def)
        qed
      qed
    qed
  qed
  have p_hyp: "\<And>before entry after. entries (system_sip sys') = before @ entry # after
      \<Longrightarrow> snapshot entry \<in> protected_snapshots sys'
      \<Longrightarrow> snapshot entry \<in> ?P
        \<or> (\<forall>earlier \<in> set before. success_keys earlier \<inter> success_keys entry = {})"
  proof -
    fix before entry after
    assume decomp: "entries (system_sip sys') = before @ entry # after"
      and member: "snapshot entry \<in> protected_snapshots sys'"
    from decomp have entry: "entry \<in> set (entries (system_sip sys'))" by simp
    from protected_step[OF reachable step entry member]
    show "snapshot entry \<in> ?P
          \<or> (\<forall>earlier \<in> set before. success_keys earlier \<inter> success_keys entry = {})"
    proof
      assume "snapshot entry \<in> ?P"
      then show ?thesis by simp
    next
      assume "system_takeover sys sys'
              \<and> takeover_allowed sys
              \<and> snapshot entry \<in> awaiting_snapshots sys"
      then have takeover: "system_takeover sys sys'" and allowed: "takeover_allowed sys"
        and awaiting: "snapshot entry \<in> awaiting_snapshots sys" by simp_all
      from awaiting obtain expected existing new_data where
        position: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                   (snapshot entry)
                                                   expected
                                                   existing
                                                   new_data)"
        by (auto simp: awaiting_snapshots_def)
      from takeover have same: "entries (system_sip sys') = entries (system_sip sys)" by simp
      with decomp have decomp_old: "entries (system_sip sys) = before @ entry # after" by simp
      have "\<forall>earlier \<in> set before. \<forall>key shard_gen earlier_gen.
              shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
              \<longrightarrow> shards earlier key \<noteq> Some (Shard_Snapshot_Status.Shard_success earlier_gen)"
        using allowed position decomp_old unfolding takeover_allowed_def by blast
      then show ?thesis by (auto simp: success_keys_def)
    qed
  qed
  have "entries_ordered
            (protected_snapshots sys')
            (finalizing_snapshots sys')
            (listed_snapshots sys')
            (system_sip sys')"
    by (rule entries_ordered_params[OF ordered1]) (use p_hyp fs_hyp in blast)
  then show ?thesis by (simp add: agree_ordered_def)
qed


section \<open>The agreement holds in every reachable state\<close>

theorem data_agreement_reachable:
  assumes "system_reachable sys"
  shows "data_agreement sys"
  using assms
proof (induction rule: system.reachable.induct)
  case (reachable_initial state)
  then show ?case by (simp add: data_agreement_initial)
next
  case (reachable_step state state')
  then obtain participants where step: "system_step participants state state'"
    by (auto simp: system_any_step_def)
  from reachable_step have reachable: "system_reachable state" and agreement: "data_agreement state" by auto
  have reachable': "system_reachable state'"
    using reachable_step system.reachable.reachable_step by blast
  from agree_listing_step[OF reachable reachable' agreement step]
    agree_ordered_step[OF reachable reachable' agreement step]
  show ?case by (simp add: data_agreement_def)
qed

text \<open>
  The guard of @{const finalize_read_existing_data} always holds: when the finalize reads data that lists the
  snapshot it finalizes, the data lists the shard generations its entry names.
\<close>

theorem finalize_guard_implied:
  assumes "system_reachable sys"
    and "system_finalize sys = Some (Read_existing_data snapshot_id results expected)"
    and "if expected = empty_repo_gen then existing = empty_repository_data
         else \<exists>repository_store'. (Blob_content (Repository_data_blob existing), repository_store')
                \<in> read_blob (Index_generation_blob expected) (system_store (system_common sys))"
    and "snapshot_id \<in> snapshots existing"
  shows "results_listed existing results"
proof -
  note facts = agree_facts[OF assms(1)]
  from data_agreement_reachable[OF assms(1)] have listed: "agree_listed sys" by (simp add: data_agreement_def)
  have "repository_data_at (system_store (system_common sys)) expected = Some existing"
    using assms(3) by (cases "expected = empty_repo_gen")
       (auto simp: repository_data_at_def read_blob_def split: option.splits)
  then have play: "existing \<in> data_play sys" by (auto simp: data_play_def)
  from facts(6)[unfolded link_finalize_results_def, rule_format, OF assms(2)]
  obtain entry where "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id"
    "entry_shard_results entry = results"
    by (auto simp: finalize_position_results_def)
  with listed play assms(4) show ?thesis by (auto simp: agree_listed_def)
qed

end
