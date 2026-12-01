theory Agree
  imports "Snapshots.System_Restore_Safety"
begin

section \<open>The order of the entries and the shards they have finished\<close>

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
    let ?new = "\<lparr>snapshot = snapshot_id,
                 shards = \<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None,
                 repository_state_id = safe_generation state, aborted = False, clone_source = source\<rparr>"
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
         signature_order protected finalizing listed (entry_signature earlier) (entry_signature later)"
      "\<forall>later \<in> set after.
         signature_order protected finalizing listed (entry_signature entry) (entry_signature later)"
      "\<forall>earlier \<in> set before.
         signature_order protected finalizing listed (entry_signature earlier) (entry_signature entry)"
      by (auto simp: sorted_wrt_append)
    from update_shard_snapshot_status have ent: "entries state = before @ entry # after" by simp
    have later_keys: "\<forall>later \<in> set after. (index, shard) \<notin> success_keys later"
      using queueing_later_not_success[OF queueing ent init] by blast
    have updated_before: "\<forall>earlier \<in> set before.
            signature_order protected finalizing listed (entry_signature earlier) (entry_signature ?updated)"
      using parts(5) entry_unprotected by (auto simp: signature_order_def entry_signature_def)
    have updated_after: "\<forall>later \<in> set after.
            signature_order protected finalizing listed (entry_signature ?updated) (entry_signature later)"
    proof
      fix later
      assume "later \<in> set after"
      with parts(4) later_keys show "signature_order protected finalizing listed (entry_signature ?updated)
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
    from abort_sorted[OF sorted] delete_snapshots_add_to_waiting show ?thesis
      by (simp add: entries_ordered_def)
  next
    case (delete_snapshots_new_entry targets)
    from abort_sorted[OF sorted] delete_snapshots_new_entry show ?thesis
      by (simp add: entries_ordered_def)
  next
    case (delete_snapshots_aborted_only targets)
    from abort_sorted[OF sorted] delete_snapshots_aborted_only show ?thesis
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
    from sorted finalize_snapshot_failed have "sorted_wrt (signature_order protected finalizing listed)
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

end
