theory System_Concurrent_Safety
  imports "System_Delete_Safety"
begin

section \<open>Concurrent snapshots at the system layer: queueing, hand-over, serialised finalizes\<close>

text \<open>
  Several snapshots may be in progress on the same index. Each shard has one active shard snapshot
  at a time and the later ones are queued behind it in start order; a queued shard starts from the
  generation its predecessor reported; and the finalizes take the write slot one at a time. All of
  this is the guarantee of the master's component (SIP-G1, SIP-G2, SIP-G5) in every reachable state of
  the system (@{thm system_guarantee_holds_unconditional}), together with the links that tie the
  slot to the finalizer and the entries' shard chain to the stored shard generations.
\<close>

subsection \<open>Queueing per shard\<close>

definition is_active_status :: "Shard_Snapshot_Status.shard_snapshot_status \<Rightarrow> bool"
  where "is_active_status status = (case status of Shard_Snapshot_Status.Shard_init _ \<Rightarrow> True | _ \<Rightarrow> False)"

definition active_shard_snapshots :: "system \<Rightarrow> shard_key \<Rightarrow> nat"
  where "active_shard_snapshots sys key =
    length (filter is_active_status (chain key (entries (system_sip sys))))"

lemma sorted_active_count:
  assumes "sorted_wrt chain_before statuses"
  shows "length (filter is_active_status statuses) \<le> 1"
  using assms
proof (induction statuses)
  case Nil
  then show ?case by simp
next
  case (Cons status rest)
  then have related: "\<forall>next_status \<in> set rest. chain_before status next_status"
    and sorted: "sorted_wrt chain_before rest" by simp_all
  show ?case
  proof (cases "is_active_status status \<or> status = Shard_Snapshot_Status.Shard_queued")
    case True
    with related have "\<forall>next_status \<in> set rest. next_status = Shard_Snapshot_Status.Shard_queued"
      by (auto simp: chain_before_def is_active_status_def split: Shard_Snapshot_Status.shard_snapshot_status.splits)
    then have "filter is_active_status rest = []"
      by (auto simp: filter_empty_conv is_active_status_def)
    then show ?thesis by (cases "is_active_status status") simp_all
  next
    case False
    with Cons.IH sorted show ?thesis by simp
  qed
qed

text \<open>
  SIP-G1 at the system layer: for every shard at most one shard snapshot is active (started and not
  reported) across all the entries, and every shard snapshot after an active or queued one, in start
  order, is queued.
\<close>

theorem at_most_one_active_shard_snapshot:
  assumes "system_reachable sys"
  shows "active_shard_snapshots sys key \<le> 1"
proof -
  from system_guarantee_holds_unconditional[OF assms]
  have "sip_guarantee (system_sip sys) ()"
    by (simp add: system_guarantee_def)
  then have "sorted_wrt chain_before (chain key (entries (system_sip sys)))"
    by (cases key) (simp add: sip_guarantee_def queueing_def shard_queueing_def)
  from sorted_active_count[OF this] show ?thesis by (simp add: active_shard_snapshots_def)
qed

theorem shard_snapshots_queued_behind_active:
  assumes "system_reachable sys"
    and "chain key (entries (system_sip sys)) = before @ status # after"
    and "is_active_status status \<or> status = Shard_Snapshot_Status.Shard_queued"
  shows "\<forall>next_status \<in> set after. next_status = Shard_Snapshot_Status.Shard_queued"
proof -
  from system_guarantee_holds_unconditional[OF assms(1)]
  have "sip_guarantee (system_sip sys) ()"
    by (simp add: system_guarantee_def)
  then have "sorted_wrt chain_before (chain key (entries (system_sip sys)))"
    by (cases key) (simp add: sip_guarantee_def queueing_def shard_queueing_def)
  with assms(2) have "\<forall>next_status \<in> set after. chain_before status next_status"
    by (simp add: sorted_wrt_append)
  with assms(3) show ?thesis
    by (auto simp: chain_before_def is_active_status_def split: Shard_Snapshot_Status.shard_snapshot_status.splits)
qed

subsection \<open>The generation hand-over\<close>

text \<open>
  SIP-G2 at the system layer: a shard snapshot that is active builds on the generation of the
  latest shard snapshot of the same shard that reported before it, or on the generation the master's
  copy of the repository data holds for the shard if none has. And the generations reported are
  fresh: the successes of a shard are in the order of the chain, and a generation a shard snapshot
  reports afresh differs from every generation used so far (@{const generations_fresh}).
\<close>

theorem generation_hand_over:
  assumes "system_reachable sys"
    and "chain key (entries (system_sip sys)) = before @ Shard_Snapshot_Status.Shard_init start_gen # after"
  shows "start_gen = latest_generation (repository_shard_generations (system_sip sys) key) before"
proof -
  from system_guarantee_holds_unconditional[OF assms(1)]
  have "sip_guarantee (system_sip sys) ()"
    by (simp add: system_guarantee_def)
  then have "generation_hand_over (system_sip sys)" by (simp add: sip_guarantee_def queueing_def)
  with assms(2) show ?thesis unfolding generation_hand_over_def by blast
qed

theorem shard_generations_fresh:
  assumes "system_reachable sys"
  shows "generations_fresh (used_generations sys) (system_sip sys)"
proof -
  from system_guarantee_and_live_set[OF assms] have "live_set sys" by blast
  then have "link_generations_chosen sys"
    by (simp add: live_set_def live_set_held_def live_set_base_def)
  then show ?thesis by (simp add: link_generations_chosen_def)
qed

subsection \<open>Serialised finalizes\<close>

text \<open>
  At most one finalize runs at a time: the finalizer has one position, a finalize that has not
  reported holds the write slot for its snapshot, the slot holds one write, and so no delete
  holds the slot while a finalize does. The finalize in the slot is for an entry that is completed
  and still in the entries, and a finalize that has reported is for a snapshot that has left the
  entries. A snapshot that has not been given the slot waits as an entry.
\<close>

theorem finalizes_serialised:
  assumes "system_reachable sys" and "system_finalize sys = Some position"
    and "\<not> finalize_position_emitting position"
  shows "\<exists>expected. write_task (system_sip sys) = Write_finalizing (finalize_position_snapshot position) expected"
    and "\<And>delete_position. system_delete sys = Some delete_position \<Longrightarrow> delete_position_emitting delete_position"
    and "\<And>expected. write_task (system_sip sys) = Write_finalizing (finalize_position_snapshot position) expected
           \<Longrightarrow> expected \<le> safe_generation (system_sip sys)
             \<and> (\<exists>entry \<in> set (entries (system_sip sys)).
                   snapshot entry = finalize_position_snapshot position \<and> completed entry)"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have live: "live_set sys" by blast
  then have slot: "link_finalize_slot sys" and delete_slot: "link_delete_slot sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def snapshot_links_def)
  from slot assms(2,3) show "\<exists>expected. write_task (system_sip sys) = Write_finalizing (finalize_position_snapshot position) expected"
    by (simp add: link_finalize_slot_def)
  then obtain expected where task: "write_task (system_sip sys) = Write_finalizing (finalize_position_snapshot position) expected" ..
  show "\<And>delete_position. system_delete sys = Some delete_position \<Longrightarrow> delete_position_emitting delete_position"
  proof (rule ccontr)
    fix delete_position
    assume "system_delete sys = Some delete_position" and "\<not> delete_position_emitting delete_position"
    with delete_slot task show False by (auto simp: link_delete_slot_def)
  qed
  from system_guarantee_holds_unconditional[OF assms(1)]
  have "sip_guarantee (system_sip sys) ()"
    by (simp add: system_guarantee_def)
  then have "write_slot_exclusion (system_sip sys)" by (simp add: sip_guarantee_def exclusion_def)
  then show "\<And>expected. write_task (system_sip sys) = Write_finalizing (finalize_position_snapshot position) expected
           \<Longrightarrow> expected \<le> safe_generation (system_sip sys)
             \<and> (\<exists>entry \<in> set (entries (system_sip sys)).
                   snapshot entry = finalize_position_snapshot position \<and> completed entry)"
    by (auto simp: write_slot_exclusion_def)
qed

subsection \<open>The consequence: finalized snapshots are restorable and no shard generation is lost\<close>

text \<open>
  With any number of snapshots in progress on the same indices, every snapshot that is finalized is
  restorable (@{thm created_snapshot_restorable}, which has no premise about the other snapshots),
  and the shard generations of the snapshots in progress form a chain: the shard generation a
  shard snapshot reports names a generation blob that lists its own files and extends the one
  before it, the generation of the latest earlier success of the shard or the master's generation
  for it (@{const link_shard_chain}). The shard generation of a later snapshot therefore contains the
  history of the earlier ones, and the finalize that publishes it loses none.
\<close>

theorem concurrent_snapshots_safe:
  assumes "system_reachable sys"
  shows "\<And>snapshot_id. finalized sys snapshot_id
           \<Longrightarrow> restorable
                 (system_store (system_common sys))
                 (safe_generation (system_sip sys))
                 snapshot_id"
    and "\<And>key before entry after shard_gen.
           entries (system_sip sys) = before @ entry # after
           \<Longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
           \<Longrightarrow> success_files (system_store (system_common sys)) key entry shard_gen
             \<and> generation_extends
                   (system_store (system_common sys))
                   key
                   (latest_generation (repository_shard_generations (system_sip sys) key) (chain key before))
                   shard_gen"
proof -
  show "\<And>snapshot_id. finalized sys snapshot_id
           \<Longrightarrow> restorable
                 (system_store (system_common sys))
                 (safe_generation (system_sip sys))
                 snapshot_id"
    using created_snapshot_restorable[OF assms] by blast
  from system_guarantee_and_live_set[OF assms] have "live_set sys" by blast
  then have chain: "link_shard_chain sys" by (simp add: live_set_def)
  fix key before entry after shard_gen
  assume split: "entries (system_sip sys) = before @ entry # after"
    and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  from chain have "shard_chain_ok
                       (system_store (system_common sys))
                       key
                       (repository_shard_generations (system_sip sys) key)
                       (entries (system_sip sys))"
    unfolding link_shard_chain_def by metis
  with split have "shard_chain_ok
                       (system_store (system_common sys))
                       key
                       (shard_chain_end
                            key
                            (repository_shard_generations (system_sip sys) key)
                            before)
                       (entry # after)"
    by (simp add: shard_chain_ok_append)
  with success show "success_files (system_store (system_common sys)) key entry shard_gen
                     \<and> generation_extends
                           (system_store (system_common sys))
                           key
                           (latest_generation (repository_shard_generations (system_sip sys) key) (chain key before))
                           shard_gen"
    by (simp add: shard_chain_end_latest)
qed

end
