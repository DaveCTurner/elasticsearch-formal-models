theory System_Failed_Shards
  imports "System_Headline"
begin

section \<open>A failed or missing shard is never claimed\<close>

text \<open>
  A snapshot whose shard failed (@{text Shard_failed}) or was missing (@{text Shard_missing})
  finalizes as a partial snapshot: the master finalizes it with results for the shards that
  succeeded and none for the others. The finalizer therefore never holds a generation for a shard
  that did not report success, so no shard generation is recorded for it: the repository's
  generation of that shard is the last acknowledged one, and the blobs the failed shard snapshot
  left in the store are orphans that nothing references. The restorability of a finalized snapshot
  (@{thm created_snapshot_restorable}) is then restorability of the shards that succeeded.
\<close>

theorem failed_shard_not_claimed:
  assumes "system_reachable sys"
    and "system_finalize sys = Some position"
    and "finalize_position_results position = Some (snapshot_id, results)"
    and "entry \<in> set (entries (system_sip sys))" and "snapshot entry = snapshot_id"
    and "shards entry key = Some Shard_failed \<or> shards entry key = Some Shard_missing"
  shows "results key = None"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have guarantee: "system_guarantee sys" and live: "live_set sys"
    by blast+
  from live have results: "link_finalize_results sys"
    by (simp add: live_set_def live_set_held_def live_set_base_def)
  from results[unfolded link_finalize_results_def, rule_format, OF assms(2,3)]
  obtain other where other: "other \<in> set (entries (system_sip sys))" "snapshot other = snapshot_id"
    and "entry_shard_results other = results" by blast
  from guarantee have distinct: "distinct_snapshots (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  from distinct other assms(4,5) have "other = entry"
    unfolding distinct_snapshots_def by (metis distinct_map inj_on_def)
  with \<open>entry_shard_results other = results\<close> assms(6)
  show ?thesis
    by (auto simp: entry_shard_results_def)
qed

end
