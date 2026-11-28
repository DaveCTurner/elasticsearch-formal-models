theory Restore_Snapshot_Rely
  imports Restore_Snapshot_Contract
begin

section \<open>The environment keeps the restore's guarantee, and the footprint is stable\<close>

text \<open>
  The environment obligation of the framework: any step that satisfies the rely keeps the guarantee,
  whether or not the state is reachable. The local clause mentions only the local state, which an
  environment step leaves alone. The mixed clause (every blob a restore still relies on is present) is
  the first conjunct of the rely. The second conjunct (the shard-level @{text "snap-"} blobs a restore
  has still to read keep their content) is what makes the footprint itself stable: it depends on the
  store only through the data blobs those blobs name, so the footprint after an environment step that
  satisfies the rely is the footprint before it.
\<close>

lemma restore_protects_run:
  assumes "restore_runs local key = Some run"
  shows "restore_run_protects (restore_store shared) run \<subseteq> restore_protects local shared"
proof
  fix blob_name
  assume "blob_name \<in> restore_run_protects (restore_store shared) run"
  with assms show "blob_name \<in> restore_protects local shared"
    unfolding restore_protects_def by (intro UN_I[of key]) simp_all
qed

text \<open>A shard about to read its shard-level @{text "snap-"} blob has that blob in the footprint.\<close>

lemma restore_protects_load_blob:
  assumes "restore_runs local key = Some run"
    and "restore_pending_shard run (index, shard) = Some Load_shard_snapshot"
  shows "Shard_snapshot_blob index shard (restore_run_snapshot run) \<in> restore_protects local shared"
proof -
  have "Shard_snapshot_blob index shard (restore_run_snapshot run)
          \<in> restore_run_protects (restore_store shared) run"
    unfolding restore_run_protects_def
    by (intro UnI2 UN_I[of "(index, shard)"]) (simp_all add: assms(2) restore_shard_protects_def)
  with restore_protects_run[OF assms(1)] show ?thesis by blast
qed

lemma blob_children_same_blob:
  assumes "repository_store' blob_name = repository_store blob_name"
  shows "blob_children repository_store' blob_name = blob_children repository_store blob_name"
  using assms by (cases blob_name) (simp_all add: blob_children_def)

text \<open>
  A run's footprint depends on the store only through the shard-level @{text "snap-"} blobs of the
  shards that have not read theirs.
\<close>

lemma restore_run_protects_same:
  assumes "\<And>index shard. restore_pending_shard run (index, shard) = Some Load_shard_snapshot
             \<Longrightarrow> repository_store' (Shard_snapshot_blob index shard (restore_run_snapshot run))
                 = repository_store (Shard_snapshot_blob index shard (restore_run_snapshot run))"
  shows "restore_run_protects repository_store' run = restore_run_protects repository_store run"
proof -
  have "\<And>key. restore_shard_protects
                  repository_store'
                  (restore_run_snapshot run)
                  (fst key)
                  (snd key)
                  (restore_pending_shard run key)
              =
               restore_shard_protects
                   repository_store
                   (restore_run_snapshot run)
                   (fst key)
                   (snd key)
                   (restore_pending_shard run key)"
  proof -
    fix key
    show "restore_shard_protects
              repository_store'
              (restore_run_snapshot run)
              (fst key)
              (snd key)
              (restore_pending_shard run key)
          =
           restore_shard_protects
               repository_store
               (restore_run_snapshot run)
               (fst key)
               (snd key)
               (restore_pending_shard run key)"
    proof (cases "restore_pending_shard run key")
      case None
      then show ?thesis by (simp add: restore_shard_protects_def)
    next
      case (Some position)
      show ?thesis
      proof (cases position)
        case Load_shard_snapshot
        with Some assms[of "fst key" "snd key"]
        have "repository_store' (Shard_snapshot_blob (fst key) (snd key) (restore_run_snapshot run))
                = repository_store (Shard_snapshot_blob
                                        (fst key)
                                        (snd key)
                                        (restore_run_snapshot run))"
          by simp
        then have "blob_children repository_store'
                     (Shard_snapshot_blob (fst key) (snd key) (restore_run_snapshot run))
                   = blob_children repository_store
                     (Shard_snapshot_blob (fst key) (snd key) (restore_run_snapshot run))"
          by (rule blob_children_same_blob)
        with Some Load_shard_snapshot show ?thesis by (simp add: restore_shard_protects_def)
      next
        case (Restore_files outstanding)
        with Some show ?thesis by (simp add: restore_shard_protects_def)
      qed
    qed
  qed
  then show ?thesis by (simp add: restore_run_protects_def)
qed

text \<open>
  The footprint is stable under any step that satisfies the rely (D14): it is the same set after
  the step as before it.
\<close>

lemma restore_protects_stable_after_rely:
  assumes "restore_rely local shared shared'"
  shows "restore_protects local shared' = restore_protects local shared"
proof -
  from assms have unchanged: "rely_restore_shard_snapshots_unchanged local shared shared'"
    by (simp add: restore_rely_def)
  have "\<And>key. (case restore_runs local key of
                 None \<Rightarrow> {}
               | Some run \<Rightarrow> restore_run_protects (restore_store shared') run)
            = (case restore_runs local key of
                 None \<Rightarrow> {}
               | Some run \<Rightarrow> restore_run_protects (restore_store shared) run)"
  proof -
    fix key
    show "(case restore_runs local key of
             None \<Rightarrow> {}
           | Some run \<Rightarrow> restore_run_protects (restore_store shared') run)
          = (case restore_runs local key of
               None \<Rightarrow> {}
             | Some run \<Rightarrow> restore_run_protects (restore_store shared) run)"
    proof (cases "restore_runs local key")
      case None
      then show ?thesis by simp
    next
      case (Some run)
      have "restore_run_protects (restore_store shared') run
              = restore_run_protects (restore_store shared) run"
      proof (rule restore_run_protects_same)
        fix index shard
        assume "restore_pending_shard run (index, shard) = Some Load_shard_snapshot"
        from restore_protects_load_blob[OF Some this, of shared] unchanged
        show "restore_store shared' (Shard_snapshot_blob index shard (restore_run_snapshot run))
              = restore_store shared (Shard_snapshot_blob index shard (restore_run_snapshot run))"
          by (auto simp: rely_restore_shard_snapshots_unchanged_def)
      qed
      with Some show ?thesis by simp
    qed
  qed
  then show ?thesis by (simp add: restore_protects_def)
qed

lemma restore_protects_present_after_rely:
  assumes "restore_protects_present local shared" and "restore_rely local shared shared'"
  shows "restore_protects_present local shared'"
proof -
  from assms(2) have present: "rely_restore_protected_present local shared shared'"
    by (simp add: restore_rely_def)
  show ?thesis
    unfolding restore_protects_present_def restore_protects_stable_after_rely[OF assms(2)]
    using present by (auto simp: rely_restore_protected_present_def present_blobs_def)
qed

text \<open>The environment obligation: a step that satisfies the rely keeps the guarantee.\<close>

lemma restore_guarantee_after_rely:
  assumes "restore_guarantee local shared" and "restore_rely local shared shared'"
  shows "restore_guarantee local shared'"
  using assms restore_protects_present_after_rely
  by (auto simp: restore_guarantee_def)

end
