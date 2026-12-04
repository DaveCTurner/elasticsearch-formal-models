theory Restore_Snapshot_Steps
  imports Restore_Snapshot_Rely
begin

section \<open>The restore rules keep the guarantee\<close>

text \<open>
  The local-step obligation of the framework, one lemma per rule. Each lemma assumes the guarantee
  before the step and proves it after. A step changes one restore only (the start adds one, the
  finish removes one) and leaves the blob container alone, so a restore's footprint can only shrink
  as it reads: the blobs it still relies on are among those it relied on before. The start adds
  the footprint of the new restore, which is present because the snapshot is restorable in the data
  the master resolved it in (RS-R1).
\<close>

subsection \<open>A read changes nothing\<close>

lemma restore_read_iff:
  "restore_read blob_name content shared shared'
    \<longleftrightarrow> restore_store shared blob_name = Some content \<and> shared' = shared"
proof
  assume "restore_read blob_name content shared shared'"
  then obtain repository_store' where
    "(Blob_content content, repository_store') \<in> read_blob blob_name (restore_store shared)"
    and shared': "shared' = shared\<lparr>restore_store := repository_store'\<rparr>"
    by (auto simp: restore_read_def)
  then have "restore_store shared blob_name = Some content" and "repository_store' = restore_store shared"
    by (auto simp: read_blob_def split: option.splits)
  with shared' show "restore_store shared blob_name = Some content \<and> shared' = shared" by simp
next
  assume "restore_store shared blob_name = Some content \<and> shared' = shared"
  then show "restore_read blob_name content shared shared'"
    by (simp add: restore_read_def read_blob_def)
qed

subsection \<open>The shape of a step\<close>

lemma restore_step_cases:
  assumes "restore_step local shared event local' shared'"
  obtains (marker) key run_key run where
    "restore_reads local key = Some run"
    "event = Some (Restore_marker_sent (Restore_in_use (restore_run_snapshot run)))"
    "restore_start_shards key run_key local shared local' shared'"
  | (finish) key run where
    "event = Some (Restore_marker_sent (Restore_finish (restore_run_snapshot run)))"
    "restore_finish key local shared local' shared'" "restore_runs local key = Some run"
  | (start) snapshot indices include_global_state expected where "event = None"
    "restore_start snapshot indices include_global_state expected local shared local' shared'"
  | (snapshot_info) key where "event = None"
    "restore_read_snapshot_info key local shared local' shared'"
  | (global_metadata) key where "event = None"
    "restore_read_global_metadata key local shared local' shared'"
  | (index_metadata) key index where "event = None"
    "restore_read_index_metadata key index local shared local' shared'"
  | (abandoned) key where "event = None" "restore_read_abandoned key local shared local' shared'"
  | (shard_snapshot) key index shard where "event = None"
    "restore_read_shard_snapshot key index shard local shared local' shared'"
  | (data_blob) key index shard uuid where "event = None"
    "restore_read_data_blob key index shard uuid local shared local' shared'"
  using assms unfolding restore_step_def
  by (elim disjE exE conjE) (blast+)

text \<open>RS-G1: no step changes the shared state, so none writes or removes a blob.\<close>

lemma restore_step_shared: "restore_step local shared event local' shared' \<Longrightarrow> shared' = shared"
  by (cases rule: restore_step_cases)
    (auto simp: restore_start_def restore_finish_def restore_read_snapshot_info_def
      restore_read_global_metadata_def restore_read_index_metadata_def restore_start_shards_def
      restore_read_abandoned_def restore_read_shard_snapshot_def restore_read_data_blob_def
      restore_read_iff)

subsection \<open>The footprint of a step\<close>

lemma restore_index_metadata_blobs_empty [simp]:
  "restore_index_metadata_blobs repository_data snapshot {} = {}"
  by (simp add: restore_index_metadata_blobs_def)

text \<open>The master's footprint does not depend on the shards' positions or on the ghost.\<close>

lemma restore_master_protects_shards [simp]:
  "restore_master_protects (run\<lparr>restore_run_shards := shards\<rparr>) = restore_master_protects run"
  unfolding restore_master_protects_def by (simp add: Let_def split: restore_master_position.splits)

lemma restore_master_protects_named [simp]:
  "restore_master_protects (run\<lparr>restore_run_named := named\<rparr>) = restore_master_protects run"
  unfolding restore_master_protects_def by (simp add: Let_def split: restore_master_position.splits)

lemma restore_shard_keys_master [simp]:
  "restore_shard_keys (run\<lparr>restore_run_master := master\<rparr>) = restore_shard_keys run"
  by (simp add: restore_shard_keys_def)

lemma restore_shard_keys_shards [simp]:
  "restore_shard_keys (run\<lparr>restore_run_shards := shards\<rparr>) = restore_shard_keys run"
  by (simp add: restore_shard_keys_def)

lemma restore_shard_keys_named [simp]:
  "restore_shard_keys (run\<lparr>restore_run_named := named\<rparr>) = restore_shard_keys run"
  by (simp add: restore_shard_keys_def)

text \<open>
  A shard that reads its shard-level @{text "snap-"} blob relies afterwards on the data blobs the
  blob named, which the footprint already held.
\<close>

lemma restore_run_protects_read_shard_snapshot:
  assumes "restore_run_shards run (index, shard) = Some Load_shard_snapshot"
    and "restore_run_master run = Restoring_shards"
    and "repository_store (Shard_snapshot_blob index shard (restore_run_snapshot run))
           = Some (Shard_snapshot_content files)"
  shows "restore_run_protects repository_store
           (run\<lparr>
             restore_run_shards := (restore_run_shards run)((index, shard) \<mapsto> Restore_files {uuid. Stored_file uuid \<in> files}),
             restore_run_named  := (restore_run_named run)((index, shard) := {uuid. Stored_file uuid \<in> files})
           \<rparr>)
         \<subseteq> restore_run_protects repository_store run"
proof
  fix blob_name
  assume member: "blob_name \<in> restore_run_protects repository_store
           (run\<lparr>
             restore_run_shards := (restore_run_shards run)((index, shard) \<mapsto> Restore_files {uuid. Stored_file uuid \<in> files}),
             restore_run_named  := (restore_run_named run)((index, shard) := {uuid. Stored_file uuid \<in> files})
           \<rparr>)"
  then consider (master) "blob_name \<in> restore_master_protects run"
    | (shards) key where "blob_name \<in> restore_shard_protects
                                          repository_store
                                          (restore_run_snapshot run)
                                          (fst key)
                                          (snd key)
                                          (restore_pending_shard
                                            (run\<lparr>
                                              restore_run_shards := (restore_run_shards run)
                                                                      ((index, shard) \<mapsto> Restore_files {uuid. Stored_file uuid \<in> files}),
                                              restore_run_named  := (restore_run_named run)
                                                                      ((index, shard) := {uuid. Stored_file uuid \<in> files})
                                            \<rparr>) key)"
    by (auto simp: restore_run_protects_def)
  then show "blob_name \<in> restore_run_protects repository_store run"
  proof cases
    case master
    then show ?thesis by (simp add: restore_run_protects_def)
  next
    case (shards key)
    show ?thesis
    proof (cases "key = (index, shard)")
      case True
      with shards assms(2) have "blob_name \<in> {Data_blob index shard uuid | uuid. Stored_file uuid \<in> files}"
        by (auto simp: restore_pending_shard_def restore_shard_protects_def)
      then have "blob_name \<in> blob_children repository_store
                   (Shard_snapshot_blob index shard (restore_run_snapshot run))"
        using assms(3) by (auto simp: blob_children_def stored_data_blobs_def)
      moreover from assms(1,2) have "restore_pending_shard run (index, shard) = Some Load_shard_snapshot"
        by (simp add: restore_pending_shard_def)
      ultimately show ?thesis
        unfolding restore_run_protects_def
        by (intro UnI2 UN_I[of "(index, shard)"]) (simp_all add: restore_shard_protects_def)
    next
      case False
      with shards assms(2) show ?thesis
        unfolding restore_run_protects_def
        by (intro UnI2 UN_I[of key]) (simp_all add: restore_pending_shard_def)
    qed
  qed
qed

lemma restore_run_protects_read_data_blob:
  assumes "restore_run_shards run (index, shard) = Some (Restore_files outstanding)"
    and "restore_run_master run = Restoring_shards"
  shows "restore_run_protects repository_store
           (run\<lparr>restore_run_shards :=
                  (restore_run_shards run)((index, shard) \<mapsto> Restore_files (outstanding - {uuid}))\<rparr>)
         \<subseteq> restore_run_protects repository_store run"
proof
  fix blob_name
  assume member: "blob_name \<in> restore_run_protects repository_store
           (run\<lparr>restore_run_shards :=
                  (restore_run_shards run)((index, shard) \<mapsto> Restore_files (outstanding - {uuid}))\<rparr>)"
  then consider (master) "blob_name \<in> restore_master_protects run"
    | (shards) key where "blob_name \<in> restore_shard_protects
                                          repository_store
                                          (restore_run_snapshot run)
                                          (fst key)
                                          (snd key)
                                          (restore_pending_shard
                                            (run\<lparr>restore_run_shards :=
                                                   (restore_run_shards run)
                                                     ((index, shard) \<mapsto> Restore_files (outstanding - {uuid}))\<rparr>) key)"
    by (auto simp: restore_run_protects_def)
  then show "blob_name \<in> restore_run_protects repository_store run"
  proof cases
    case master
    then show ?thesis by (simp add: restore_run_protects_def)
  next
    case (shards key)
    show ?thesis
    proof (cases "key = (index, shard)")
      case True
      with shards assms(2) have "blob_name \<in> {Data_blob index shard uuid' | uuid'. uuid' \<in> outstanding - {uuid}}"
        by (auto simp: restore_pending_shard_def restore_shard_protects_def)
      then have "blob_name \<in> {Data_blob index shard uuid' | uuid'. uuid' \<in> outstanding}" by blast
      moreover from assms have "restore_pending_shard run (index, shard) = Some (Restore_files outstanding)"
        by (simp add: restore_pending_shard_def)
      ultimately show ?thesis
        unfolding restore_run_protects_def
        by (intro UnI2 UN_I[of "(index, shard)"]) (simp_all add: restore_shard_protects_def)
    next
      case False
      with shards assms(2) show ?thesis
        unfolding restore_run_protects_def
        by (intro UnI2 UN_I[of key]) (simp_all add: restore_pending_shard_def)
    qed
  qed
qed

subsection \<open>The footprint of a restore at its marker is present\<close>

text \<open>
  When the marker task runs, the footprint of the new entry is what the data nodes will read: the
  shard-level @{text "snap-"} blobs of the shards of the requested indices and the data blobs they
  name. They are present when the snapshot is restorable in the data the master read.
\<close>

lemma restore_marked_run_protects_present:
  assumes "restorable_data repository_store (restore_run_data run) (restore_run_snapshot run)"
  shows "restore_run_protects repository_store (restore_marked_run run) \<subseteq> present_blobs repository_store"
proof -
  from assms have shards: "\<And>index shard. (index, shard) \<in> snapshot_shards (restore_run_data run) (restore_run_snapshot run)
                   \<Longrightarrow> shard_snapshot_blob_ok repository_store index shard (restore_run_snapshot run)"
    by (auto simp: restorable_data_def)
  show ?thesis
    unfolding restore_run_protects_def
  proof (intro Un_least subsetI)
    fix blob_name
    assume "blob_name \<in> restore_master_protects (restore_marked_run run)"
    then show "blob_name \<in> present_blobs repository_store"
      by (simp add: restore_master_protects_def restore_marked_run_def)
  next
    fix blob_name
    assume "blob_name \<in> (\<Union>key.
                              restore_shard_protects
                              repository_store
                              (restore_run_snapshot (restore_marked_run run))
                              (fst key)
                              (snd key)
                              (restore_pending_shard (restore_marked_run run) key))"
    then obtain index shard where member:
      "blob_name \<in> restore_shard_protects
                       repository_store
                       (restore_run_snapshot run)
                       index
                       shard
                       (restore_pending_shard (restore_marked_run run) (index, shard))"
      by (auto simp: restore_marked_run_def)
    show "blob_name \<in> present_blobs repository_store"
    proof (cases "(index, shard) \<in> restore_shard_keys run")
      case True
      with member have "blob_name \<in> insert (Shard_snapshot_blob
                                                index
                                                shard
                                                (restore_run_snapshot run))
                          (blob_children repository_store
                             (Shard_snapshot_blob index shard (restore_run_snapshot run)))"
        by (simp add: restore_pending_shard_def restore_marked_run_def restore_shard_protects_def)
      moreover from True have "(index, shard) \<in> snapshot_shards (restore_run_data run) (restore_run_snapshot run)"
        by (simp add: restore_shard_keys_def)
      ultimately show ?thesis using shard_snapshot_blob_ok_closure[OF shards] by blast
    next
      case False
      with member show ?thesis
        by (simp add: restore_pending_shard_def restore_marked_run_def restore_shard_protects_def)
    qed
  qed
qed

subsection \<open>Well-formed restores\<close>

lemma restore_runs_wellformed_update:
  assumes "restore_runs_wellformed local" and "restore_run_wellformed run'"
    and "restore_runs local' = (restore_runs local)(key \<mapsto> run')"
  shows "restore_runs_wellformed local'"
  using assms by (auto simp: restore_runs_wellformed_def split: if_splits)

subsection \<open>The footprint of the restores in flight\<close>

text \<open>
  If every restore other than one is unchanged, and the one that changes has afterwards a footprint
  within what it had before (or is gone), the footprint of the restores in flight has not grown.
\<close>

lemma restore_protects_mono:
  assumes others: "\<And>other. other \<noteq> key \<Longrightarrow> restore_runs local' other = restore_runs local other"
    and replaced: "\<And>run'. restore_runs local' key = Some run' \<Longrightarrow>
      \<exists>run. restore_runs local key = Some run
            \<and> restore_run_protects (restore_store shared) run'
                \<subseteq> restore_run_protects (restore_store shared) run"
  shows "restore_protects local' shared \<subseteq> restore_protects local shared"
proof
  fix blob_name
  assume "blob_name \<in> restore_protects local' shared"
  then obtain other run' where has_run: "restore_runs local' other = Some run'"
    and member: "blob_name \<in> restore_run_protects (restore_store shared) run'"
    unfolding restore_protects_def by (auto split: option.splits)
  show "blob_name \<in> restore_protects local shared"
  proof (cases "other = key")
    case True
    with has_run replaced obtain run where "restore_runs local key = Some run"
      and "restore_run_protects (restore_store shared) run'
             \<subseteq> restore_run_protects (restore_store shared) run"
      by blast
    with member True show ?thesis using restore_protects_run by blast
  next
    case False
    with others has_run have "restore_runs local other = Some run'" by simp
    with member show ?thesis using restore_protects_run by blast
  qed
qed

text \<open>A start adds the footprint of the new restore and nothing else.\<close>

lemma restore_protects_insert:
  assumes "restore_runs local key = None"
    and "restore_runs local' = (restore_runs local)(key \<mapsto> run')"
  shows "restore_protects local' shared
           \<subseteq> restore_protects local shared \<union> restore_run_protects (restore_store shared) run'"
proof
  fix blob_name
  assume "blob_name \<in> restore_protects local' shared"
  then obtain other run where has_run: "restore_runs local' other = Some run"
    and member: "blob_name \<in> restore_run_protects (restore_store shared) run"
    unfolding restore_protects_def by (auto split: option.splits)
  show "blob_name \<in> restore_protects local shared \<union> restore_run_protects (restore_store shared) run'"
  proof (cases "other = key")
    case True
    with has_run assms(2) have "run = run'" by simp
    with member show ?thesis by blast
  next
    case False
    with has_run assms(2) have "restore_runs local other = Some run" by simp
    with member show ?thesis using restore_protects_run by blast
  qed
qed

subsection \<open>The guarantee after each rule\<close>

text \<open>
  A rule that changes one restore, leaves the shared state alone and does not grow that restore's
  footprint keeps the guarantee, provided the restore stays well formed.
\<close>

lemma restore_guarantee_one_run:
  assumes guarantee: "restore_guarantee local shared"
    and shared: "shared' = shared"
    and others: "\<And>other. other \<noteq> key \<Longrightarrow> restore_runs local' other = restore_runs local other"
    and replaced: "\<And>run'. restore_runs local' key = Some run' \<Longrightarrow>
      \<exists>run. restore_runs local key = Some run
            \<and> (restore_run_wellformed run \<longrightarrow> restore_run_wellformed run')
            \<and> (restore_run_wellformed run \<longrightarrow>
                 restore_run_protects (restore_store shared) run'
                   \<subseteq> restore_run_protects (restore_store shared) run)"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from guarantee have wellformed: "restore_runs_wellformed local"
    and present: "restore_protects_present local shared"
    by (simp_all add: restore_guarantee_def)
  have "restore_runs_wellformed local'"
    unfolding restore_runs_wellformed_def
  proof (intro allI impI)
    fix other run'
    assume has_run: "restore_runs local' other = Some run'"
    show "restore_run_wellformed run'"
    proof (cases "other = key")
      case True
      with has_run replaced obtain run where "restore_runs local key = Some run"
        and "restore_run_wellformed run \<longrightarrow> restore_run_wellformed run'"
        by blast
      with wellformed show ?thesis by (auto simp: restore_runs_wellformed_def)
    next
      case False
      with others has_run wellformed show ?thesis by (auto simp: restore_runs_wellformed_def)
    qed
  qed
  moreover have "restore_protects local' shared \<subseteq> restore_protects local shared"
  proof (rule restore_protects_mono[where key = key])
    show "\<And>other. other \<noteq> key \<Longrightarrow> restore_runs local' other = restore_runs local other" by fact
  next
    fix run'
    assume has_run: "restore_runs local' key = Some run'"
    with replaced obtain run where has_old: "restore_runs local key = Some run"
      and "restore_run_wellformed run \<longrightarrow>
             restore_run_protects (restore_store shared) run'
               \<subseteq> restore_run_protects (restore_store shared) run"
      by blast
    moreover from has_old wellformed have "restore_run_wellformed run"
      by (auto simp: restore_runs_wellformed_def)
    ultimately show "\<exists>run. restore_runs local key = Some run
                           \<and> restore_run_protects (restore_store shared) run'
                               \<subseteq> restore_run_protects (restore_store shared) run"
      by blast
  qed
  ultimately show ?thesis
    using present shared by (auto simp: restore_guarantee_def restore_protects_present_def)
qed

text \<open>
  A step that leaves the restores of @{const restore_runs} and the shared state alone keeps the
  guarantee and the footprint: the master's reads, a start and an abandoned read.
\<close>

lemma restore_guarantee_runs_same:
  assumes "restore_guarantee local shared" and "restore_runs local' = restore_runs local"
    and "shared' = shared"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
  using assms
  by (simp add: restore_guarantee_def restore_runs_wellformed_def restore_protects_present_def
      restore_protects_def)

lemma restore_read_snapshot_info_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_read_snapshot_info key local shared local' shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) have runs: "restore_runs local' = restore_runs local"
    by (auto simp: restore_read_snapshot_info_def)
  from assms(2) have shared: "shared' = shared"
    by (auto simp: restore_read_snapshot_info_def restore_read_iff)
  show ?thesis by (rule restore_guarantee_runs_same[OF assms(1) runs shared])
qed

lemma restore_read_global_metadata_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_read_global_metadata key local shared local' shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) have runs: "restore_runs local' = restore_runs local"
    by (auto simp: restore_read_global_metadata_def)
  from assms(2) have shared: "shared' = shared"
    by (auto simp: restore_read_global_metadata_def restore_read_iff)
  show ?thesis by (rule restore_guarantee_runs_same[OF assms(1) runs shared])
qed

lemma restore_read_index_metadata_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_read_index_metadata key index local shared local' shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) have runs: "restore_runs local' = restore_runs local"
    by (auto simp: restore_read_index_metadata_def)
  from assms(2) have shared: "shared' = shared"
    by (auto simp: restore_read_index_metadata_def restore_read_iff)
  show ?thesis by (rule restore_guarantee_runs_same[OF assms(1) runs shared])
qed

lemma restore_read_abandoned_guarantee:
  assumes "restore_guarantee local shared" and "restore_read_abandoned
                                                    key
                                                    local
                                                    shared
                                                    local'
                                                    shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) have runs: "restore_runs local' = restore_runs local" and shared: "shared' = shared"
    by (auto simp: restore_read_abandoned_def)
  show ?thesis by (rule restore_guarantee_runs_same[OF assms(1) runs shared])
qed

lemma restore_start_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_start snapshot indices include_global_state expected local shared local' shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) have runs: "restore_runs local' = restore_runs local" and shared: "shared' = shared"
    by (auto simp: restore_start_def)
  show ?thesis by (rule restore_guarantee_runs_same[OF assms(1) runs shared])
qed

text \<open>
  The marker task adds the footprint of the new entry, which is present because the snapshot is
  restorable in the data the master read (the guard), and nothing else.
\<close>

lemma restore_start_shards_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_start_shards key run_key local shared local' shared'"
  shows "restore_guarantee local' shared'"
proof -
  from assms(2) obtain run where restorable:
    "restorable_data (restore_store shared) (restore_run_data run) (restore_run_snapshot run)"
    and indexed: "\<forall>index \<in> restore_run_indices run.
                    index_meta_data_generations
                        (restore_run_data run)
                        (restore_run_snapshot run)
                        index \<noteq> None"
    and fresh: "restore_runs local run_key = None"
    and shared': "shared' = shared"
    and runs': "restore_runs local' = (restore_runs local)(run_key \<mapsto> restore_marked_run run)"
    by (auto simp: restore_start_shards_def)
  from assms(1) have wellformed: "restore_runs_wellformed local"
    and present: "restore_protects_present local shared"
    by (simp_all add: restore_guarantee_def)
  have new_wellformed: "restore_run_wellformed (restore_marked_run run)"
    using indexed by (auto simp: restore_run_wellformed_def restore_marked_run_def)
  from restore_runs_wellformed_update[OF wellformed new_wellformed runs']
  have "restore_runs_wellformed local'" .
  moreover have "restore_protects_present local' shared'"
  proof -
    from restore_protects_insert[OF fresh runs', where shared = shared]
    have "restore_protects local' shared
            \<subseteq> restore_protects local shared \<union> restore_run_protects (restore_store shared) (restore_marked_run run)"
      .
    moreover from restore_marked_run_protects_present[OF restorable]
    have "restore_run_protects (restore_store shared) (restore_marked_run run)
            \<subseteq> present_blobs (restore_store shared)" .
    ultimately show ?thesis
      using present shared' by (auto simp: restore_protects_present_def)
  qed
  ultimately show ?thesis by (simp add: restore_guarantee_def)
qed

lemma restore_read_shard_snapshot_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_read_shard_snapshot key index shard local shared local' shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) obtain run files where has_run: "restore_runs local key = Some run"
    and position: "restore_run_shards run (index, shard) = Some Load_shard_snapshot"
    and read: "restore_read
                   (Shard_snapshot_blob index shard (restore_run_snapshot run))
                   (Shard_snapshot_content files)
                   shared
                   shared'"
    and local': "local' = local\<lparr>
                            restore_runs := (restore_runs local)
                              (key \<mapsto> run\<lparr>
                                restore_run_shards := (restore_run_shards run)
                                                        ((index, shard) \<mapsto> Restore_files {uuid. Stored_file uuid \<in> files}),
                                restore_run_named  := (restore_run_named run)
                                                        ((index, shard) := {uuid. Stored_file uuid \<in> files})
                              \<rparr>)
                          \<rparr>"
    by (auto simp: restore_read_shard_snapshot_def)
  from read have shared': "shared' = shared"
    and content: "restore_store shared (Shard_snapshot_blob index shard (restore_run_snapshot run))
                    = Some (Shard_snapshot_content files)"
    by (simp_all add: restore_read_iff)
  show ?thesis
  proof (rule restore_guarantee_one_run[OF assms(1) shared', where key = key])
    show "\<And>other. other \<noteq> key \<Longrightarrow> restore_runs local' other = restore_runs local other"
      using local' by simp
  next
    fix run'
    assume "restore_runs local' key = Some run'"
    with local' have run': "run' = run\<lparr>
      restore_run_shards := (restore_run_shards run)
                              ((index, shard) \<mapsto> Restore_files {uuid. Stored_file uuid \<in> files}),
      restore_run_named  := (restore_run_named run)
                              ((index, shard) := {uuid. Stored_file uuid \<in> files})
    \<rparr>"
      by simp
    have master: "restore_run_wellformed run \<Longrightarrow> restore_run_master run = Restoring_shards"
      using position by (auto simp: restore_run_wellformed_def)
    have shrink: "restore_run_wellformed run \<Longrightarrow>
                  restore_run_protects (restore_store shared) run'
                    \<subseteq> restore_run_protects (restore_store shared) run"
    proof -
      assume wellformed: "restore_run_wellformed run"
      show ?thesis
        unfolding run'
        by (rule restore_run_protects_read_shard_snapshot
            [where repository_store = "restore_store shared", OF position master[OF wellformed] content])
    qed
    show "\<exists>run. restore_runs local key = Some run
                \<and> (restore_run_wellformed run \<longrightarrow> restore_run_wellformed run')
                \<and> (restore_run_wellformed run \<longrightarrow>
                     restore_run_protects (restore_store shared) run'
                       \<subseteq> restore_run_protects (restore_store shared) run)"
      using has_run run' position shrink
      by (auto simp: restore_run_wellformed_def split: if_splits)
  qed
qed

lemma restore_read_data_blob_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_read_data_blob key index shard uuid local shared local' shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) obtain run outstanding content where has_run: "restore_runs local key = Some run"
    and position: "restore_run_shards run (index, shard) = Some (Restore_files outstanding)"
    and read: "restore_read (Data_blob index shard uuid) content shared shared'"
    and local': "local' = local\<lparr>
                            restore_runs := (restore_runs local)
                              (key \<mapsto> run\<lparr>
                                 restore_run_shards :=
                                   (restore_run_shards run)
                                     ((index, shard) \<mapsto> Restore_files (outstanding - {uuid}))
                               \<rparr>)
                          \<rparr>"
    by (auto simp: restore_read_data_blob_def)
  from read have shared': "shared' = shared" by (simp add: restore_read_iff)
  show ?thesis
  proof (rule restore_guarantee_one_run[OF assms(1) shared', where key = key])
    show "\<And>other. other \<noteq> key \<Longrightarrow> restore_runs local' other = restore_runs local other"
      using local' by simp
  next
    fix run'
    assume "restore_runs local' key = Some run'"
    with local' have run': "run' = run\<lparr>
                                restore_run_shards :=
                                  (restore_run_shards run)
                                    ((index, shard) \<mapsto> Restore_files (outstanding - {uuid}))\<rparr>"
      by simp
    have master: "restore_run_wellformed run \<Longrightarrow> restore_run_master run = Restoring_shards"
      using position by (auto simp: restore_run_wellformed_def)
    have named: "restore_run_wellformed run \<Longrightarrow> outstanding \<subseteq> restore_run_named run (index, shard)"
      using position by (auto simp: restore_run_wellformed_def)
    have shrink: "restore_run_wellformed run \<Longrightarrow>
                  restore_run_protects (restore_store shared) run'
                    \<subseteq> restore_run_protects (restore_store shared) run"
    proof -
      assume wellformed: "restore_run_wellformed run"
      show ?thesis
        unfolding run'
        by (rule restore_run_protects_read_data_blob[OF position master[OF wellformed]])
    qed
    have wellformed_after: "restore_run_wellformed run \<Longrightarrow> restore_run_wellformed run'"
    proof -
      assume wellformed: "restore_run_wellformed run"
      from named[OF wellformed] have named_left:
        "outstanding - {uuid} \<subseteq> restore_run_named run (index, shard)" by blast
      from named[OF wellformed] master[OF wellformed] named_left
      show ?thesis
        using wellformed run' position
        by (auto simp: restore_run_wellformed_def split: if_splits restore_master_position.splits)
    qed
    show "\<exists>run. restore_runs local key = Some run
                \<and> (restore_run_wellformed run \<longrightarrow> restore_run_wellformed run')
                \<and> (restore_run_wellformed run \<longrightarrow>
                     restore_run_protects (restore_store shared) run'
                       \<subseteq> restore_run_protects (restore_store shared) run)"
      using has_run wellformed_after shrink by blast
  qed
qed

lemma restore_finish_guarantee:
  assumes "restore_guarantee local shared" and "restore_finish key local shared local' shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) obtain run where has_run: "restore_runs local key = Some run"
    and shared': "shared' = shared"
    and local': "local' = local\<lparr>restore_runs := (restore_runs local)(key := None)\<rparr>"
    by (auto simp: restore_finish_def)
  show ?thesis
  proof (rule restore_guarantee_one_run[OF assms(1) shared', where key = key])
    show "\<And>other. other \<noteq> key \<Longrightarrow> restore_runs local' other = restore_runs local other"
      using local' by simp
  next
    fix run'
    assume "restore_runs local' key = Some run'"
    with local' show "\<exists>run. restore_runs local key = Some run
                            \<and> (restore_run_wellformed run \<longrightarrow> restore_run_wellformed run')
                            \<and> (restore_run_wellformed run \<longrightarrow>
                                 restore_run_protects (restore_store shared) run'
                                   \<subseteq> restore_run_protects (restore_store shared) run)"
      by simp
  qed
qed

text \<open>
  Every step other than the marker task keeps the guarantee and does not grow the footprint (the
  footprint only shrinks as the restores advance).
\<close>

lemma restore_step_guarantee_and_footprint:
  assumes "restore_guarantee local shared" and "restore_step local shared event local' shared'"
    and "\<And>snapshot. event \<noteq> Some (Restore_marker_sent (Restore_in_use snapshot))"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
  using assms(2)
proof (cases rule: restore_step_cases)
  case (marker key run_key run)
  with assms(3) show ?thesis by blast
next
  case (finish key run)
  from restore_finish_guarantee[OF assms(1) finish(2)]
  show ?thesis .
next
  case (start snapshot indices include_global_state expected)
  from restore_start_guarantee[OF assms(1) start(2)]
  show ?thesis .
next
  case (snapshot_info key)
  from restore_read_snapshot_info_guarantee[OF assms(1) snapshot_info(2)]
  show ?thesis .
next
  case (global_metadata key)
  from restore_read_global_metadata_guarantee[OF assms(1) global_metadata(2)]
  show ?thesis .
next
  case (index_metadata key index)
  from restore_read_index_metadata_guarantee[OF assms(1) index_metadata(2)]
  show ?thesis .
next
  case (abandoned key)
  from restore_read_abandoned_guarantee[OF assms(1) abandoned(2)]
  show ?thesis .
next
  case (shard_snapshot key index shard)
  from restore_read_shard_snapshot_guarantee[OF assms(1) shard_snapshot(2)]
  show ?thesis .
next
  case (data_blob key index shard uuid)
  from restore_read_data_blob_guarantee[OF assms(1) data_blob(2)]
  show ?thesis .
qed

text \<open>The local-step obligation: every step keeps the guarantee.\<close>

lemma restore_step_guarantee:
  assumes "restore_guarantee local shared" and "restore_step local shared event local' shared'"
  shows "restore_guarantee local' shared'"
proof (cases "\<exists>snapshot. event = Some (Restore_marker_sent (Restore_in_use snapshot))")
  case True
  with assms(2) show ?thesis
  proof (cases rule: restore_step_cases)
    case (marker key run_key run)
    with assms(1) show ?thesis by (blast intro: restore_start_shards_guarantee)
  qed auto
next
  case False
  with restore_step_guarantee_and_footprint[OF assms]
  show ?thesis by blast
qed

end
