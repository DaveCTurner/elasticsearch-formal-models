theory Restore_Snapshot_Steps
  imports Restore_Snapshot_Rely
begin

section \<open>The restore rules keep the guarantee\<close>

text \<open>
  The local-step obligation of the framework, one lemma per rule. Each lemma assumes the guarantee
  before the step and proves it after. A step changes one restore only (the start adds one, the
  finish removes one) and leaves the blob container alone, so a restore's footprint can only shrink
  as it reads (D14): the blobs it still relies on are among those it relied on before. The start adds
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
  obtains (start) snapshot indices include_global_state expected where
    "event = Some (Restore_marker_sent (Restore_in_use snapshot))"
    "restore_start snapshot indices include_global_state expected local shared local' shared'"
  | (finish) key run where
    "event = Some (Restore_marker_sent (Restore_finish (restore_run_snapshot run)))"
    "restore_finish key local shared local' shared'" "restore_runs local key = Some run"
  | (snapshot_info) key where "event = None"
    "restore_read_snapshot_info key local shared local' shared'"
  | (global_metadata) key where "event = None"
    "restore_read_global_metadata key local shared local' shared'"
  | (index_metadata) key index where "event = None"
    "restore_read_index_metadata key index local shared local' shared'"
  | (start_shards) key where "event = None" "restore_start_shards key local shared local' shared'"
  | (shard_snapshot) key index shard where "event = None"
    "restore_read_shard_snapshot key index shard local shared local' shared'"
  | (data_blob) key index shard uuid where "event = None"
    "restore_read_data_blob key index shard uuid local shared local' shared'"
  using assms unfolding restore_step_def by blast

text \<open>RS-G1: no step changes the shared state, so none writes or removes a blob.\<close>

lemma restore_step_shared: "restore_step local shared event local' shared' \<Longrightarrow> shared' = shared"
  by (cases rule: restore_step_cases)
    (auto simp: restore_start_def restore_finish_def restore_read_snapshot_info_def
      restore_read_global_metadata_def restore_read_index_metadata_def restore_start_shards_def
      restore_read_shard_snapshot_def restore_read_data_blob_def restore_read_iff)

subsection \<open>The footprint of a step\<close>

lemma restore_index_metadata_blobs_mono:
  "indices \<subseteq> indices' \<Longrightarrow>
    restore_index_metadata_blobs repository_data snapshot indices
      \<subseteq> restore_index_metadata_blobs repository_data snapshot indices'"
  by (auto simp: restore_index_metadata_blobs_def)

lemma restore_index_metadata_blobs_empty [simp]:
  "restore_index_metadata_blobs repository_data snapshot {} = {}"
  by (simp add: restore_index_metadata_blobs_def)

text \<open>
  A move of the master from one position to another before the data nodes start leaves the shards
  where they are.
\<close>

lemma restore_pending_shard_master:
  assumes "restore_run_master run \<noteq> Restoring_shards" and "master \<noteq> Restoring_shards"
  shows "restore_pending_shard (run\<lparr>restore_run_master := master\<rparr>) = restore_pending_shard run"
  using assms by (auto simp: restore_pending_shard_def restore_shard_keys_def)

lemma restore_run_protects_master_move:
  assumes "restore_run_master run \<noteq> Restoring_shards" and "master \<noteq> Restoring_shards"
    and "restore_master_protects (run\<lparr>restore_run_master := master\<rparr>) \<subseteq> restore_master_protects run"
  shows "restore_run_protects repository_store (run\<lparr>restore_run_master := master\<rparr>)
           \<subseteq> restore_run_protects repository_store run"
  using assms restore_pending_shard_master[OF assms(1,2)]
  by (auto simp: restore_run_protects_def)

lemma restore_run_protects_read_snapshot_info:
  assumes "restore_run_master run = Read_snapshot_info"
  shows "restore_run_protects repository_store
           (run\<lparr>restore_run_master :=
                  (if restore_run_include_global_state run then Read_global_metadata
                   else Read_index_metadata (restore_run_indices run))\<rparr>)
         \<subseteq> restore_run_protects repository_store run"
proof (rule restore_run_protects_master_move)
  show "restore_run_master run \<noteq> Restoring_shards" using assms by simp
  show "(if restore_run_include_global_state run then Read_global_metadata
         else Read_index_metadata (restore_run_indices run)) \<noteq> Restoring_shards" by simp
  show "restore_master_protects
          (run\<lparr>restore_run_master :=
                 (if restore_run_include_global_state run then Read_global_metadata
                  else Read_index_metadata (restore_run_indices run))\<rparr>)
        \<subseteq> restore_master_protects run"
    using assms by (auto simp: restore_master_protects_def Let_def split: if_splits)
qed

lemma restore_run_protects_read_global_metadata:
  assumes "restore_run_master run = Read_global_metadata"
  shows "restore_run_protects repository_store
           (run\<lparr>restore_run_master := Read_index_metadata (restore_run_indices run)\<rparr>)
         \<subseteq> restore_run_protects repository_store run"
proof (rule restore_run_protects_master_move)
  show "restore_run_master run \<noteq> Restoring_shards" using assms by simp
  show "Read_index_metadata (restore_run_indices run) \<noteq> Restoring_shards" by simp
  show "restore_master_protects (run\<lparr>restore_run_master := Read_index_metadata (restore_run_indices run)\<rparr>)
        \<subseteq> restore_master_protects run"
    using assms by (auto simp: restore_master_protects_def Let_def)
qed

lemma restore_run_protects_read_index_metadata:
  assumes "restore_run_master run = Read_index_metadata outstanding"
  shows "restore_run_protects repository_store
           (run\<lparr>restore_run_master := Read_index_metadata (outstanding - {index})\<rparr>)
         \<subseteq> restore_run_protects repository_store run"
proof (rule restore_run_protects_master_move)
  show "restore_run_master run \<noteq> Restoring_shards" using assms by simp
  show "Read_index_metadata (outstanding - {index}) \<noteq> Restoring_shards" by simp
  show "restore_master_protects (run\<lparr>restore_run_master := Read_index_metadata (outstanding - {index})\<rparr>)
        \<subseteq> restore_master_protects run"
    using assms by (auto simp: restore_master_protects_def Let_def restore_index_metadata_blobs_def)
qed

text \<open>
  The data nodes start with every shard of the requested indices about to read its shard-level
  @{text "snap-"} blob, which is where the footprint already had them.
\<close>

lemma restore_run_protects_start_shards:
  assumes "restore_run_master run = Read_index_metadata {}"
  shows "restore_run_protects repository_store
           (run\<lparr>
             restore_run_master := Restoring_shards,
             restore_run_shards := (\<lambda>shard_key.
                                      if shard_key \<in> restore_shard_keys run then Some Load_shard_snapshot else None)
           \<rparr>)
         \<subseteq> restore_run_protects repository_store run"
proof -
  have pending: "\<And>shard_key. restore_pending_shard
          (run\<lparr>
            restore_run_master := Restoring_shards,
            restore_run_shards := (\<lambda>shard_key.
                                     if shard_key \<in> restore_shard_keys run then Some Load_shard_snapshot else None)
          \<rparr>)
          shard_key = restore_pending_shard run shard_key"
    using assms by (auto simp: restore_pending_shard_def restore_shard_keys_def)
  show ?thesis
    using assms pending
    by (auto simp: restore_run_protects_def restore_master_protects_def Let_def)
qed

text \<open>The master's footprint does not depend on the shards' positions or on the ghost.\<close>

lemma restore_master_protects_shards [simp]:
  "restore_master_protects (run\<lparr>restore_run_shards := shards\<rparr>) = restore_master_protects run"
  unfolding restore_master_protects_def by (simp add: Let_def split: restore_master_position.splits)

lemma restore_master_protects_named [simp]:
  "restore_master_protects (run\<lparr>restore_run_named := named\<rparr>) = restore_master_protects run"
  unfolding restore_master_protects_def by (simp add: Let_def split: restore_master_position.splits)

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

subsection \<open>The footprint of a restore at its start is present\<close>

lemma restore_new_run_protects_present:
  assumes "restorable_data repository_store repository_data snapshot"
  shows "restore_run_protects repository_store
           (restore_new_run snapshot repository_data include_global_state indices)
         \<subseteq> present_blobs repository_store"
proof -
  from assms have references: "snapshot_references repository_data snapshot \<subseteq> present_blobs repository_store"
    and shards: "\<And>index shard. (index, shard) \<in> snapshot_shards repository_data snapshot
                   \<Longrightarrow> shard_snapshot_blob_ok repository_store index shard snapshot"
    by (auto simp: restorable_data_def)
  show ?thesis
    unfolding restore_run_protects_def
  proof (intro Un_least subsetI)
    fix blob_name
    assume "blob_name \<in> restore_master_protects
              (restore_new_run snapshot repository_data include_global_state indices)"
    then have "blob_name \<in> snapshot_references repository_data snapshot"
      by (auto simp: restore_master_protects_def Let_def restore_new_run_def restore_index_metadata_blobs_def
          snapshot_references_def split: if_splits)
    with references show "blob_name \<in> present_blobs repository_store" by blast
  next
    fix blob_name
    assume "blob_name \<in> (\<Union>key.
                              restore_shard_protects
                              repository_store
                              (restore_run_snapshot
                                (restore_new_run
                                     snapshot
                                     repository_data
                                     include_global_state
                                     indices))
                              (fst key)
                              (snd key)
                              (restore_pending_shard
                                (restore_new_run
                                     snapshot
                                     repository_data
                                     include_global_state
                                     indices) key))"
    then obtain index shard where member:
      "blob_name \<in> restore_shard_protects
                       repository_store
                       snapshot
                       index
                       shard
                       (restore_pending_shard
                         (restore_new_run snapshot repository_data include_global_state indices)
                         (index, shard))"
      by (auto simp: restore_new_run_def)
    show "blob_name \<in> present_blobs repository_store"
    proof (cases "(index, shard) \<in> snapshot_shards repository_data snapshot \<and> index \<in> indices")
      case True
      with member have "blob_name \<in> insert (Shard_snapshot_blob index shard snapshot)
                          (blob_children repository_store (Shard_snapshot_blob index shard snapshot))"
        by (simp add: restore_pending_shard_def restore_new_run_def restore_shard_keys_def
            restore_shard_protects_def)
      with shard_snapshot_blob_ok_closure[OF shards] True
      show ?thesis by blast
    next
      case False
      with member show ?thesis
        by (simp add: restore_pending_shard_def restore_new_run_def restore_shard_keys_def
            restore_shard_protects_def)
    qed
  qed
qed

subsection \<open>Well-formed restores\<close>

lemma restore_runs_wellformed_update:
  assumes "restore_runs_wellformed local" and "restore_run_wellformed run'"
    and "restore_runs local' = (restore_runs local)(key \<mapsto> run')"
  shows "restore_runs_wellformed local'"
  using assms by (auto simp: restore_runs_wellformed_def split: if_splits)

lemma restore_runs_wellformed_remove:
  assumes "restore_runs_wellformed local"
    and "restore_runs local' = (restore_runs local)(key := None)"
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

lemma restore_read_snapshot_info_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_read_snapshot_info key local shared local' shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) obtain run content where has_run: "restore_runs local key = Some run"
    and position: "restore_run_master run = Read_snapshot_info"
    and read: "restore_read (Snapshot_info_blob (restore_run_snapshot run)) content shared shared'"
    and local': "local' = local\<lparr>
                            restore_runs := (restore_runs local)
                              (key \<mapsto> run\<lparr>
                                 restore_run_master :=
                                   (if restore_run_include_global_state run then Read_global_metadata
                                    else Read_index_metadata (restore_run_indices run))
                               \<rparr>)
                          \<rparr>"
    by (auto simp: restore_read_snapshot_info_def)
  from read have shared': "shared' = shared" by (simp add: restore_read_iff)
  show ?thesis
  proof (rule restore_guarantee_one_run[OF assms(1) shared', where key = key])
    show "\<And>other. other \<noteq> key \<Longrightarrow> restore_runs local' other = restore_runs local other"
      using local' by simp
  next
    fix run'
    assume "restore_runs local' key = Some run'"
    with local' have run': "run' = run\<lparr>restore_run_master :=
                                   (if restore_run_include_global_state run then Read_global_metadata
                                    else Read_index_metadata (restore_run_indices run))\<rparr>"
      by simp
    show "\<exists>run. restore_runs local key = Some run
                \<and> (restore_run_wellformed run \<longrightarrow> restore_run_wellformed run')
                \<and> (restore_run_wellformed run \<longrightarrow>
                     restore_run_protects (restore_store shared) run'
                       \<subseteq> restore_run_protects (restore_store shared) run)"
      using has_run run' position restore_run_protects_read_snapshot_info
      by (auto simp: restore_run_wellformed_def split: if_splits)
  qed
qed

lemma restore_read_global_metadata_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_read_global_metadata key local shared local' shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) obtain run content where has_run: "restore_runs local key = Some run"
    and position: "restore_run_master run = Read_global_metadata"
    and read: "restore_read (Global_metadata_blob (restore_run_snapshot run)) content shared shared'"
    and local': "local' = local\<lparr>
                            restore_runs := (restore_runs local)
                              (key \<mapsto> run\<lparr>restore_run_master := Read_index_metadata (restore_run_indices run)\<rparr>)
                          \<rparr>"
    by (auto simp: restore_read_global_metadata_def)
  from read have shared': "shared' = shared" by (simp add: restore_read_iff)
  show ?thesis
  proof (rule restore_guarantee_one_run[OF assms(1) shared', where key = key])
    show "\<And>other. other \<noteq> key \<Longrightarrow> restore_runs local' other = restore_runs local other"
      using local' by simp
  next
    fix run'
    assume "restore_runs local' key = Some run'"
    with local' have run': "run' = run\<lparr>restore_run_master := Read_index_metadata (restore_run_indices run)\<rparr>"
      by simp
    show "\<exists>run. restore_runs local key = Some run
                \<and> (restore_run_wellformed run \<longrightarrow> restore_run_wellformed run')
                \<and> (restore_run_wellformed run \<longrightarrow>
                     restore_run_protects (restore_store shared) run'
                       \<subseteq> restore_run_protects (restore_store shared) run)"
      using has_run run' position restore_run_protects_read_global_metadata
      by (auto simp: restore_run_wellformed_def)
  qed
qed

lemma restore_read_index_metadata_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_read_index_metadata key index local shared local' shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) obtain run outstanding uuid content where has_run: "restore_runs local key = Some run"
    and position: "restore_run_master run = Read_index_metadata outstanding"
    and read: "restore_read (Index_metadata_blob index uuid) content shared shared'"
    and local': "local' = local\<lparr>
                            restore_runs := (restore_runs local)
                              (key \<mapsto> run\<lparr>restore_run_master := Read_index_metadata (outstanding - {index})\<rparr>)
                          \<rparr>"
    by (auto simp: restore_read_index_metadata_def)
  from read have shared': "shared' = shared" by (simp add: restore_read_iff)
  show ?thesis
  proof (rule restore_guarantee_one_run[OF assms(1) shared', where key = key])
    show "\<And>other. other \<noteq> key \<Longrightarrow> restore_runs local' other = restore_runs local other"
      using local' by simp
  next
    fix run'
    assume "restore_runs local' key = Some run'"
    with local' have run': "run' = run\<lparr>restore_run_master := Read_index_metadata (outstanding - {index})\<rparr>"
      by simp
    show "\<exists>run. restore_runs local key = Some run
                \<and> (restore_run_wellformed run \<longrightarrow> restore_run_wellformed run')
                \<and> (restore_run_wellformed run \<longrightarrow>
                     restore_run_protects (restore_store shared) run'
                       \<subseteq> restore_run_protects (restore_store shared) run)"
      using has_run run' position restore_run_protects_read_index_metadata
      by (auto simp: restore_run_wellformed_def)
  qed
qed

lemma restore_start_shards_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_start_shards key local shared local' shared'"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
proof -
  from assms(2) obtain run where has_run: "restore_runs local key = Some run"
    and position: "restore_run_master run = Read_index_metadata {}"
    and shared': "shared' = shared"
    and local': "local' = local\<lparr>
                            restore_runs := (restore_runs local)
                              (key \<mapsto> run\<lparr>
                                restore_run_master := Restoring_shards,
                                restore_run_shards := (\<lambda>shard_key.
                                                         if shard_key \<in> restore_shard_keys run then Some Load_shard_snapshot
                                                         else None)
                              \<rparr>)
                          \<rparr>"
    by (auto simp: restore_start_shards_def)
  show ?thesis
  proof (rule restore_guarantee_one_run[OF assms(1) shared', where key = key])
    show "\<And>other. other \<noteq> key \<Longrightarrow> restore_runs local' other = restore_runs local other"
      using local' by simp
  next
    fix run'
    assume "restore_runs local' key = Some run'"
    with local' have run': "run' = run\<lparr>
      restore_run_master := Restoring_shards,
      restore_run_shards := (\<lambda>shard_key.
                               if shard_key \<in> restore_shard_keys run then Some Load_shard_snapshot
                               else None)
    \<rparr>"
      by simp
    show "\<exists>run. restore_runs local key = Some run
                \<and> (restore_run_wellformed run \<longrightarrow> restore_run_wellformed run')
                \<and> (restore_run_wellformed run \<longrightarrow>
                     restore_run_protects (restore_store shared) run'
                       \<subseteq> restore_run_protects (restore_store shared) run)"
      using has_run run' position restore_run_protects_start_shards
      by (auto simp: restore_run_wellformed_def restore_shard_keys_def)
  qed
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

lemma restore_start_guarantee:
  assumes "restore_guarantee local shared"
    and "restore_start snapshot indices include_global_state expected local shared local' shared'"
  shows "restore_guarantee local' shared'"
proof -
  from assms(2) obtain key repository_data where fresh: "restore_runs local key = None"
    and restorable: "restorable_data (restore_store shared) repository_data snapshot"
    and indexed: "\<forall>index \<in> indices.
                    index_meta_data_generations repository_data snapshot index \<noteq> None"
    and shared': "shared' = shared"
    and local': "local' = local\<lparr>
                            restore_runs := (restore_runs local)
                              (key \<mapsto> restore_new_run
                                         snapshot
                                         repository_data
                                         include_global_state
                                         indices)
                          \<rparr>"
    by (auto simp: restore_start_def)
  from assms(1) have wellformed: "restore_runs_wellformed local"
    and present: "restore_protects_present local shared"
    by (simp_all add: restore_guarantee_def)
  have new_wellformed: "restore_run_wellformed
                          (restore_new_run snapshot repository_data include_global_state indices)"
    using indexed by (simp add: restore_run_wellformed_def restore_new_run_def)
  from restore_runs_wellformed_update[OF wellformed new_wellformed, where local' = local' and key = key]
    local'
  have "restore_runs_wellformed local'" by simp
  moreover have "restore_protects_present local' shared'"
  proof -
    from restore_protects_insert[OF fresh, where local' = local' and shared = shared
        and run' = "restore_new_run snapshot repository_data include_global_state indices"] local'
    have "restore_protects local' shared
            \<subseteq> restore_protects local shared
              \<union> restore_run_protects (restore_store shared)
                  (restore_new_run snapshot repository_data include_global_state indices)"
      by simp
    moreover have "restore_run_protects (restore_store shared)
                     (restore_new_run snapshot repository_data include_global_state indices)
                   \<subseteq> present_blobs (restore_store shared)"
      by (rule restore_new_run_protects_present[OF restorable])
    ultimately show ?thesis
      using present shared' by (auto simp: restore_protects_present_def)
  qed
  ultimately show ?thesis by (simp add: restore_guarantee_def)
qed

text \<open>
  Every step other than a start keeps the guarantee and does not grow the footprint (D14: the
  footprint only shrinks as the restores advance).
\<close>

lemma restore_step_guarantee_and_footprint:
  assumes "restore_guarantee local shared" and "restore_step local shared event local' shared'"
    and "\<And>snapshot. event \<noteq> Some (Restore_marker_sent (Restore_in_use snapshot))"
  shows "restore_guarantee local' shared'
         \<and> restore_protects local' shared' \<subseteq> restore_protects local shared"
  using assms(2)
proof (cases rule: restore_step_cases)
  case (start snapshot indices include_global_state expected)
  with assms(3) show ?thesis by blast
next
  case (finish key run)
  from restore_finish_guarantee[OF assms(1) finish(2)]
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
  case (start_shards key)
  from restore_start_shards_guarantee[OF assms(1) start_shards(2)]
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
    case (start snapshot indices include_global_state expected)
    with assms(1) show ?thesis by (blast intro: restore_start_guarantee)
  qed auto
next
  case False
  with restore_step_guarantee_and_footprint[OF assms]
  show ?thesis by blast
qed

end
