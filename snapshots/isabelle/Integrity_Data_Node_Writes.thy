theory Integrity_Data_Node_Writes
  imports Integrity_Snapshot_Shard
begin

section \<open>Preservation of the integrity invariant by the data node's writes\<close>

text \<open>
  The rules of @{text snapshotShard} that write a blob or report the result: the shard generation
  blob, the data blobs, the shard snapshot blob and the report to the master.
\<close>

lemma master_blob_not_shard: "master_blob blob_name \<Longrightarrow> blob_shard blob_name = None"
  by (cases blob_name) simp_all

text \<open>
  A write by the data node into the container of the shard at @{text key}, of a blob that is
  absent, moves that shard's record to @{text new}, which satisfies its clause. Every other
  record keeps its clause, since the blob is in a different container, and the clauses of the safe
  generation, of the master's finalize and of the cluster state are kept by the generic lemma
  @{text data_node_write_integrity}. The ownership clause of the new state is a premise, because
  the rules prove it in different ways.
\<close>

lemma integrity_invariant_data_node_write:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "blob_store state' = (blob_store state)(blob_name \<mapsto> content)"
    and "blob_store state blob_name = None"
    and "content_fits blob_name content"
    and "blob_shard blob_name = Some key"
    and "repository_metadata state' = repository_metadata state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "finalized state' = finalized state"
    and "in_flight state' = in_flight state"
    and "blob_overwritten state' = blob_overwritten state"
    and "shard_in_flight state' = (shard_in_flight state)(key \<mapsto> new)"
    and "shard_snapshot_integrity_at state' key new"
    and "snapshot_blobs_owned state'"
  shows "integrity_invariant state'"
proof -
  from assms(2) obtain
    shard0: "shard_snapshot_integrity state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  have not_master: "\<not> master_blob blob_name"
    using master_blob_not_shard assms(6) by auto
  have common: "safe_generation_intact state'
                \<and> generation_not_corrupted state'
                \<and> operation_integrity state'
                \<and> in_progress_integrity state'
                \<and> blobs_typed state'"
    by (rule data_node_write_integrity[OF assms(1,2,3,4,5) not_master assms(7,8,9,10)])
  have extends: "store_extends (blob_store state) (blob_store state')"
    using assms(3,4) store_extends_write by simp
  have shard': "shard_snapshot_integrity state'"
  proof (rule shard_snapshot_integrity_write_at[OF shard0 assms(12,13) extends assms(8)])
    fix other_name
    assume "blob_store state other_name = None" "blob_store state' other_name \<noteq> None"
    with assms(3) have "other_name = blob_name" by (auto split: if_splits)
    with assms(6) show "blob_shard other_name = Some key" by simp
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 assms(11) by (simp add: no_blob_overwrite_def)
  from common shard' assms(14) overwrite' show ?thesis
    by (blast intro: integrity_invariantI)
qed

text \<open>
  The new shard generation blob is written under a fresh UUID, so it creates a blob. It lists the
  history, whose data blobs are present, and the new files, which are outstanding and absent, again
  because their UUIDs are fresh.
\<close>

lemma write_shard_generation_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "write_shard_generation_blob state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot index shard history new reused new_files response repository_store' where
    in_flight: "shard_in_flight state (index, shard) = Some (Write_shard_generation_blob
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 history)"
    and fresh: "new \<notin> used_uuids state"
    and reused: "reused \<subseteq> listed_files history"
    and fresh_files: "data_file_uuid ` new_files \<inter> used_uuids state = {}"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob index shard new)
            (Shard_generation_content (with_added_snapshot
                                           history
                                           (snapshot_name_of snapshot)
                                           (reused \<union> new_files)))
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new
                                                  (reused \<union> new_files)
                                                  {uuid. Stored_file uuid \<in> new_files}),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_generation_blob index shard new) \<noteq> None),
      used_uuids       := used_uuids state \<union> insert new (data_file_uuid ` new_files)
    \<rparr>"
    by (auto simp: write_shard_generation_blob_def)
  from write_blob_overwrite[OF written]
  have store: "repository_store' = (blob_store state)
                  (Shard_generation_blob index shard new \<mapsto> Shard_generation_content (with_added_snapshot
                                                                                         history
                                                                                         (snapshot_name_of snapshot)
                                                                                         (reused \<union> new_files)))"
    by simp
  have absent: "blob_store state (Shard_generation_blob index shard new) = None"
    by (rule fresh_uuid_blob_absent[OF assms(1) fresh]) simp
  from assms(2) obtain
    shard0: "shard_snapshot_integrity state"
    and owned0: "snapshot_blobs_owned state"
    by (rule integrity_invariantE)
  from shard_snapshot_integrity_at_in_flight[OF shard0 in_flight]
  have old: "shard_pending state snapshot index shard
             \<and> stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs (blob_store state)"
    by (simp add: shard_snapshot_integrity_at_def)
  have store': "blob_store state' = (blob_store state)
        (Shard_generation_blob index shard new \<mapsto> Shard_generation_content (with_added_snapshot
                                                                               history
                                                                               (snapshot_name_of snapshot)
                                                                               (reused \<union> new_files)))"
    using state' store by simp
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store' absent store_extends_write by simp
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "finalized state' = finalized state" "in_flight state' = in_flight state" using state' by simp_all
  have position: "shard_position_integrity state' (Write_data_blobs
                                                       snapshot
                                                       index
                                                       shard
                                                       new
                                                       (reused \<union> new_files)
                                                       {uuid. Stored_file uuid \<in> new_files})"
  proof -
    have pending: "shard_pending state' snapshot index shard"
      using old state' by (simp add: shard_pending_def)
    have listed: "stored_data_blobs
                      index
                      shard
                      (listed_files
                         (with_added_snapshot
                              history
                              (snapshot_name_of snapshot)
                              (reused \<union> new_files)))
        \<subseteq> present_blobs (blob_store state')
           \<union> Data_blob index shard ` {uuid. Stored_file uuid \<in> new_files}"
    proof -
      have "listed_files
               (with_added_snapshot history (snapshot_name_of snapshot) (reused \<union> new_files))
            \<subseteq> listed_files history \<union> new_files"
        using listed_files_with_added_snapshot_subset[of history "snapshot_name_of snapshot"
            "reused \<union> new_files"] reused
        by blast
      then show ?thesis
        using old store_extends_present[OF extends]
        by (auto simp: stored_data_blobs_def subset_iff)
    qed
    have outstanding: "\<forall>uuid \<in> {uuid. Stored_file uuid \<in> new_files}.
        blob_store state' (Data_blob index shard uuid) = None"
    proof
      fix uuid
      assume "uuid \<in> {uuid. Stored_file uuid \<in> new_files}"
      then have "uuid \<notin> used_uuids state"
        using fresh_files by (auto simp: image_iff)
      from fresh_uuid_blob_absent[OF assms(1) this, of "Data_blob index shard uuid"]
      show "blob_store state' (Data_blob index shard uuid) = None" using store' by simp
    qed
    show ?thesis
      using pending listed outstanding store'
        listed_files_with_added_snapshot_files[of "reused \<union> new_files" history
          "snapshot_name_of snapshot"]
      by auto
  qed
  have owned': "snapshot_blobs_owned state'"
  proof (rule snapshot_blobs_owned_step[OF owned0 _ unchanged(1,2)])
    fix blob_name snapshot'
    assume "blob_snapshot blob_name = Some snapshot'"
    then show "blob_store state' blob_name = blob_store state blob_name"
      using store' by auto
  next
    show "in_flight state' = None \<Longrightarrow> in_flight state = None" using unchanged(3) by simp
  next
    fix other operation
    assume other: "shard_in_flight state other = Some operation" "shard_snapshot_written operation"
    then have "other \<noteq> (index, shard)" using in_flight by auto
    with other state' show "\<exists>operation'. shard_in_flight state' other = Some operation'
                                         \<and> shard_snapshot_target operation' = shard_snapshot_target operation
                                         \<and> shard_snapshot_written operation'"
      by auto
  qed
  show ?thesis
  proof (rule integrity_invariant_data_node_write[OF assms(1,2) store' absent _ _ _ _ _ _ _ _ _ owned'])
    show "content_fits (Shard_generation_blob index shard new)
            (Shard_generation_content (with_added_snapshot
                                           history
                                           (snapshot_name_of snapshot)
                                           (reused \<union> new_files)))"
      by (simp add: content_fits_def)
    show "blob_shard (Shard_generation_blob index shard new) = Some (index, shard)" by simp
    show "repository_metadata state' = repository_metadata state" using state' by simp
    show "snapshots_in_progress state' = snapshots_in_progress state" by (rule unchanged(1))
    show "finalized state' = finalized state" by (rule unchanged(2))
    show "in_flight state' = in_flight state" by (rule unchanged(3))
    show "blob_overwritten state' = blob_overwritten state" using state' absent by simp
    show "shard_in_flight state' = (shard_in_flight state)
            ((index, shard) \<mapsto> Write_data_blobs
                                  snapshot
                                  index
                                  shard
                                  new
                                  (reused \<union> new_files)
                                  {uuid. Stored_file uuid \<in> new_files})"
      using state' by simp
    show "shard_snapshot_integrity_at
              state'
              (index, shard)
              (Write_data_blobs
                   snapshot
                   index
                   shard
                   new
                   (reused \<union> new_files)
                   {uuid. Stored_file uuid \<in> new_files})"
      using position shard_record_own_shard_target[of "Write_data_blobs
                                                           snapshot
                                                           index
                                                           shard
                                                           new
                                                           (reused \<union> new_files)
                                                           {uuid. Stored_file uuid \<in> new_files}"
          snapshot index shard]
      by (simp add: shard_snapshot_integrity_at_def)
  qed
qed

text \<open>
  An upload writes one outstanding data blob, which is absent by the clause of the position. The
  blob leaves the outstanding set and enters the store, so the generation blob's listed data blobs
  stay present or outstanding.
\<close>

lemma write_data_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "write_data_blob state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot index shard new files outstanding uuid response repository_store' where
    in_flight: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 new
                                                                 files
                                                                 outstanding)"
    and member: "uuid \<in> outstanding"
    and written: "(response, repository_store') \<in>
        write_blob False (Data_blob index shard uuid) Data_content (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new
                                                  files
                                                  (outstanding - {uuid})),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Data_blob index shard uuid) \<noteq> None)
    \<rparr>"
    by (auto simp: write_data_blob_def)
  from write_blob_overwrite[OF written]
  have store: "repository_store' = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content)"
    by simp
  from assms(2) obtain
    shard0: "shard_snapshot_integrity state"
    and owned0: "snapshot_blobs_owned state"
    by (rule integrity_invariantE)
  from shard_snapshot_integrity_at_in_flight[OF shard0 in_flight]
  have old: "shard_pending state snapshot index shard
             \<and> (\<exists>entries. blob_store state (Shard_generation_blob index shard new)
                         = Some (Shard_generation_content entries)
                          \<and> files \<subseteq> listed_files entries
                          \<and> stored_data_blobs index shard (listed_files entries)
                            \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` outstanding)
             \<and> (\<forall>uuid \<in> outstanding. blob_store state (Data_blob index shard uuid) = None)"
    by (simp add: shard_snapshot_integrity_at_def)
  then have absent: "blob_store state (Data_blob index shard uuid) = None" using member by blast
  have store': "blob_store state' = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content)"
    using state' store by simp
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "finalized state' = finalized state" "in_flight state' = in_flight state" using state' by simp_all
  have position: "shard_position_integrity state' (Write_data_blobs
                                                       snapshot
                                                       index
                                                       shard
                                                       new
                                                       files
                                                       (outstanding - {uuid}))"
  proof -
    from old obtain entries where
      listed: "blob_store state (Shard_generation_blob index shard new)
               = Some (Shard_generation_content entries)"
      "files \<subseteq> listed_files entries"
      "stored_data_blobs index shard (listed_files entries)
       \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` outstanding"
      by blast
    have pending: "shard_pending state' snapshot index shard"
      using old state' by (simp add: shard_pending_def)
    have listed': "blob_store state' (Shard_generation_blob index shard new)
                   = Some (Shard_generation_content entries)"
      using listed(1) store' by simp
    have covered: "stored_data_blobs index shard (listed_files entries)
        \<subseteq> present_blobs (blob_store state')
           \<union> Data_blob index shard ` (outstanding - {uuid})"
    proof
      fix name
      assume "name \<in> stored_data_blobs index shard (listed_files entries)"
      with listed(3) have "name \<in> present_blobs (blob_store state)
                           \<or> name \<in> Data_blob index shard ` outstanding" by blast
      then show "name \<in> present_blobs (blob_store state')
                   \<union> Data_blob index shard ` (outstanding - {uuid})"
        using store' by (auto simp: present_blobs_def image_iff)
    qed
    have outstanding': "\<forall>other \<in> outstanding - {uuid}.
        blob_store state' (Data_blob index shard other) = None"
      using old store' by auto
    show ?thesis using pending listed' listed(2) covered outstanding' by auto
  qed
  have owned': "snapshot_blobs_owned state'"
  proof (rule snapshot_blobs_owned_step[OF owned0 _ unchanged(1,2)])
    fix blob_name snapshot'
    assume "blob_snapshot blob_name = Some snapshot'"
    then show "blob_store state' blob_name = blob_store state blob_name"
      using store' by auto
  next
    show "in_flight state' = None \<Longrightarrow> in_flight state = None" using unchanged(3) by simp
  next
    fix other operation
    assume other: "shard_in_flight state other = Some operation" "shard_snapshot_written operation"
    then have "other \<noteq> (index, shard)" using in_flight by auto
    with other state' show "\<exists>operation'. shard_in_flight state' other = Some operation'
                                         \<and> shard_snapshot_target operation' = shard_snapshot_target operation
                                         \<and> shard_snapshot_written operation'"
      by auto
  qed
  show ?thesis
  proof (rule integrity_invariant_data_node_write[OF assms(1,2) store' absent _ _ _ _ _ _ _ _ _ owned'])
    show "content_fits (Data_blob index shard uuid) Data_content" by (simp add: content_fits_def)
    show "blob_shard (Data_blob index shard uuid) = Some (index, shard)" by simp
    show "repository_metadata state' = repository_metadata state" using state' by simp
    show "snapshots_in_progress state' = snapshots_in_progress state" by (rule unchanged(1))
    show "finalized state' = finalized state" by (rule unchanged(2))
    show "in_flight state' = in_flight state" by (rule unchanged(3))
    show "blob_overwritten state' = blob_overwritten state" using state' absent by simp
    show "shard_in_flight state' = (shard_in_flight state)
            ((index, shard) \<mapsto> Write_data_blobs snapshot index shard new files (outstanding - {uuid}))"
      using state' by simp
    show "shard_snapshot_integrity_at
              state'
              (index, shard)
              (Write_data_blobs snapshot index shard new files (outstanding - {uuid}))"
      using position shard_record_own_shard_target[of "Write_data_blobs
                                                           snapshot
                                                           index
                                                           shard
                                                           new
                                                           files
                                                           (outstanding - {uuid})"
          snapshot index shard]
      by (simp add: shard_snapshot_integrity_at_def)
  qed
qed

text \<open>
  The shard-level @{text "snap-"} blob is absent: a blob of that name exists only for a shard that
  reported, a finalized snapshot, or a data node that has written it, and none holds here. Once it is
  written the shard snapshot is complete, since the generation blob lists the files it lists.
\<close>

lemma write_shard_snapshot_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "write_shard_snapshot_blob state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot index shard new files response repository_store' where
    in_flight: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 new
                                                                 files
                                                                 {})"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob index shard snapshot)
            (Shard_snapshot_content files)
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Report_shard_generation snapshot index shard new),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_snapshot_blob index shard snapshot) \<noteq> None)
    \<rparr>"
    by (auto simp: write_shard_snapshot_blob_def)
  from write_blob_overwrite[OF written]
  have store: "repository_store' = (blob_store state)
                  (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    by simp
  from assms(2) obtain
    shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and owned0: "snapshot_blobs_owned state"
    by (rule integrity_invariantE)
  from shard_snapshot_integrity_at_in_flight[OF shard0 in_flight]
  have old: "shard_pending state snapshot index shard
             \<and> (\<exists>entries. blob_store state (Shard_generation_blob index shard new)
                         = Some (Shard_generation_content entries)
                          \<and> files \<subseteq> listed_files entries
                          \<and> stored_data_blobs index shard (listed_files entries)
                            \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` {})"
    by (simp add: shard_snapshot_integrity_at_def)
  then obtain statuses previous entries where
    entry: "snapshots_in_progress state snapshot = Some statuses"
    and status: "statuses (index, shard) = Some (Shard_init previous)"
    and listed: "blob_store state (Shard_generation_blob index shard new)
                 = Some (Shard_generation_content entries)"
    "files \<subseteq> listed_files entries"
    "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs (blob_store state)"
    by (auto simp: shard_pending_def)
  have not_finalized: "snapshot \<notin> finalized state"
    using progress0 entry by (auto simp: in_progress_integrity_def)
  have absent: "blob_store state (Shard_snapshot_blob index shard snapshot) = None"
  proof (rule ccontr)
    assume "blob_store state (Shard_snapshot_blob index shard snapshot) \<noteq> None"
    from owned0[unfolded snapshot_blobs_owned_def, THEN conjunct2, THEN conjunct1,
        rule_format, OF this]
    show False using not_finalized entry status in_flight by auto
  qed
  have store': "blob_store state' = (blob_store state)
        (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    using state' store by simp
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store' absent store_extends_write by simp
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "finalized state' = finalized state" "in_flight state' = in_flight state" using state' by simp_all
  have position: "shard_position_integrity state' (Report_shard_generation snapshot index shard new)"
  proof -
    have pending: "shard_pending state' snapshot index shard"
      using entry status state' by (auto simp: shard_pending_def)
    have generation_ok: "shard_generation_blob_ok (blob_store state') index shard new"
      using listed store' store_extends_present[OF extends]
      by (auto simp: shard_generation_blob_ok_def)
    have snapshot_ok: "shard_snapshot_blob_ok (blob_store state') index shard snapshot"
      using listed store' store_extends_present[OF extends]
      by (auto simp: shard_snapshot_blob_ok_def stored_data_blobs_def subset_iff)
    show ?thesis using pending generation_ok snapshot_ok by simp
  qed
  have owned': "snapshot_blobs_owned state'"
  proof -
    from owned0 have
      part1: "\<forall>blob_name named. blob_store state blob_name \<noteq> None
          \<longrightarrow> blob_snapshot blob_name = Some named
          \<longrightarrow> named \<in> finalized state \<or> snapshots_in_progress state named \<noteq> None"
      and part2: "\<forall>index shard named.
          blob_store state (Shard_snapshot_blob index shard named) \<noteq> None
          \<longrightarrow> named \<in> finalized state
            \<or> (\<exists>statuses reported. snapshots_in_progress state named = Some statuses
                                   \<and> statuses (index, shard) = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state (index, shard) = Some operation
                           \<and> shard_snapshot_target operation = (named, index, shard)
                           \<and> shard_snapshot_written operation)"
      and part3: "in_flight state = None
          \<longrightarrow> (\<forall>snapshot. snapshots_in_progress state snapshot \<noteq> None
                \<longrightarrow> blob_store state (Snapshot_info_blob snapshot) = None
                  \<and> blob_store state (Global_metadata_blob snapshot) = None)"
      by (simp_all add: snapshot_blobs_owned_def)
    have part1': "\<forall>blob_name named. blob_store state' blob_name \<noteq> None
          \<longrightarrow> blob_snapshot blob_name = Some named
          \<longrightarrow> named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
    proof (intro allI impI)
      fix blob_name named
      assume present': "blob_store state' blob_name \<noteq> None"
        and named: "blob_snapshot blob_name = Some named"
      show "named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
      proof (cases "blob_name = Shard_snapshot_blob index shard snapshot")
        case True
        with named have "named = snapshot" by simp
        with entry unchanged(1) show ?thesis by simp
      next
        case False
        from store' have "blob_store state' blob_name = blob_store state blob_name"
          by (simp only: store') (rule fun_upd_other[OF False])
        with present' have "blob_store state blob_name \<noteq> None" by simp
        from part1[rule_format, OF this named] unchanged(1,2)
        show ?thesis by simp
      qed
    qed
    have part2': "\<forall>index' shard' named.
          blob_store state' (Shard_snapshot_blob index' shard' named) \<noteq> None
          \<longrightarrow> named \<in> finalized state'
            \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                   \<and> statuses (index', shard') = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state' (index', shard') = Some operation
                           \<and> shard_snapshot_target operation = (named, index', shard')
                           \<and> shard_snapshot_written operation)"
    proof (intro allI impI)
      fix index' shard' named
      assume present': "blob_store state' (Shard_snapshot_blob index' shard' named) \<noteq> None"
      show "named \<in> finalized state'
            \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                   \<and> statuses (index', shard') = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state' (index', shard') = Some operation
                           \<and> shard_snapshot_target operation = (named, index', shard')
                           \<and> shard_snapshot_written operation)"
      proof (cases "Shard_snapshot_blob index' shard' named
                    = Shard_snapshot_blob index shard snapshot")
        case True
        then show ?thesis using state' by auto
      next
        case False
        from store' have "blob_store state' (Shard_snapshot_blob index' shard' named)
                                 = blob_store state (Shard_snapshot_blob index' shard' named)"
          by (simp only: store') (rule fun_upd_other[OF False])
        with present' have "blob_store state (Shard_snapshot_blob index' shard' named) \<noteq> None"
          by simp
        from part2[rule_format, OF this]
        show ?thesis
        proof (elim disjE exE conjE)
          assume "named \<in> finalized state"
          then show ?thesis using unchanged(2) by simp
        next
          fix statuses' reported
          assume "snapshots_in_progress state named = Some statuses'"
            "statuses' (index', shard') = Some (Shard_success reported)"
          then show ?thesis using unchanged(1) by auto
        next
          fix operation
          assume "shard_in_flight state (index', shard') = Some operation"
            "shard_snapshot_target operation = (named, index', shard')"
            "shard_snapshot_written operation"
          then show ?thesis
            using state' in_flight by (cases "(index', shard') = (index, shard)") auto
        qed
      qed
    qed
    have part3': "in_flight state' = None
          \<longrightarrow> (\<forall>snapshot'. snapshots_in_progress state' snapshot' \<noteq> None
                \<longrightarrow> blob_store state' (Snapshot_info_blob snapshot') = None
                  \<and> blob_store state' (Global_metadata_blob snapshot') = None)"
      using part3 store' unchanged by auto
    from part1' part2' part3' show ?thesis by (simp add: snapshot_blobs_owned_def)
  qed
  show ?thesis
  proof (rule integrity_invariant_data_node_write[OF assms(1,2) store' absent _ _ _ _ _ _ _ _ _ owned'])
    show "content_fits (Shard_snapshot_blob index shard snapshot) (Shard_snapshot_content files)"
      by (simp add: content_fits_def)
    show "blob_shard (Shard_snapshot_blob index shard snapshot) = Some (index, shard)" by simp
    show "repository_metadata state' = repository_metadata state" using state' by simp
    show "snapshots_in_progress state' = snapshots_in_progress state" by (rule unchanged(1))
    show "finalized state' = finalized state" by (rule unchanged(2))
    show "in_flight state' = in_flight state" by (rule unchanged(3))
    show "blob_overwritten state' = blob_overwritten state" using state' absent by simp
    show "shard_in_flight state' = (shard_in_flight state)
            ((index, shard) \<mapsto> Report_shard_generation snapshot index shard new)"
      using state' by simp
    show "shard_snapshot_integrity_at
              state'
              (index, shard)
              (Report_shard_generation snapshot index shard new)"
      using position shard_record_own_shard_target[of "Report_shard_generation
                                                           snapshot
                                                           index
                                                           shard
                                                           new"
          snapshot index shard]
      by (simp add: shard_snapshot_integrity_at_def)
  qed
qed

end
