theory Integrity_Finalize
  imports Integrity_Data_Node_Writes
begin

section \<open>Preservation of the integrity invariant by the master\<close>

text \<open>
  The rules of the master's @{text finalizeSnapshot}, with the helper lemma about writes by the
  master.
\<close>

subsection \<open>Writes by the master\<close>

text \<open>
  A write of the master, which creates only blobs that the master names, keeps the clauses of the
  safe generation, of the data node's shard snapshot and of the snapshots in progress.
\<close>

lemma shard_snapshot_integrity_extends:
  assumes "shard_snapshot_integrity state"
    and "store_extends (blob_store state) (blob_store state')"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "shard_in_flight state' = shard_in_flight state"
    and "\<And>blob_name. blob_store state blob_name = None \<Longrightarrow> blob_store state' blob_name \<noteq> None
           \<Longrightarrow> master_blob blob_name"
  shows "shard_snapshot_integrity state'"
  unfolding shard_snapshot_integrity_def
proof (intro allI impI)
  fix operation
  assume "shard_in_flight state' = Some operation"
  with assms(4) have in_flight: "shard_in_flight state = Some operation" by simp
  with assms(1) have old: "shard_snapshot_integrity_at state operation"
    by (simp add: shard_snapshot_integrity_def)
  have present: "present_blobs (blob_store state) \<subseteq> present_blobs (blob_store state')"
    by (rule store_extends_present[OF assms(2)])
  show "shard_snapshot_integrity_at state' operation"
  proof (cases operation)
    case (Read_shard_generation snapshot index shard previous)
    with old show ?thesis
      using shard_generation_blob_ok_extends[OF assms(2)] assms(3)
      by (simp add: shard_pending_def)
  next
    case (Write_shard_generation_blob snapshot index shard history)
    with old show ?thesis using present assms(3) by (auto simp: shard_pending_def)
  next
    case (Write_data_blobs snapshot index shard new files outstanding)
    from old Write_data_blobs obtain listed where
      pending: "shard_pending state snapshot index shard"
      and content: "blob_store state (Shard_generation_blob index shard new)
                    = Some (Shard_generation_content listed)"
      and files: "files \<subseteq> listed"
      and covered: "stored_data_blobs index shard listed
                    \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` outstanding"
      and absent: "\<forall>uuid \<in> outstanding. blob_store state (Data_blob index shard uuid) = None"
      by auto
    from content assms(2) have content': "blob_store state' (Shard_generation_blob index shard new)
                                            = Some (Shard_generation_content listed)"
      by (simp add: store_extends_def)
    have absent': "\<forall>uuid \<in> outstanding. blob_store state' (Data_blob index shard uuid) = None"
    proof
      fix uuid
      assume "uuid \<in> outstanding"
      with absent have "blob_store state (Data_blob index shard uuid) = None" by blast
      with assms(5)[of "Data_blob index shard uuid"] show "blob_store state' (Data_blob
                                                                                  index
                                                                                  shard
                                                                                  uuid)
                                                           =
                                                            None"
        by (cases "blob_store state' (Data_blob index shard uuid)") auto
    qed
    from pending assms(3) have "shard_pending state' snapshot index shard"
      by (simp add: shard_pending_def)
    with Write_data_blobs content' files covered present absent'
    show ?thesis
      by auto
  next
    case (Report_shard_generation snapshot index shard new)
    with old show ?thesis
      using shard_generation_blob_ok_extends[OF assms(2)] shard_snapshot_blob_ok_extends[OF assms(2)]
        assms(3)
      by (simp add: shard_pending_def)
  qed
qed

lemma master_write_integrity:
  assumes "integrity_invariant state"
    and "store_extends (blob_store state) (blob_store state')"
    and "\<And>blob_name. blob_store state blob_name = None \<Longrightarrow> blob_store state' blob_name \<noteq> None
           \<Longrightarrow> master_blob blob_name"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "finalized state' = finalized state"
    and "shard_in_flight state' = shard_in_flight state"
    and "generation (repository_metadata state') = generation (repository_metadata state)"
  shows "safe_generation_intact state'
         \<and> in_progress_integrity state'
         \<and> shard_snapshot_integrity state'"
proof -
  from assms(1) obtain
    intact0: "safe_generation_intact state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    by (rule integrity_invariantE)
  have "safe_generation_intact state'"
    using intact0 intact_extends[OF _ assms(2)] assms(7) by (simp add: safe_generation_intact_def)
  moreover have "in_progress_integrity state'"
    by (rule in_progress_integrity_extends[OF progress0 assms(2,4,5)])
  moreover have "shard_snapshot_integrity state'"
    by (rule shard_snapshot_integrity_extends[OF shard0 assms(2,4,6) assms(3)])
  ultimately show ?thesis by blast
qed

text \<open>
  A step of the master's record that touches no blob, no cluster state and no data node record,
  and does not make the master idle, preserves the ownership clause.
\<close>

lemma snapshot_blobs_owned_idle:
  assumes "snapshot_blobs_owned state"
    and "blob_store state' = blob_store state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "finalized state' = finalized state"
    and "shard_in_flight state' = shard_in_flight state"
    and "in_flight state' = None \<Longrightarrow> in_flight state = None"
  shows "snapshot_blobs_owned state'"
  using assms
proof -
  from assms(1) have
    part3: "in_flight state = None
        \<longrightarrow> (\<forall>snapshot. snapshots_in_progress state snapshot \<noteq> None
              \<longrightarrow> blob_store state (Snapshot_info_blob snapshot) = None
                \<and> blob_store state (Global_metadata_blob snapshot) = None)"
    by (simp add: snapshot_blobs_owned_def)
  have "in_flight state' = None
        \<longrightarrow> (\<forall>snapshot. snapshots_in_progress state' snapshot \<noteq> None
              \<longrightarrow> blob_store state' (Snapshot_info_blob snapshot) = None
                \<and> blob_store state' (Global_metadata_blob snapshot) = None)"
    using part3 assms(2,3,6) by auto
  with assms(1,2,3,4,5) show ?thesis
    by (simp add: snapshot_blobs_owned_def)
qed

subsection \<open>Preservation by the rules of @{text finalizeSnapshot}\<close>

text \<open>
  Starting the finalize: the root metadata blobs of the snapshot are absent, because nothing was
  finalizing and a blob named after a snapshot in progress exists only for a shard snapshot.
\<close>

lemma start_finalize_snapshot_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "start_finalize_snapshot state state'"
  shows "integrity_invariant state'"
proof -
  from assms(2) obtain snapshot statuses where
    idle: "in_flight state = None"
    and entry: "snapshots_in_progress state snapshot = Some statuses"
    and succeeded: "all_shards_succeeded statuses"
    and state': "state' = state\<lparr>in_flight := Some (Get_repository_data
                                                       snapshot
                                                       (success_generations statuses)
                                                       (generation (repository_metadata state)))\<rparr>"
    by (auto simp: start_finalize_snapshot_def)
  from assms(1) obtain
    intact0: "safe_generation_intact state"
    and corrupted0: "generation_not_corrupted state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from owned0 idle entry have absent: "blob_store state (Snapshot_info_blob snapshot) = None
                                       \<and> blob_store state (Global_metadata_blob snapshot) = None"
    by (auto simp: snapshot_blobs_owned_def)
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "blob_store state' = blob_store state" "finalized state' = finalized state"
    "shard_in_flight state' = shard_in_flight state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    using state' by simp_all
  have operation': "operation_integrity state'"
    using state' entry succeeded absent
    by (auto simp: operation_integrity_def in_progress_matches_def)
  have intact': "safe_generation_intact state'"
    using safe_generation_intact_cong[of state' state] intact0 unchanged by simp
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 state' by (simp add: generation_not_corrupted_def)
  have shard': "shard_snapshot_integrity state'"
    using shard_snapshot_integrity_cong[of state' state] shard0 unchanged by simp
  have progress': "in_progress_integrity state'"
    using in_progress_integrity_cong[of state' state] progress0 unchanged by simp
  have typed': "blobs_typed state'"
    using blobs_typed_cong[of state' state] typed0 unchanged by simp
  have owned': "snapshot_blobs_owned state'"
    by (rule snapshot_blobs_owned_idle[OF owned0 unchanged(2,1,3,4)]) (simp add: state')
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 state' by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

text \<open>
  Reading the existing data leaves the store as it is. The metadata blobs the finalize will write
  are absent: the root ones by the clause of the position, and the index ones because their UUIDs
  are fresh.
\<close>

lemma get_repository_data_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "get_repository_data state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot generations expected existing metas repository_store' where
    in_flight: "in_flight state = Some (Get_repository_data snapshot generations expected)"
    and read: "if expected = empty_repo_gen
               then existing = empty_repository_data \<and> repository_store' = blob_store state
               else (Blob_content (Repository_data_blob existing), repository_store') \<in>
                      read_blob (Index_generation_blob expected) (blob_store state)"
    and fresh: "\<forall>index uuid. metas index = Some uuid \<longrightarrow> uuid \<notin> used_uuids state"
    and state': "state' = state\<lparr>
      blob_store := repository_store',
      in_flight  := Some (Write_metadata_blobs
                              snapshot
                              generations
                              expected
                              existing
                              metas
                              (snapshot_metadata_blobs snapshot metas)),
      used_uuids := used_uuids state \<union> {uuid. \<exists>index. metas index = Some uuid}
    \<rparr>"
    by (auto simp: get_repository_data_def)
  from read read_blob_store have store: "repository_store' = blob_store state"
    by (auto split: if_splits)
  have data: "repository_data_at (blob_store state) expected = Some existing"
  proof (cases "expected = empty_repo_gen")
    case True
    with read show ?thesis by (simp add: repository_data_at_def)
  next
    case False
    with read have "(Blob_content (Repository_data_blob existing), repository_store') \<in>
        read_blob (Index_generation_blob expected) (blob_store state)" by simp
    then have "blob_store state (Index_generation_blob expected)
               = Some (Repository_data_blob existing)"
      by (simp add: read_blob_def split: option.splits)
    with False show ?thesis by (simp add: repository_data_at_def)
  qed
  from assms(2) obtain
    intact0: "safe_generation_intact state"
    and corrupted0: "generation_not_corrupted state"
    and operation0: "operation_integrity state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "in_progress_matches state snapshot generations
                                       \<and> blob_store state (Snapshot_info_blob snapshot) = None
                                       \<and> blob_store state (Global_metadata_blob snapshot) = None"
    by (simp add: operation_integrity_def)
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "blob_store state' = blob_store state" "finalized state' = finalized state"
    "shard_in_flight state' = shard_in_flight state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    using state' store by simp_all
  have outstanding: "\<forall>blob_name \<in> snapshot_metadata_blobs snapshot metas.
      blob_store state blob_name = None"
  proof
    fix blob_name
    assume "blob_name \<in> snapshot_metadata_blobs snapshot metas"
    then consider "blob_name = Snapshot_info_blob snapshot" | "blob_name = Global_metadata_blob snapshot"
      | index uuid where "blob_name = Index_metadata_blob index uuid" "metas index = Some uuid"
      by (auto simp: snapshot_metadata_blobs_def)
    then show "blob_store state blob_name = None"
    proof cases
      case 1 with old show ?thesis by simp
    next
      case 2 with old show ?thesis by simp
    next
      case (3 index uuid)
      with fresh have "uuid \<notin> used_uuids state" by blast
      from fresh_uuid_blob_absent[OF assms(1) this, of blob_name] 3
      show ?thesis by simp
    qed
  qed
  have operation': "operation_integrity state'"
    using state' old data outstanding unchanged(1,2)
    by (auto simp: operation_integrity_def in_progress_matches_def)
  have intact': "safe_generation_intact state'"
    using safe_generation_intact_cong[of state' state] intact0 unchanged by simp
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 unchanged(5) by (simp add: generation_not_corrupted_def)
  have shard': "shard_snapshot_integrity state'"
    using shard_snapshot_integrity_cong[of state' state] shard0 unchanged by simp
  have progress': "in_progress_integrity state'"
    using in_progress_integrity_cong[of state' state] progress0 unchanged by simp
  have typed': "blobs_typed state'"
    using blobs_typed_cong[of state' state] typed0 unchanged by simp
  have owned': "snapshot_blobs_owned state'"
    by (rule snapshot_blobs_owned_idle[OF owned0 unchanged(2,1,3,4)]) (simp add: state')
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 state' by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

text \<open>
  Each write of a metadata blob creates a blob that is outstanding, hence absent, and moves it from
  the outstanding set to the store.
\<close>

lemma write_metadata_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "write_metadata_blob state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot generations expected existing metas outstanding blob_name response
      repository_store' where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            outstanding)"
    and member: "blob_name \<in> outstanding"
    and written: "(response, repository_store') \<in>
        write_blob False blob_name (metadata_blob_content blob_name) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      in_flight        := Some (Write_metadata_blobs
                                    snapshot
                                    generations
                                    expected
                                    existing
                                    metas
                                    (outstanding - {blob_name})),
      blob_overwritten := (blob_overwritten state \<or> blob_store state blob_name \<noteq> None)
    \<rparr>"
    by (auto simp: write_metadata_blob_def)
  from write_blob_overwrite[OF written]
  have store: "repository_store' = (blob_store state)(blob_name \<mapsto> metadata_blob_content blob_name)"
    by simp
  from generation_invariant_confined[OF assms(1) in_flight]
  have confined: "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas" by simp
  from assms(2) obtain
    corrupted0: "generation_not_corrupted state"
    and operation0: "operation_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "in_progress_matches state snapshot generations
                                       \<and> repository_data_at (blob_store state) expected = Some existing
                                       \<and> (\<forall>blob_name \<in> outstanding. blob_store state blob_name = None)
                                       \<and> snapshot_metadata_blobs snapshot metas - outstanding \<subseteq> present_blobs (blob_store state)"
    by (simp add: operation_integrity_def)
  then have absent: "blob_store state blob_name = None" using member by blast
  have store': "blob_store state' = (blob_store state)(blob_name \<mapsto> metadata_blob_content blob_name)"
    using state' store by simp
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store' absent store_extends_write by simp
  have master: "master_blob blob_name"
    using master_blob_finalize_absent[of "Write_metadata_blobs
                                              snapshot
                                              generations
                                              expected
                                              existing
                                              metas
                                              outstanding" blob_name] confined member
    by simp
  have written_names: "\<And>name. blob_store state name = None \<Longrightarrow> blob_store state' name \<noteq> None
                         \<Longrightarrow> master_blob name"
    using store' master by (auto split: if_splits)
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "finalized state' = finalized state" "shard_in_flight state' = shard_in_flight state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    using state' by simp_all
  from master_write_integrity[OF assms(2) extends written_names unchanged]
  have intact': "safe_generation_intact state'" and progress': "in_progress_integrity state'"
    and shard': "shard_snapshot_integrity state'" by simp_all
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 unchanged(4) by (simp add: generation_not_corrupted_def)
  have typed': "blobs_typed state'"
    using typed0 store' metadata_blob_content_fits[of blob_name snapshot metas] member confined
    by (auto simp: blobs_typed_def split: if_splits)
  have operation': "operation_integrity state'"
  proof -
    have "in_progress_matches state' snapshot generations"
      using old unchanged(1) by (simp add: in_progress_matches_def)
    moreover have "repository_data_at (blob_store state') expected = Some existing"
      using repository_data_at_extends[OF extends] old by blast
    moreover have "\<forall>other \<in> outstanding - {blob_name}. blob_store state' other = None"
      using old store' by auto
    moreover have "snapshot_metadata_blobs snapshot metas - (outstanding - {blob_name})
                   \<subseteq> present_blobs (blob_store state')"
      using old store_extends_present[OF extends] store'
      by (auto simp: present_blobs_def)
    ultimately show ?thesis using state' by (simp add: operation_integrity_def)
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
            \<or> (\<exists>operation. shard_in_flight state = Some operation
                           \<and> shard_snapshot_target operation = (named, index, shard)
                           \<and> shard_snapshot_written operation)"
      by (simp_all add: snapshot_blobs_owned_def)
    from old have in_progress: "snapshots_in_progress state snapshot \<noteq> None"
      by (auto simp: in_progress_matches_def)
    have named_blob: "\<And>named. blob_snapshot blob_name = Some named \<Longrightarrow> named = snapshot"
      using member confined by (auto simp: snapshot_metadata_blobs_def subset_iff)
    have not_shard_blob: "\<And>index shard named. blob_name \<noteq> Shard_snapshot_blob index shard named"
      using member confined by (auto simp: snapshot_metadata_blobs_def subset_iff)
    have part1': "\<forall>name named. blob_store state' name \<noteq> None
          \<longrightarrow> blob_snapshot name = Some named
          \<longrightarrow> named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
    proof (intro allI impI)
      fix name named
      assume present': "blob_store state' name \<noteq> None" and named: "blob_snapshot name = Some named"
      show "named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
      proof (cases "name = blob_name")
        case True
        with named named_blob have "named = snapshot" by simp
        with in_progress unchanged show ?thesis by simp
      next
        case False
        from store' have "blob_store state' name = blob_store state name"
          by (simp only: store') (rule fun_upd_other[OF False])
        with present' have "blob_store state name \<noteq> None" by simp
        from part1[rule_format, OF this named] unchanged
        show ?thesis by simp
      qed
    qed
    have part2': "\<forall>index shard named.
          blob_store state' (Shard_snapshot_blob index shard named) \<noteq> None
          \<longrightarrow> named \<in> finalized state'
            \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                   \<and> statuses (index, shard) = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state' = Some operation
                           \<and> shard_snapshot_target operation = (named, index, shard)
                           \<and> shard_snapshot_written operation)"
    proof (intro allI impI)
      fix index shard named
      assume present': "blob_store state' (Shard_snapshot_blob index shard named) \<noteq> None"
      from not_shard_blob[of index shard named] have "Shard_snapshot_blob index shard named \<noteq> blob_name"
        by simp
      with store' have "blob_store state' (Shard_snapshot_blob index shard named)
                         = blob_store state (Shard_snapshot_blob index shard named)"
        by (simp only: store') (rule fun_upd_other)
      with present' have "blob_store state (Shard_snapshot_blob index shard named) \<noteq> None" by simp
      from part2[rule_format, OF this] unchanged show
        "named \<in> finalized state'
         \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                \<and> statuses (index, shard) = Some (Shard_success reported))
         \<or> (\<exists>operation. shard_in_flight state' = Some operation
                        \<and> shard_snapshot_target operation = (named, index, shard)
                        \<and> shard_snapshot_written operation)"
        by simp
    qed
    have part3': "in_flight state' = None
          \<longrightarrow> (\<forall>snapshot'. snapshots_in_progress state' snapshot' \<noteq> None
                \<longrightarrow> blob_store state' (Snapshot_info_blob snapshot') = None
                  \<and> blob_store state' (Global_metadata_blob snapshot') = None)"
      using state' by simp
    from part1' part2' part3' show ?thesis by (simp add: snapshot_blobs_owned_def)
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 state' absent by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

end
