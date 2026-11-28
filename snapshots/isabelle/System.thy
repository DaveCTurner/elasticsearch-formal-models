theory System
  imports Snapshot_Shards_Service Snapshots_Service Restore_Service Transition_System
    Blob_Store_Repository_Snapshot_Shard Blob_Store_Repository_Finalize
    Blob_Store_Repository_Write_Index_Gen Blob_Store_Repository_Restore_Reads
begin

section \<open>The global state machine\<close>

text \<open>
  One master and one data node work on one repository, so the global state is the repository
  state: the blob store, the repository's cluster-state metadata, the snapshots in progress and
  the two actors' operations.
\<close>

type_synonym system_state = repository_state

text \<open>
  An empty repository: no blobs, generation @{const empty_repo_gen}, no snapshot in progress and
  no operation.
\<close>

definition initial_state :: "system_state \<Rightarrow> bool"
  where "initial_state state =
    (blob_store state = Map.empty
     \<and> repository_metadata state = initial_repository_metadata
     \<and> snapshots_in_progress state = Map.empty
     \<and> shard_in_flight state = Map.empty
     \<and> in_flight state = None
     \<and> cleanup_in_flight state = {}
     \<and> restore_snapshots_in_flight state = {}
     \<and> restore_shards_in_flight state = {}
     \<and> finalized state = {}
     \<and> delete_started state = {}
     \<and> \<not> index_blob_written_twice state
     \<and> \<not> blob_overwritten state
     \<and> used_uuids state = {}
     \<and> written_repository_data state = Map.empty
     \<and> finalization_generations state = Map.empty)"

text \<open>
  A restore step is one step of a restore: the start of a restore or one of its reads. A restore
  only reads, so it changes nothing but the restore records.
\<close>

definition restore_step :: "system_state \<Rightarrow> system_state \<Rightarrow> bool"
  where "restore_step state state' =
    (start_restore state state'
     \<or> read_snapshot_info state state'
     \<or> read_global_metadata state state'
     \<or> read_index_metadata state state'
     \<or> start_restore_shards state state'
     \<or> read_shard_snapshot state state'
     \<or> read_data_blob state state')"

lemma restore_step_records_only_aux:
  assumes "restore_step state state'"
  shows "state' = state\<lparr>
    restore_snapshots_in_flight := restore_snapshots_in_flight state',
    restore_shards_in_flight    := restore_shards_in_flight state'
  \<rparr>"
  using assms
  unfolding restore_step_def start_restore_def read_snapshot_info_def read_global_metadata_def
    read_index_metadata_def start_restore_shards_def read_shard_snapshot_def read_data_blob_def
  by auto

lemma restore_step_records_only:
  assumes "restore_step state state'"
  obtains snapshot_records shard_records where
    "state' = state\<lparr>
      restore_snapshots_in_flight := snapshot_records,
      restore_shards_in_flight    := shard_records
    \<rparr>"
  using restore_step_records_only_aux[OF assms] by blast

text \<open>A restore step leaves every field but the restore records alone.\<close>

lemma restore_step_fields:
  assumes "restore_step state state'"
  shows "blob_store state' = blob_store state"
    and "repository_metadata state' = repository_metadata state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "shard_in_flight state' = shard_in_flight state"
    and "in_flight state' = in_flight state"
    and "finalized state' = finalized state"
    and "delete_started state' = delete_started state"
    and "index_blob_written_twice state' = index_blob_written_twice state"
    and "blob_overwritten state' = blob_overwritten state"
    and "used_uuids state' = used_uuids state"
    and "cleanup_in_flight state' = cleanup_in_flight state"
    and "written_repository_data state' = written_repository_data state"
    and "finalization_generations state' = finalization_generations state"
proof -
  from restore_step_records_only[OF assms] obtain snapshot_records shard_records where
    "state' = state\<lparr>
      restore_snapshots_in_flight := snapshot_records,
      restore_shards_in_flight    := shard_records
    \<rparr>"
    by blast
  then show "blob_store state' = blob_store state"
    and "repository_metadata state' = repository_metadata state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "shard_in_flight state' = shard_in_flight state"
    and "in_flight state' = in_flight state"
    and "finalized state' = finalized state"
    and "delete_started state' = delete_started state"
    and "index_blob_written_twice state' = index_blob_written_twice state"
    and "blob_overwritten state' = blob_overwritten state"
    and "used_uuids state' = used_uuids state"
    and "cleanup_in_flight state' = cleanup_in_flight state"
    and "written_repository_data state' = written_repository_data state"
    and "finalization_generations state' = finalization_generations state"
    by simp_all
qed

text \<open>
  A shard step is one step of a shard snapshot on the data node: its start, one of its blob
  operations, or its report. The shards of a snapshot take such steps in any interleaving.
\<close>

definition shard_step :: "system_state \<Rightarrow> system_state \<Rightarrow> bool"
  where "shard_step state state' =
    (start_snapshot_shard state state'
     \<or> read_shard_generation state state'
     \<or> write_shard_generation_blob state state'
     \<or> write_data_blob state state'
     \<or> write_shard_snapshot_blob state state'
     \<or> report_shard_generation state state')"

text \<open>
  The frame of a shard step. One shard step belongs to one shard, the key of the record it moves.
  It changes the record at that key, the blobs in that shard's container, and that shard's status
  in the cluster state, and nothing else: every other record, every blob outside the container,
  the statuses of the other shards, the master's finalize, the finalized snapshots and the
  repository metadata are as before.
\<close>

lemma shard_step_frame:
  assumes "shard_step state state'"
  shows "\<exists>key.
    (\<forall>other. other \<noteq> key \<longrightarrow> shard_in_flight state' other = shard_in_flight state other)
    \<and> (\<forall>blob_name. blob_shard blob_name \<noteq> Some key
         \<longrightarrow> blob_store state' blob_name = blob_store state blob_name)
    \<and> (\<forall>snapshot statuses'. snapshots_in_progress state' snapshot = Some statuses'
         \<longrightarrow> (\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                       \<and> (\<forall>other. other \<noteq> key \<longrightarrow> statuses' other = statuses other)))
    \<and> (\<forall>snapshot. (snapshots_in_progress state' snapshot = None)
                  = (snapshots_in_progress state snapshot = None))
    \<and> in_flight state' = in_flight state
    \<and> finalized state' = finalized state
    \<and> repository_metadata state' = repository_metadata state"
  using assms unfolding shard_step_def
proof (elim disjE)
  assume "start_snapshot_shard state state'"
  then show ?thesis unfolding start_snapshot_shard_def by auto
next
  assume "read_shard_generation state state'"
  then obtain snapshot index shard previous history repository_store' where
    read: "(Blob_content (Shard_generation_content history), repository_store') \<in>
        read_blob (Shard_generation_blob index shard previous) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store      := repository_store',
      shard_in_flight := (shard_in_flight state)
                           ((index, shard) \<mapsto> Write_shard_generation_blob
                                                 snapshot
                                                 index
                                                 shard
                                                 history)
    \<rparr>"
    unfolding read_shard_generation_def by blast
  from read_blob_store[OF read] state' show ?thesis by (intro exI[of _ "(index, shard)"]) auto
next
  assume "write_shard_generation_blob state state'"
  then obtain index shard new content repository_store' response snapshot history reused new_files where
    written: "(response, repository_store') \<in>
        write_blob False (Shard_generation_blob index shard new) content (blob_store state)"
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
    unfolding write_shard_generation_blob_def by blast
  from write_blob_overwrite[OF written] state' show ?thesis
    by (intro exI[of _ "(index, shard)"]) auto
next
  assume "write_data_blob state state'"
  then obtain snapshot index shard new files outstanding uuid response repository_store' where
    written: "(response, repository_store') \<in>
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
    unfolding write_data_blob_def by blast
  from write_blob_overwrite[OF written] state' show ?thesis
    by (intro exI[of _ "(index, shard)"]) auto
next
  assume "write_shard_snapshot_blob state state'"
  then obtain snapshot index shard new files response repository_store' where
    written: "(response, repository_store') \<in>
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
    unfolding write_shard_snapshot_blob_def by blast
  from write_blob_overwrite[OF written] state' show ?thesis
    by (intro exI[of _ "(index, shard)"]) auto
next
  assume "report_shard_generation state state'"
  then obtain snapshot index shard new succeeded in_progress' where
    task: "(succeeded, in_progress') =
        report_shard_success_task
            snapshot
            index
            shard
            (Shard_generation new)
            (snapshots_in_progress state)"
    and state': "state' = state\<lparr>
      snapshots_in_progress := in_progress',
      shard_in_flight       := (shard_in_flight state)((index, shard) := None)
    \<rparr>"
    unfolding report_shard_generation_def by blast
  show ?thesis
  proof (intro exI[of _ "(index, shard)"] conjI allI impI)
    show "\<And>other. other \<noteq> (index, shard)
            \<Longrightarrow> shard_in_flight state' other = shard_in_flight state other"
      using state' by simp
    show "\<And>blob_name. blob_shard blob_name \<noteq> Some (index, shard)
            \<Longrightarrow> blob_store state' blob_name = blob_store state blob_name"
      using state' by simp
    show "\<And>snapshot' statuses'. snapshots_in_progress state' snapshot' = Some statuses'
            \<Longrightarrow> \<exists>statuses. snapshots_in_progress state snapshot' = Some statuses
                         \<and> (\<forall>other. other \<noteq> (index, shard) \<longrightarrow> statuses' other = statuses other)"
      using task state' by (auto simp: report_shard_success_task_def split: option.splits
          shard_snapshot_status.splits if_splits)
    show "\<And>snapshot'. (snapshots_in_progress state' snapshot' = None)
                       = (snapshots_in_progress state snapshot' = None)"
      using task state' by (auto simp: report_shard_success_task_def split: option.splits
          shard_snapshot_status.splits if_splits)
    show "in_flight state' = in_flight state" using state' by simp
    show "finalized state' = finalized state" using state' by simp
    show "repository_metadata state' = repository_metadata state" using state' by simp
  qed
qed

text \<open>A global step is one actor taking one local step: one of the rules.\<close>

definition system_step :: "system_state \<Rightarrow> system_state \<Rightarrow> bool"
  where "system_step state state' =
    (start_snapshot state state'
     \<or> start_snapshot_shard state state'
     \<or> read_shard_generation state state'
     \<or> write_shard_generation_blob state state'
     \<or> write_data_blob state state'
     \<or> write_shard_snapshot_blob state state'
     \<or> report_shard_generation state state'
     \<or> start_finalize_snapshot state state'
     \<or> get_repository_data state state'
     \<or> write_metadata_blob state state'
     \<or> start_write_index_gen state state'
     \<or> set_pending_generation state state'
     \<or> ensure_safe_generation_exists state state'
     \<or> mark_repo_corrupted state state'
     \<or> write_index_blob state state'
     \<or> write_index_latest state state'
     \<or> set_safe_generation state state'
     \<or> delete_old_metadata_blob state state'
     \<or> restore_step state state')"

interpretation system: transition_system initial_state system_step .

lemma initial_state_exists:
  "initial_state
    \<lparr>
      blob_store                  = Map.empty,
      repository_metadata         = initial_repository_metadata,
      snapshots_in_progress       = Map.empty,
      shard_in_flight             = Map.empty,
      in_flight                   = None,
      cleanup_in_flight           = {},
      finalized                   = {},
      restore_snapshots_in_flight = {},
      restore_shards_in_flight    = {},
      delete_started              = {},
      index_blob_written_twice    = False,
      blob_overwritten            = False,
      used_uuids                  = {},
      written_repository_data     = Map.empty,
      finalization_generations    = Map.empty
    \<rparr>"
  by (simp add: initial_state_def)

end
