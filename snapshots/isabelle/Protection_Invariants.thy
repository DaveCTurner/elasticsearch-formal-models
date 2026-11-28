theory Protection_Invariants
  imports Integrity_Write_Index_Gen
begin

section \<open>Protection of the blobs that readers and operations in flight still need\<close>

text \<open>
  A finalize hands a cleanup the list of blobs to delete: the root blobs of the generations it
  replaced and the shard generation blobs its new data no longer names. The cleanup runs later, in
  a separate task, and by then the next snapshot may have started. This family says that no blob
  of a pending cleanup's list is one that anything still needs, and that the list stays that way
  while the repository moves on.

  Everything that reads or references a root blob or a shard generation blob is in this
  definition of the protected blobs: the master reads the root blob of the safe generation and
  the blobs that data references, a shard snapshot reads the shard generation blob that the
  cluster state assigned to it and has written the one it will report, and a finalize in flight
  is about to write data that names its shards' new generations.
\<close>

subsection \<open>The protected blobs\<close>

text \<open>
  The shard generation blob that a shard snapshot record reads or has written: the previous one
  while it is still to be read, the new one from the moment it is written.
\<close>

primrec shard_record_generation_blobs :: "snapshot_shard \<Rightarrow> blob_name set"
  where "shard_record_generation_blobs (Read_shard_generation snapshot index shard previous) =
    {Shard_generation_blob index shard previous}"
  | "shard_record_generation_blobs (Write_shard_generation_blob snapshot index shard history) = {}"
  | "shard_record_generation_blobs (Write_data_blobs snapshot index shard new files outstanding) =
    {Shard_generation_blob index shard new}"
  | "shard_record_generation_blobs (Report_shard_generation snapshot index shard new) =
    {Shard_generation_blob index shard new}"

text \<open>
  The shard generation blobs named by the statuses of a snapshot in progress: the generation a
  shard is assigned to build on, and the one it has reported.
\<close>

definition status_generation_blobs :: "shard_statuses \<Rightarrow> blob_name set"
  where "status_generation_blobs statuses =
    {Shard_generation_blob index shard uuid |index shard uuid. statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
                                             \<or> statuses (index, shard) = Some (Shard_success (Shard_generation uuid))}"

text \<open>The blobs that the data a finalize is writing references.\<close>

definition finalize_protected_blobs :: "finalize_snapshot \<Rightarrow> blob_name set"
  where "finalize_protected_blobs operation =
    (\<Union>position \<in> set_option (protocol_position operation).
       \<Union>repository_data \<in> set_option (operation_repository_data position).
         referenced_blobs repository_data)"

text \<open>
  The blobs no cleanup may remove: the root blob of the safe generation, the blobs the data of the
  safe generation references, the shard generation blobs of the shard snapshots and of the
  snapshots in progress, and the blobs the data of a finalize in flight references.
\<close>

definition protected_blobs :: "system_state \<Rightarrow> blob_name set"
  where "protected_blobs state =
    insert (Index_generation_blob (generation (repository_metadata state)))
      (referenced_blobs
         (existing_repository_data (blob_store state) (generation (repository_metadata state)))
       \<union> (\<Union>record \<in> ran (shard_in_flight state). shard_record_generation_blobs record)
       \<union> (\<Union>statuses \<in> ran (snapshots_in_progress state). status_generation_blobs statuses)
       \<union> (\<Union>operation \<in> set_option (in_flight state). finalize_protected_blobs operation))"

subsection \<open>Clauses\<close>

text \<open>
  Every blob that a pending cleanup has still to delete is of a kind a cleanup removes, and is not
  a protected blob. The next snapshot may start while the cleanup is pending: it reads the
  generation the data of the safe generation records, which is protected, and writes new names.
\<close>

definition cleanup_blobs_removable :: "system_state \<Rightarrow> bool"
  where "cleanup_blobs_removable state =
    (\<forall>cleanup \<in> cleanup_in_flight state. \<forall>blob_name \<in> cleanup_outstanding cleanup.
       cleanup_blob blob_name \<and> blob_name \<notin> protected_blobs state)"

text \<open>
  What keeps the list unprotected as the repository moves on. A shard generation in the list has a
  UUID that was chosen before, so no later operation chooses it again, and a root blob in the list
  is of a generation below the safe one, which only grows.
\<close>

definition cleanup_blobs_superseded :: "system_state \<Rightarrow> bool"
  where "cleanup_blobs_superseded state =
    (\<forall>cleanup \<in> cleanup_in_flight state. \<forall>blob_name \<in> cleanup_outstanding cleanup.
       (\<forall>index shard uuid. blob_name = Shard_generation_blob index shard uuid
          \<longrightarrow> uuid \<in> used_uuids state)
       \<and> (\<forall>old. blob_name = Index_generation_blob old
            \<longrightarrow> old < generation (repository_metadata state)))"

definition protection_invariant :: "system_state \<Rightarrow> bool"
  where "protection_invariant state =
    (cleanup_blobs_removable state \<and> cleanup_blobs_superseded state)"

lemma protection_invariant_initial: "initial_state state \<Longrightarrow> protection_invariant state"
  by (simp add: initial_state_def protection_invariant_def cleanup_blobs_removable_def
      cleanup_blobs_superseded_def)

subsection \<open>Preservation by the rules\<close>

text \<open>What the protected blobs contain.\<close>

lemma protected_blobs_root:
  "Index_generation_blob (generation (repository_metadata state)) \<in> protected_blobs state"
  by (simp add: protected_blobs_def)

lemma protected_blobs_referenced:
  "referenced_blobs
     (existing_repository_data (blob_store state) (generation (repository_metadata state)))
   \<subseteq> protected_blobs state"
  by (auto simp: protected_blobs_def)

lemma protected_blobs_shard_record:
  "shard_record \<in> ran (shard_in_flight state)
    \<Longrightarrow> shard_record_generation_blobs shard_record \<subseteq> protected_blobs state"
  by (auto simp: protected_blobs_def)

lemma protected_blobs_status:
  "statuses \<in> ran (snapshots_in_progress state)
    \<Longrightarrow> status_generation_blobs statuses \<subseteq> protected_blobs state"
  by (auto simp: protected_blobs_def)

lemma protected_blobs_finalize:
  "in_flight state = Some operation
    \<Longrightarrow> finalize_protected_blobs operation \<subseteq> protected_blobs state"
  by (auto simp: protected_blobs_def)

text \<open>
  A step that leaves the cleanups alone, does not lower the safe generation, and protects further
  only blobs that no cleanup lists (blobs of other kinds, and fresh shard generation UUIDs, which
  differ from every UUID the cleanups name because those were chosen before), preserves both
  clauses.
\<close>

lemma protection_invariant_step:
  assumes "protection_invariant state"
    and "cleanup_in_flight state' = cleanup_in_flight state"
    and "used_uuids state \<subseteq> used_uuids state'"
    and "generation (repository_metadata state) \<le> generation (repository_metadata state')"
    and "\<And>blob_name. blob_name \<in> protected_blobs state' \<Longrightarrow> blob_name \<notin> protected_blobs state
           \<Longrightarrow> \<not> cleanup_blob blob_name
             \<or> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                                   \<and> uuid \<notin> used_uuids state)"
  shows "protection_invariant state'"
proof -
  from assms(1) have removable: "cleanup_blobs_removable state"
    and superseded: "cleanup_blobs_superseded state"
    by (simp_all add: protection_invariant_def)
  have "cleanup_blobs_removable state'"
    unfolding cleanup_blobs_removable_def
  proof (intro ballI)
    fix cleanup blob_name
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
    from cleanup assms(2) have old: "cleanup \<in> cleanup_in_flight state" by simp
    from removable old member have kind: "cleanup_blob blob_name"
      and unprotected: "blob_name \<notin> protected_blobs state"
      by (auto simp: cleanup_blobs_removable_def)
    have "blob_name \<notin> protected_blobs state'"
    proof
      assume "blob_name \<in> protected_blobs state'"
      from assms(5)[OF this unprotected] kind obtain index shard uuid where
        name: "blob_name = Shard_generation_blob index shard uuid"
        and fresh: "uuid \<notin> used_uuids state"
        by blast
      from superseded old member name have "uuid \<in> used_uuids state"
        by (auto simp: cleanup_blobs_superseded_def)
      with fresh show False by simp
    qed
    with kind show "cleanup_blob blob_name \<and> blob_name \<notin> protected_blobs state'" by simp
  qed
  moreover have "cleanup_blobs_superseded state'"
    unfolding cleanup_blobs_superseded_def
  proof (intro ballI conjI allI impI)
    fix cleanup blob_name index shard uuid
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
      and name: "blob_name = Shard_generation_blob index shard uuid"
    from cleanup assms(2) have old: "cleanup \<in> cleanup_in_flight state" by simp
    from superseded old member name assms(3) show "uuid \<in> used_uuids state'"
      by (auto simp: cleanup_blobs_superseded_def)
  next
    fix cleanup blob_name old_generation
    assume cleanup: "cleanup \<in> cleanup_in_flight state'"
      and member: "blob_name \<in> cleanup_outstanding cleanup"
      and name: "blob_name = Index_generation_blob old_generation"
    from cleanup assms(2) have old: "cleanup \<in> cleanup_in_flight state" by simp
    from superseded old member name assms(4) show
      "old_generation < generation (repository_metadata state')"
      by (fastforce simp: cleanup_blobs_superseded_def)
  qed
  ultimately show ?thesis by (simp add: protection_invariant_def)
qed

text \<open>The data of the safe generation depends on the root blob of the safe generation only.\<close>

lemma existing_repository_data_cong:
  "blob_store state' (Index_generation_blob root_generation)
    = blob_store state (Index_generation_blob root_generation)
    \<Longrightarrow> existing_repository_data (blob_store state') root_generation
        = existing_repository_data (blob_store state) root_generation"
  by (simp add: existing_repository_data_def repository_data_at_def)

text \<open>
  A step that changes no root blob and not the safe generation, and moves the records only to
  records that protect nothing beyond a set @{text extra}, protects nothing beyond the old
  protected blobs and @{text extra}.
\<close>

lemma protected_blobs_subset:
  assumes "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
             = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
    and "generation (repository_metadata state') = generation (repository_metadata state)"
    and "\<And>shard_record. shard_record \<in> ran (shard_in_flight state')
           \<Longrightarrow> shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> extra"
    and "\<And>statuses. statuses \<in> ran (snapshots_in_progress state')
           \<Longrightarrow> status_generation_blobs statuses \<subseteq> protected_blobs state \<union> extra"
    and "\<And>operation. in_flight state' = Some operation
           \<Longrightarrow> finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> extra"
  shows "protected_blobs state' \<subseteq> protected_blobs state \<union> extra"
proof
  fix blob_name
  assume "blob_name \<in> protected_blobs state'"
  then consider
    "blob_name = Index_generation_blob (generation (repository_metadata state'))"
  | "blob_name \<in> referenced_blobs
         (existing_repository_data (blob_store state') (generation (repository_metadata state')))"
  | shard_record where "shard_record \<in> ran (shard_in_flight state')"
      and "blob_name \<in> shard_record_generation_blobs shard_record"
  | statuses where "statuses \<in> ran (snapshots_in_progress state')"
      and "blob_name \<in> status_generation_blobs statuses"
  | operation where "in_flight state' = Some operation"
      and "blob_name \<in> finalize_protected_blobs operation"
    by (auto simp: protected_blobs_def)
  then show "blob_name \<in> protected_blobs state \<union> extra"
  proof cases
    case 1
    with assms(2) show ?thesis by (simp add: protected_blobs_def)
  next
    case 2
    from assms(1,2) have "existing_repository_data (blob_store state') (generation (repository_metadata state'))
                          = existing_repository_data (blob_store state) (generation (repository_metadata state))"
      by (simp add: existing_repository_data_def repository_data_at_def)
    with 2 show ?thesis by (auto simp: protected_blobs_def)
  next
    case 3
    with assms(3) show ?thesis by blast
  next
    case 4
    with assms(4) show ?thesis by blast
  next
    case 5
    with assms(5) show ?thesis by blast
  qed
qed

lemma protection_invariant_subset:
  assumes "protection_invariant state"
    and "cleanup_in_flight state' = cleanup_in_flight state"
    and "used_uuids state \<subseteq> used_uuids state'"
    and "generation (repository_metadata state) \<le> generation (repository_metadata state')"
    and "protected_blobs state' \<subseteq> protected_blobs state"
  shows "protection_invariant state'"
  using assms protection_invariant_step by blast

lemma ran_update_cases:
  "shard_record \<in> ran (mapping(key \<mapsto> value)) \<Longrightarrow> shard_record = value \<or> shard_record \<in> ran mapping"
  by (auto simp: ran_def split: if_splits)

lemma ran_remove: "ran (mapping(key := None)) \<subseteq> ran mapping"
  by (auto simp: ran_def split: if_splits)

text \<open>
  When a step leaves a kind of record alone, that kind protects what it protected.
\<close>

lemma protected_blobs_shard_record_same:
  "shard_in_flight state' = shard_in_flight state
    \<Longrightarrow> shard_record \<in> ran (shard_in_flight state')
    \<Longrightarrow> shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> extra"
  using protected_blobs_shard_record by auto

lemma protected_blobs_status_same:
  "snapshots_in_progress state' = snapshots_in_progress state
    \<Longrightarrow> statuses \<in> ran (snapshots_in_progress state')
    \<Longrightarrow> status_generation_blobs statuses \<subseteq> protected_blobs state \<union> extra"
  using protected_blobs_status by auto

lemma protected_blobs_finalize_same:
  "in_flight state' = in_flight state
    \<Longrightarrow> in_flight state' = Some operation
    \<Longrightarrow> finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> extra"
proof -
  assume "in_flight state' = in_flight state" "in_flight state' = Some operation"
  then have "in_flight state = Some operation" by simp
  from protected_blobs_finalize[OF this] show ?thesis by blast
qed

text \<open>
  The start of a snapshot: its shards are assigned the generations the data of the safe generation
  records, which that data's references already protect.
\<close>

lemma start_snapshot_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "start_snapshot state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot shards repository_data in_progress' where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data"
    and task: "(True, in_progress') = create_snapshot_task
                                          snapshot
                                          (initial_shard_statuses repository_data shards)
                                          (snapshots_in_progress state)"
    and state': "state' = state\<lparr>snapshots_in_progress := in_progress'\<rparr>"
    by (auto simp: start_snapshot_def)
  from task have in_progress': "in_progress'
      = (snapshots_in_progress state)(snapshot \<mapsto> initial_shard_statuses repository_data shards)"
    by (auto simp: create_snapshot_task_def split: if_splits)
  have initial: "status_generation_blobs (initial_shard_statuses repository_data shards)
                 \<subseteq> protected_blobs state"
  proof -
    have "status_generation_blobs (initial_shard_statuses repository_data shards)
          \<subseteq> referenced_blobs repository_data"
      by (auto simp: status_generation_blobs_def initial_shard_statuses_def referenced_blobs_def
          shard_generation_blobs_def split: if_splits option.splits)
    with read protected_blobs_referenced[of state]
    show ?thesis
      by (auto simp: existing_repository_data_def)
  qed
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
    proof -
      from that state' in_progress' have
        "statuses = initial_shard_statuses repository_data shards
         \<or> statuses \<in> ran (snapshots_in_progress state)"
        by (auto dest: ran_update_cases)
      with initial protected_blobs_status show ?thesis by auto
    qed
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

lemma start_snapshot_shard_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "start_snapshot_shard state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard statuses previous where
    status: "snapshots_in_progress state snapshot = Some statuses"
    "statuses (index, shard) = Some (Shard_init previous)"
    and state': "state' = state\<lparr>
      shard_in_flight := (shard_in_flight state)
                           ((index, shard) \<mapsto> initial_shard_position snapshot index shard previous)
    \<rparr>"
    by (auto simp: start_snapshot_shard_def)
  have initial: "shard_record_generation_blobs (initial_shard_position snapshot index shard previous)
                 \<subseteq> protected_blobs state"
  proof (cases previous)
    case New_shard_generation
    then show ?thesis by simp
  next
    case (Shard_generation uuid)
    have "Shard_generation_blob index shard uuid \<in> status_generation_blobs statuses"
      using status Shard_generation by (auto simp: status_generation_blobs_def)
    moreover from status(1) have "statuses \<in> ran (snapshots_in_progress state)"
      by (auto simp: ran_def)
    ultimately show ?thesis
      using Shard_generation protected_blobs_status by auto
  qed
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = initial_shard_position snapshot index shard previous
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with initial protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

lemma read_shard_generation_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "read_shard_generation state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard previous history repository_store' where
    read: "(Blob_content (Shard_generation_content history), repository_store')
           \<in> read_blob (Shard_generation_blob index shard previous) (blob_store state)"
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
  from read_blob_store[OF read] have store: "repository_store' = blob_store state" .
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = Write_shard_generation_blob snapshot index shard history
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

text \<open>
  The write of the new shard generation blob. The record protects the new blob from here on. Its
  UUID is fresh, so it differs from every UUID a cleanup lists.
\<close>

lemma write_shard_generation_blob_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "write_shard_generation_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard history new_generation reused new_files response
    repository_store' where
    fresh: "new_generation \<notin> used_uuids state"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob index shard new_generation)
            (Shard_generation_content (history \<union> reused \<union> new_files))
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation
                                                  (reused \<union> new_files)
                                                  {uuid. Stored_file uuid \<in> new_files}),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_generation_blob index shard new_generation)
                             \<noteq> None),
      used_uuids       := used_uuids state
                          \<union> insert new_generation (data_file_uuid ` new_files)
    \<rparr>"
    unfolding write_shard_generation_blob_def by blast
  have store: "repository_store' = (blob_store state)
                  (Shard_generation_blob index shard new_generation
                   \<mapsto> Shard_generation_content (history \<union> reused \<union> new_files))"
    using write_blob_overwrite[OF written] by simp
  have subset: "protected_blobs state'
                \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record
          \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = Write_data_blobs
                                                snapshot
                                                index
                                                shard
                                                new_generation
                                                (reused \<union> new_files)
                                                {uuid. Stored_file uuid \<in> new_files}
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses
          \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation
          \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_step)
    show "cleanup_in_flight state' = cleanup_in_flight state" by (simp add: state')
    show "used_uuids state \<subseteq> used_uuids state'" by (auto simp: state')
    show "generation (repository_metadata state) \<le> generation (repository_metadata state')"
      by (simp add: state')
    show "\<not> cleanup_blob blob_name
          \<or> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                                \<and> uuid \<notin> used_uuids state)"
      if "blob_name \<in> protected_blobs state'" "blob_name \<notin> protected_blobs state" for blob_name
    proof -
      from that subset have "blob_name = Shard_generation_blob index shard new_generation" by blast
      with fresh show ?thesis by blast
    qed
  qed
qed

text \<open>
  The writes of data blobs and of the shard-level @{text "snap-"} blob keep the shard's generation
  blob and change no root blob.
\<close>

lemma write_data_blob_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "write_data_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files outstanding uuid response
    repository_store' where
    written: "(response, repository_store') \<in>
        write_blob False (Data_blob index shard uuid) Data_content (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation
                                                  files
                                                  (outstanding - {uuid})),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Data_blob index shard uuid) \<noteq> None)
    \<rparr>"
    and in_flight_record: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                            snapshot
                                                                            index
                                                                            shard
                                                                            new_generation
                                                                            files
                                                                            outstanding)"
    unfolding write_data_blob_def by blast
  have store: "repository_store' = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content)"
    using write_blob_overwrite[OF written] by simp
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = Write_data_blobs
                                                snapshot
                                                index
                                                shard
                                                new_generation
                                                files
                                                (outstanding - {uuid})
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      moreover from in_flight_record have "Write_data_blobs
                                               snapshot
                                               index
                                               shard
                                               new_generation
                                               files
                                               outstanding
                                 \<in> ran (shard_in_flight state)"
        by (auto simp: ran_def)
      ultimately show ?thesis using protected_blobs_shard_record by fastforce
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

lemma write_shard_snapshot_blob_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "write_shard_snapshot_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files response repository_store' where
    in_flight_record: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                        snapshot
                                                                        index
                                                                        shard
                                                                        new_generation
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
                            ((index, shard) \<mapsto> Report_shard_generation
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_snapshot_blob index shard snapshot)
                             \<noteq> None)
    \<rparr>"
    unfolding write_shard_snapshot_blob_def by blast
  have store: "repository_store' = (blob_store state)
                  (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    using write_blob_overwrite[OF written] by simp
  have old: "Write_data_blobs snapshot index shard new_generation files {}
             \<in> ran (shard_in_flight state)"
    using in_flight_record by (auto simp: ran_def)
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record
                             = Report_shard_generation snapshot index shard new_generation
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with protected_blobs_shard_record[OF old] protected_blobs_shard_record
      show ?thesis by fastforce
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

text \<open>
  The report: the shard's status records the generation its record protected, and the record
  goes.
\<close>

lemma report_shard_generation_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "report_shard_generation state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new succeeded in_progress' where
    in_flight_record: "shard_in_flight state (index, shard) = Some (Report_shard_generation
                                                                        snapshot
                                                                        index
                                                                        shard
                                                                        new)"
    and task: "(succeeded, in_progress') = report_shard_success_task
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
  have old: "Report_shard_generation snapshot index shard new \<in> ran (shard_in_flight state)"
    using in_flight_record by (auto simp: ran_def)
  have status_subset: "status_generation_blobs statuses \<subseteq> protected_blobs state"
    if statuses: "statuses \<in> ran (snapshots_in_progress state')" for statuses
  proof -
    from statuses obtain other where other: "snapshots_in_progress state' other = Some statuses"
      by (auto simp: ran_def)
    show ?thesis
    proof (cases "snapshots_in_progress state other = snapshots_in_progress state' other")
      case True
      with other have "statuses \<in> ran (snapshots_in_progress state)" by (auto simp: ran_def)
      then show ?thesis by (rule protected_blobs_status)
    next
      case False
      with other task state' obtain current previous where
        current: "snapshots_in_progress state snapshot = Some current"
        "current (index, shard) = Some (Shard_init previous)"
        and in_progress': "in_progress' = (snapshots_in_progress state)
                    (snapshot \<mapsto> current((index, shard) \<mapsto> Shard_success (Shard_generation new)))"
        by (auto simp: report_shard_success_task_def split: option.splits shard_snapshot_status.splits
            if_splits)
      from False other state' in_progress' have other_is: "other = snapshot"
        and statuses_is: "statuses = current((index, shard) \<mapsto> Shard_success (Shard_generation new))"
        by (auto split: if_splits)
      show ?thesis
      proof
        fix blob_name
        assume "blob_name \<in> status_generation_blobs statuses"
        then obtain index' shard' uuid where name: "blob_name
                                                    = Shard_generation_blob index' shard' uuid"
          and status: "statuses (index', shard') = Some (Shard_init (Shard_generation uuid))
                       \<or> statuses (index', shard') = Some (Shard_success (Shard_generation uuid))"
          by (auto simp: status_generation_blobs_def)
        show "blob_name \<in> protected_blobs state"
        proof (cases "(index', shard') = (index, shard)")
          case True
          with status statuses_is have "uuid = new" by auto
          with name True protected_blobs_shard_record[OF old]
          show ?thesis by auto
        next
          case False
          with status statuses_is have "current (index', shard') = Some (Shard_init (Shard_generation uuid))
                                        \<or> current (index', shard') = Some (Shard_success (Shard_generation uuid))"
            by auto
          moreover from current(1) have "current \<in> ran (snapshots_in_progress state)"
            by (auto simp: ran_def)
          ultimately have "blob_name \<in> status_generation_blobs current"
            using name by (auto simp: status_generation_blobs_def)
          with protected_blobs_status[of current state] \<open>current \<in> ran _\<close>
          show ?thesis by blast
        qed
      qed
    qed
  qed
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record \<in> ran (shard_in_flight state)"
        using ran_remove by fastforce
      with protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      using status_subset[OF that] by auto
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

end
